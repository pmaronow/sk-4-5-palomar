module
public import SX.Short.Statements.TwigOrdered
public import UQExteriorAverage
public import KSitesSpineProjection
public import KCompactRunLinearSized
public import KRetainedDoubleIntegrate
public import HeatCubicTrialFamily
public import KCompactIntegrate
public import KChoiceFrameMeas

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.CompactShape UpperFlank SKSharp.Thermal

mutual
  private theorem chooseOcc {X : Type} (w : CompactWeights) (x : X) :
      (T : CompactTree X) → (lower : ClockLevel) → (f g : CompactTree X → ℝ) →
      T.occupied → (∀ U : CompactTree X, U.occupied → f U = g U) →
      T.choose w x lower f = T.choose w x lower g
    | .leaf A, lower, f, g, _, h => by
      simp only [CompactTree.choose]
      rw [h (.leaf (x ::ₘ A)) trivial]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun r _ =>
        h _ ⟨by simp [CompactForest.length], trivial, trivial, trivial⟩)
    | .fork q cs, lower, f, g, hT, h => by
      simp only [CompactTree.choose]
      have e0 : CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          CompactTree.chooseChildren w x q cs (fun ds => g (.fork q ds)) :=
        chooseForestOcc w x cs q _ _ hT.2 (fun ds hds hne => h _ ⟨hne, hds⟩)
      have e1 : f (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) =
          g (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) :=
        h _ ⟨by simp [CompactForest.length], trivial, hT.2⟩
      have e2 : (∫ r in Ioo lower q, f (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free) =
          ∫ r in Ioo lower q, g (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free :=
        setIntegral_congr_fun measurableSet_Ioo
          (fun r _ => h _ ⟨by simp [CompactForest.length], hT, trivial, trivial⟩)
      rw [e0, e1, e2]
  private theorem chooseForestOcc {X : Type} (w : CompactWeights) (x : X) :
      (cs : CompactForest X) → (q : ClockLevel) → (f g : CompactForest X → ℝ) →
      cs.occupied → (∀ ds : CompactForest X, ds.occupied → ds.length ≠ 0 → f ds = g ds) →
        CompactTree.chooseChildren w x q cs f = CompactTree.chooseChildren w x q cs g
    | .nil, _, _, _, _, _ => rfl
    | .cons t ts, q, f, g, hc, h => by
      simp only [CompactTree.chooseChildren]
      rw [chooseOcc w x t q (fun u => f (.cons u ts)) (fun u => g (.cons u ts)) hc.1
          (fun U hU => h _ ⟨hU, hc.2⟩ (by simp [CompactForest.length])),
        chooseForestOcc w x ts q (fun us => f (.cons t us)) (fun us => g (.cons t us)) hc.2
          (fun ds hds _ => h _ ⟨hc.1, hds⟩ (by simp [CompactForest.length]))]
end

private theorem runOcc {X : Type} (w : CompactWeights) (a : ClockLevel) :
    (xs : List X) → (T : CompactTree X) → T.occupied → (f g : CompactTree X → ℝ) →
    (∀ U : CompactTree X, U.occupied → f U = g U) → T.run w a xs f = T.run w a xs g
  | [], T, hT, _, _, h => h T hT
  | x :: xs, T, hT, f, g, h => by
    simp only [CompactTree.run]
    exact chooseOcc w x T a _ _ hT (fun U hU => runOcc w a xs U hU f g h)

private theorem twigRunValid {Y : Type} (w : CompactWeights) (q : Level) (old x y : Y)
    (f g : CompactTree Y → ℝ)
    (h : ∀ U : CompactTree Y, U.orderedForks → Sites.Before q U → U.occupied →
      U.labels = old ::ₘ x ::ₘ y ::ₘ 0 → U.size ≤ 5 → f U = g U) :
    (CompactTree.twig old).run w q [x,y] f = (CompactTree.twig old).run w q [x,y] g := by
  let f₀ (U : CompactTree Y) := if U.occupied then f U else g U
  let f₁ (U : CompactTree Y) := if U.size ≤ 5 then f₀ U else g U
  have hT : (CompactTree.twig old).size + 2*([x,y] : List Y).length ≤ 5 := by
    simp [CompactTree.twig, CompactTree.size]
  have hL : (↑[x,y] : Multiset Y) + (CompactTree.twig old).labels = old ::ₘ x ::ₘ y ::ₘ 0 := by
    simp [CompactTree.twig, CompactTree.labels]
    rw [add_comm, Multiset.singleton_add]
    rfl
  calc _ = (CompactTree.twig old).run w q [x,y] f₀ :=
        runOcc w q [x,y] (CompactTree.twig old) trivial f f₀ (fun U hU => (ite_eq_left hU).symm)
    _ = (CompactTree.twig old).run w q [x,y] f₁ :=
        (CompactTree.twig old).run_congr_on_size w q [x,y] f₀ f₁
          (fun U hU => (ite_eq_left (hU.trans hT)).symm)
    _ = _ := (CompactTree.twig old).run_congr_chronology_labels w q [x,y] trivial
        (by simp [Sites.Before, CompactTree.twig]) f₁ g (fun U ho hb hl => by
          unfold f₁ f₀
          split_ifs with hs ho'
          · exact h U ho hb ho' (hl.trans hL) hs
          · rfl
          · rfl)

private theorem ite_cm {E X : Type} [MeasurableSpace E] (P : Prop) [Decidable P] (U : E → CompactTree X)
    (hU : CompactTree.ClockMeasurable U) (T0 : CompactTree X) :
    CompactTree.ClockMeasurable (fun e => if P then U e else T0) := by
  by_cases h : P
  · simpa [h] using hU
  · simpa [h] using CompactTree.ClockMeasurable.const (E := E) T0

private theorem foldr_cm {E X : Type} [MeasurableSpace E] {l : ℕ} (τ : E → Fin l → Level)
    (hτ : ∀ i, Measurable fun e => τ e i) (c : Fin l → Bool → E → CompactTree X)
    (hc : ∀ i b, CompactTree.ClockMeasurable (c i b)) {base : E → CompactTree X}
    (hb : CompactTree.ClockMeasurable base) (ks : List (Fin l)) :
    CompactTree.ClockMeasurable (fun e => ks.foldr (fun i T => CompactTree.fork (τ e i)
      (CompactForest.cons (c i false e) (CompactForest.cons (c i true e) (CompactForest.cons T CompactForest.nil))))
      (base e)) := by
  induction ks with
  | nil => exact hb
  | cons i ks ih =>
    exact CompactTree.ClockMeasurable.fork (hτ i)
      (CompactForest.ClockMeasurable.cons (hc i false) (CompactForest.ClockMeasurable.cons (hc i true)
        (CompactForest.ClockMeasurable.cons ih (CompactForest.ClockMeasurable.const CompactForest.nil))))

private theorem tt_cm {E E' X : Type} [MeasurableSpace E] [MeasurableSpace E'] {F : E' → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) {g : E → E'} (hg : Measurable g) {f : E → CompactTree X}
    (hf : CompactTree.ClockMeasurable f) : Measurable (fun e => F (g e) (f e)) := by
  obtain ⟨S, q, hq, he⟩ := hf
  have h : (fun e => F (g e) (f e)) =
      (fun p : E' × CompactShape.clocks S => F p.1 (CompactShape.realize S p.2)) ∘ (fun e => (g e, q e)) := by
    funext e
    simp only [Function.comp_apply, he e]
  rw [h]
  exact (hF S).comp (hg.prodMk hq)

private theorem nested_meas {E X : Type} [MeasurableSpace E] (w : CompactWeights) [SFinite w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (x1 x2 : X) (T1 T2 : CompactTree X)
    {s : E → ClockLevel} (hs : Measurable s) {F : E → CompactTree X → CompactTree X → ℝ}
    (hF : ∀ t1 t2 : CompactShape X, Measurable (fun p : E × CompactShape.clocks t1 × CompactShape.clocks t2 =>
        F p.1 (CompactShape.realize t1 p.2.1) (CompactShape.realize t2 p.2.2))) :
    Measurable (fun e => T1.choose w x1 (s e) (fun L => T2.choose w x2 (s e) (fun R => F e L R))) := by
  have hin : TreeTestMeasurable (fun (e : E) (L : CompactTree X) => T2.choose w x2 (s e) (fun R => F e L R)) := by
    intro tL
    have hTT : TreeTestMeasurable (fun (p : E × CompactShape.clocks tL) (R : CompactTree X) =>
        F p.1 (CompactShape.realize tL p.2) R) := by
      intro tR
      exact (hF tL tR).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact TreeTestMeasurable.choose_moving hTT w hL hR x2 (hs.comp measurable_fst) T2
  exact TreeTestMeasurable.choose_moving hin w hL hR x1 hs T1

private theorem abs_spinSign_le (x : Bool) : |Paper.spinSign x| ≤ 1 := by
  cases x <;> norm_num [Paper.spinSign]

private theorem abs_pair_le {l : ℕ} (a b : JointName l) (σ : JointName l → Bool) :
    |pair a b σ| ≤ 1 := by
  unfold pair
  rw [abs_mul]
  have h1 := abs_spinSign_le (σ a)
  have h2 := abs_spinSign_le (σ b)
  nlinarith [abs_nonneg (Paper.spinSign (σ a)), abs_nonneg (Paper.spinSign (σ b))]

private theorem tt_scal {O : Type} {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Finset ℕ) :
    TreeTestMeasurable (fun (_ : Unit) (T : CompactTree (Name O)) => Sites.scalarFactor Q μ L A T) := by
  intro t
  exact ((Sites.scalar_admissible Q μ L hL A).meas t).comp measurable_snd

private theorem shortTwig_cm {E : Type} [MeasurableSpace E] {l : ℕ} (τ : E → Fin l → Level)
    (hτ : ∀ i, Measurable fun e => τ e i) (slot : Fin l) (side : Bool)
    {U L R : E → CompactTree (Name (JointName l))} (hU : CompactTree.ClockMeasurable U)
    (p : E → Level) (hp : Measurable p) (hL : CompactTree.ClockMeasurable L)
    (hR : CompactTree.ClockMeasurable R) :
    CompactTree.ClockMeasurable (fun e => shortTwigTree (τ e) slot side (U e) (p e) (L e) (R e)) := by
  have hc : ∀ (i : Fin l) (b : Bool), CompactTree.ClockMeasurable
      (fun e => if i = slot ∧ b = side then U e else CompactTree.twig (Sum.inl (some i, b))) :=
    fun i b => ite_cm _ U hU _
  have hb := CompactTree.ClockMeasurable.fork hp (CompactForest.ClockMeasurable.cons hL
    (CompactForest.ClockMeasurable.cons hR (CompactForest.ClockMeasurable.const CompactForest.nil)))
  exact foldr_cm τ hτ (fun i b e => if i = slot ∧ b = side then U e else CompactTree.twig (Sum.inl (some i, b)))
    hc hb (List.finRange l)

private theorem finite_bound {α : Type} [Finite α] (g : α → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, |g a| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a => |g a|).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun a => (hC ⟨a, rfl⟩).trans (le_max_left _ _)⟩

private theorem chooseLeafBound {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free] (x : X)
    (s : ClockLevel) (A : Multiset X) (f : CompactTree X → ℝ) {B : ℝ} (hf : ∀ U, |f U| ≤ B) :
    |CompactTree.choose w x s (.leaf A) f| ≤ B * (1 + w.free.real univ) := by
  simp only [CompactTree.choose]
  have h1 : ‖∫ r in Ioc s 1, f (CompactTree.branchAt r x (.leaf A)) ∂w.free‖ ≤
      B * (w.free.restrict (Ioc s 1)).real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun r => by rw [Real.norm_eq_abs]; exact hf _)
  have h2 : (w.free.restrict (Ioc s 1)).real univ ≤ w.free.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf (.leaf A))
  rw [Real.norm_eq_abs] at h1
  calc _ ≤ |f (CompactTree.leaf (x ::ₘ A))| + |∫ r in Ioc s 1, f (CompactTree.branchAt r x (.leaf A)) ∂w.free| :=
        abs_sub _ _
    _ ≤ B + B * w.free.real univ := add_le_add (hf _) (h1.trans (mul_le_mul_of_nonneg_left h2 hB))
    _ = _ := by ring

private theorem path_nil (D : Trial) (q : Level) (ω : Sample D) {X : Type} :
    trialPathForest D q (.nil : CompactForestShape X) () ω = Measure.dirac () := by
  rw [trialPathForest, Kernel.comap_apply, trialForestKernel, Kernel.const_apply]

private theorem side_kernel_left {X : Type} (D : Trial) (q : Level) (U : CompactTree X) (s : X)
    (ω : Sample D) :
    Spine.trialSideKernel D (.fork q (.cons U (.cons (CompactTree.twig s) .nil)) .hole .nil) ω =
    ((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ω).prod
      ((exteriorTreeKernel D q (.leaf (X := X) (s ::ₘ 0)) () ω).prod
        (Measure.dirac ()))).prod ((Measure.dirac ()).prod (Measure.dirac ())) := by
  let _ := trialPathForest_markov D q (.cons (shapeOf U).1 (.cons (.leaf (s ::ₘ 0)) .nil))
    ((shapeOf U).2, ((), ()))
  let _ := trialPathForest_markov D q (.cons (.leaf (s ::ₘ 0)) .nil) ((), ())
  let _ := trialPathForest_markov D q (.nil : CompactForestShape X) ()
  let _ := exteriorTreeKernel_markov D q (shapeOf U).1 (shapeOf U).2
  let _ := exteriorTreeKernel_markov D q (.leaf (X := X) (s ::ₘ 0)) ()
  change ((trialPathForest D q (.cons (shapeOf U).1 (.cons (.leaf (s ::ₘ 0)) .nil))
    ((shapeOf U).2, ((), ())) ×ₖ (trialPathForest D q (.nil : CompactForestShape X) () ×ₖ
      Kernel.const (Sample D) (Measure.dirac ()))) ω) = _
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, exteriorTreeKernel_cons,
    Kernel.prod_apply, exteriorTreeKernel_cons, Kernel.prod_apply, path_nil]

private theorem side_kernel_right {X : Type} (D : Trial) (q : Level) (U : CompactTree X) (s : X)
    (ω : Sample D) :
    Spine.trialSideKernel D (.fork q (.cons (CompactTree.twig s) (.cons U .nil)) .hole .nil) ω =
    ((exteriorTreeKernel D q (.leaf (X := X) (s ::ₘ 0)) () ω).prod
      ((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ω).prod
        (Measure.dirac ()))).prod ((Measure.dirac ()).prod (Measure.dirac ())) := by
  let _ := trialPathForest_markov D q (.cons (.leaf (s ::ₘ 0))
    (.cons (shapeOf U).1 .nil)) ((), ((shapeOf U).2, ()))
  let _ := trialPathForest_markov D q (.cons (shapeOf U).1 .nil) ((shapeOf U).2, ())
  let _ := trialPathForest_markov D q (.nil : CompactForestShape X) ()
  let _ := exteriorTreeKernel_markov D q (shapeOf U).1 (shapeOf U).2
  let _ := exteriorTreeKernel_markov D q (.leaf (X := X) (s ::ₘ 0)) ()
  change ((trialPathForest D q (.cons (.leaf (s ::ₘ 0))
    (.cons (shapeOf U).1 .nil)) ((), ((shapeOf U).2, ())) ×ₖ
      (trialPathForest D q (.nil : CompactForestShape X) () ×ₖ
      Kernel.const (Sample D) (Measure.dirac ()))) ω) = _
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, exteriorTreeKernel_cons,
    Kernel.prod_apply, exteriorTreeKernel_cons, Kernel.prod_apply, path_nil]

private theorem int_shape {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Finite α]
    [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Ψ : (α × (β × Unit)) × (Unit × Unit) → ℝ) :
    ∫ ζ, Ψ ζ ∂((μ.prod (ν.prod (Measure.dirac ()))).prod
      ((Measure.dirac ()).prod (Measure.dirac ()))) =
      ∫ a, ∫ b, Ψ ((a, (b, ())), ((), ())) ∂ν ∂μ := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [Measure.dirac_prod_dirac, integral_dirac]
  rw [integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_dirac]

private theorem leafKernel {X : Type} (D : Trial) (q : Level) (A : Multiset X) :
    exteriorTreeKernel D q (.leaf A) () = exteriorTreeKernel D q (.leaf (X := Unit) 0) () := by
  simp only [exteriorTreeKernel, trialTreeKernel]

private theorem shape_labels {X : Type} (U : CompactTree X) : shapeLabels (shapeOf U).1 = U.labels := by
  rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]

private theorem side_count {X : Type} {S : Spine X} (hn : S.labels.Nodup) (n : X) :
    (shapeLabels (.fork S.sideShape : CompactShape X)).count n ≤ 1 := by
  change (forestShapeLabels S.sideShape).count n ≤ 1
  rw [Spine.sideShape_labels]
  exact Multiset.nodup_iff_count_le_one.mp hn n

private theorem read_left {X : Type} (D : Trial) (q : Level) (U : CompactTree X) (s : X)
    (hn : (Spine.fork q (.cons U (.cons (CompactTree.twig s) .nil)) .hole .nil).labels.Nodup)
    (hUn : U.labels.Nodup)
    (o : Outcome (Configuration D.N) (shapeOf U).1) (c : Configuration D.N) :
    (∀ n ∈ U.labels, Spine.readSide (Spine.fork q (.cons U (.cons (CompactTree.twig s) .nil)) .hole .nil)
      (((o, (c, ())), ((), ())) : Spine.SideOutcome D.N _) n = readName (shapeOf U).1 o n) ∧
    Spine.readSide (Spine.fork q (.cons U (.cons (CompactTree.twig s) .nil)) .hole .nil)
      (((o, (c, ())), ((), ())) : Spine.SideOutcome D.N _) s = c := by
  constructor
  · intro n hnU
    have hTU : (shapeLabels (shapeOf U).1).count n ≤ 1 := by
      rw [shape_labels]
      exact Multiset.nodup_iff_count_le_one.mp hUn n
    obtain ⟨s', hs'⟩ := occurs_exists n (shapeOf U).1 o (by rw [shape_labels]; exact hnU)
    rw [readName_of_occurs _ _ n (by convert hTU) hs']
    exact readName_of_occurs _ _ n (by convert side_count hn n) (Or.inl (Or.inl hs'))
  · exact readName_of_occurs _ _ _ (by convert side_count hn _)
      (Or.inl (Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, rfl⟩)))

private theorem read_right {X : Type} (D : Trial) (q : Level) (U : CompactTree X) (s : X)
    (hn : (Spine.fork q (.cons (CompactTree.twig s) (.cons U .nil)) .hole .nil).labels.Nodup)
    (hUn : U.labels.Nodup)
    (o : Outcome (Configuration D.N) (shapeOf U).1) (c : Configuration D.N) :
    (∀ n ∈ U.labels, Spine.readSide (Spine.fork q (.cons (CompactTree.twig s) (.cons U .nil)) .hole .nil)
      (((c, (o, ())), ((), ())) : Spine.SideOutcome D.N _) n = readName (shapeOf U).1 o n) ∧
    Spine.readSide (Spine.fork q (.cons (CompactTree.twig s) (.cons U .nil)) .hole .nil)
      (((c, (o, ())), ((), ())) : Spine.SideOutcome D.N _) s = c := by
  constructor
  · intro n hnU
    have hTU : (shapeLabels (shapeOf U).1).count n ≤ 1 := by
      rw [shape_labels]
      exact Multiset.nodup_iff_count_le_one.mp hUn n
    obtain ⟨s', hs'⟩ := occurs_exists n (shapeOf U).1 o (by rw [shape_labels]; exact hnU)
    rw [readName_of_occurs _ _ n (by convert hTU) hs']
    exact readName_of_occurs _ _ n (by convert side_count hn n) (Or.inl (Or.inr (Or.inl hs')))
  · exact readName_of_occurs _ _ _ (by convert side_count hn _)
      (Or.inl (Or.inl ⟨Multiset.mem_cons_self _ _, rfl⟩))

private theorem cpc_symm (D : Trial) (H : ℝ) (q : Level) (σ τ : Configuration D.N) :
    centeredPairClipAt D H q σ τ = centeredPairClipAt D H q τ σ := by
  have h : overlap D.N σ τ = overlap D.N τ σ := by
    simp only [overlap]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold centeredPairClipAt
  rw [h]

private theorem inc_meas (D : Trial) (q p : Level) :
    Measurable (continuingIncrement D q p) :=
  (raw_mean_measurable D p).sub (raw_mean_measurable D q)

private theorem inc_bound (D : Trial) (q p : Level) (ω : Sample D) (σ : Configuration D.N) :
    |⟪continuingIncrement D q p ω, Path.unitSpin D σ⟫_ℝ| ≤ 2 :=
  (abs_real_inner_le_norm _ _).trans (by
    rw [Path.unitSpin_norm, mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p ω)
      (Path.meanNorm D q ω)).trans_eq (by norm_num)))

private theorem cpc_meas0 (D : Trial) (H : ℝ) (q : Level) :
    Measurable (fun w : Configuration D.N × Configuration D.N =>
      centeredPairClipAt D H q w.1 w.2) := measurable_of_finite _

private theorem pair_meas (D : Trial) :
    Measurable (fun z : (Sample D × Configuration D.N) × Configuration D.N => (z.1.2, z.2)) :=
  measurable_fst.snd.prodMk measurable_snd

private theorem cpc_meas (D : Trial) (H : ℝ) (q : Level) :
    Measurable ((fun w : Configuration D.N × Configuration D.N =>
      centeredPairClipAt D H q w.1 w.2) ∘
        (fun z : (Sample D × Configuration D.N) × Configuration D.N => (z.1.2, z.2))) :=
  (cpc_meas0 D H q).comp (pair_meas D)

private noncomputable def Ff {X : Type} (D : Trial) (H : ℝ) (q p : Level) (T : CompactShape X) (o x y : X)
    (z : Sample D × (Outcome (Configuration D.N) T × Configuration D.N)) : ℝ :=
  centeredPairClipAt D H q (readName T z.2.1 o) z.2.2 *
    ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 x)⟫_ℝ *
    ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 y)⟫_ℝ

set_option maxHeartbeats 1000000 in
private theorem right_eq {X : Type} (D : Trial) (q p : Level) (H : ℝ)
    (T : CompactShape X) (t : clocks T) (o x y : X) :
    rawExteriorPayoff D q p T t o x y (clippedExteriorWeight D H q) =
      ∫ ω, ∫ w, Ff D H q p T o x y (ω, w)
        ∂((exteriorTreeKernel D q T t ×ₖ exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) ω)
        ∂physicalLaw D := by
  let K := exteriorTreeKernel D q (.leaf (X := Unit) 0) ()
  let A := exteriorTreeKernel D q T t
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel K := exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel A := exteriorTreeKernel_markov D q _ _
  let Gs : (Sample D × Configuration D.N) × Configuration D.N → ℝ :=
    fun z => centeredPairClipAt D H q z.1.2 z.2
  have hGs : Measurable Gs := cpc_meas D H q
  let _ := outcomeSingleton (S := Configuration D.N) T
  obtain ⟨L, hL, hLb⟩ := finite_bound (fun w : Configuration D.N × Configuration D.N =>
    centeredPairClipAt D H q w.1 w.2)
  have hGb : ∀ z, |Gs z| ≤ L := fun z => hLb (z.1.2, z.2)
  rw [show clippedExteriorWeight D H q = siblingExteriorWeight D K Gs from rfl,
    rawExteriorPayoff_with_sibling D q p T t o x y K hGs hL hGb]
  have ha (j : X) : Measurable (fun z : Sample D × (Outcome (Configuration D.N) T × Configuration D.N) =>
      ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 j)⟫_ℝ) :=
    ((inc_meas D q p).comp measurable_fst).inner ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => Path.unitSpin D (readName T s j))).comp
        measurable_snd.fst)
  have hF : Measurable (Ff D H q p T o x y) :=
    ((hGs.comp ((measurable_fst.prodMk ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => readName T s o)).comp
        measurable_snd.fst)).prodMk measurable_snd.snd)).mul (ha _)).mul (ha _)
  have hFb (z) : ‖Ff D H q p T o x y z‖ ≤ L*2*2 := by
    rw [Real.norm_eq_abs]
    unfold Ff
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hLb (readName T z.2.1 o, z.2.2)) (inc_bound D q p _ _)
      (abs_nonneg _) hL) (inc_bound D q p _ _) (abs_nonneg _) (by positivity)
  change ∫ z, Ff D H q p T o x y z ∂(physicalLaw D ⊗ₘ (A ×ₖ K)) = _
  rw [Measure.integral_compProd (Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall hFb))]

private theorem zero_le_level (q : Level) : (0 : Level) ≤ q := q.property.1

private theorem ordered_U {X : Type} {q : Level} {U : CompactTree X} (ho : U.orderedForks)
    (hb : Sites.Before q U) : Deletion.Ordered q U := by
  cases U with
  | leaf A => trivial
  | fork r cs => exact ⟨(hb r cs rfl).le, (Deletion.from_strict ho).2⟩

private theorem productMoment_eq_endpoint {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O))
    (hT : Deletion.Ordered 0 T) :
    Sites.productMoment D ht G A T = Sites.endpointProductMoment D ht id G A T := by
  have he : CompactShape.realize (shapeOf T).1 (shapeOf T).2 = T := CompactShape.realize_shapeOf T
  have ho : CompactShape.clockOrdered 0 (shapeOf T).1 (shapeOf T).2 := Sites.forward 0 T hT
  have key : Sites.endpointProductMoment D ht id G A T = Sites.productMoment D ht G A T := by
    conv_lhs => rw [← he, Sites.endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho,
      CompactShape.mapClocks_id]
    conv_rhs => rw [← he, Sites.productMoment, CompactTree.namedEval_realize]
    rfl
  exact key.symm

private theorem ordered_ite {X : Type} {q : Level} {U : CompactTree X} (hU : Deletion.Ordered q U)
    (P : Prop) [Decidable P] (x : X) :
    Deletion.Ordered q (if P then U else CompactTree.twig x) := by
  split_ifs
  · exact hU
  · trivial

section Band

variable {f : Twig.Fixed} (b : Twig.Band f)

private theorem ordV_eq (e : Twig.Arm 1) (q s p : Level) :
    Twig.ordV b e q s p = Twig.exterior b.D q e (fun U =>
      Twig.coeff b e (fun _ => q) s U * Twig.raw b e (fun _ => q) (Twig.clipG b q) p U) := rfl

private noncomputable def Ef (e : Twig.Arm 1) (q p : Level) (U : Twig.Tree 1) : ℝ :=
  Sites.endpointProductMoment b.D b.ht.1 id (Twig.clipG b q) {e.i,e.j}
    (shortTwigTree (fun _ => q) e.slot e.side U p
      (.leaf (e.left ::ₘ Sum.inl ((none,false) : JointName 1) ::ₘ 0))
      (.leaf (e.right ::ₘ Sum.inl ((none,true) : JointName 1) ::ₘ 0)))

private theorem raw_eq_Ef (e : Twig.Arm 1) (q r : Level) (hqr : q ≤ r) (U : Twig.Tree 1)
    (ho : U.orderedForks) (hb : Sites.Before q U) :
    Twig.raw b e (fun _ => q) (Twig.clipG b q) r U = Ef b e q r U := by
  have hUo : Deletion.Ordered q U := ordered_U ho hb
  have hT : Deletion.Ordered 0 (shortTwigTree (fun _ => q) e.slot e.side U r
      (.leaf (e.left ::ₘ Sum.inl ((none,false) : JointName 1) ::ₘ 0))
      (.leaf (e.right ::ₘ Sum.inl ((none,true) : JointName 1) ::ₘ 0))) :=
    ⟨zero_le_level q, ordered_ite hUo _ _, ordered_ite hUo _ _, ⟨hqr, trivial, trivial, trivial⟩, trivial⟩
  exact productMoment_eq_endpoint b.D b.ht.1 _ _ _ hT

private theorem free_finite : IsFiniteMeasure (freeMeasure b.D) := by
  unfold freeMeasure
  exact QuantitativeFollowup.parisiFreeMeasure_finite b.D.profile.val b.D.s

set_option maxHeartbeats 1000000 in
private theorem adm_meas (e : Twig.Arm 1) (q s p : Level) (t : CompactShape (Twig.Label 1)) :
    Measurable (fun c : CompactShape.clocks t =>
      Twig.coeff b e (fun _ => q) s (CompactShape.realize t c) *
        Ef b e q p (CompactShape.realize t c)) := by
  have hfin := free_finite b
  have hsf : SFinite (CompactWeights.ofFree b.D.s (freeMeasure b.D)).free :=
    (inferInstance : SFinite (freeMeasure b.D))
  have hwL := CompactWeights.ofFree_left_measurable b.D.s (freeMeasure b.D)
  have hwR := CompactWeights.ofFree_right_measurable b.D.s (freeMeasure b.D)
  have hC : Measurable (fun c : CompactShape.clocks t =>
      Twig.coeff b e (fun _ => q) s (CompactShape.realize t c)) := by
    unfold Twig.coeff
    refine nested_meas (E := CompactShape.clocks t) _ hwL hwR _ _ _ _ measurable_const ?_
    intro t1 t2
    exact tt_cm (tt_scal _ _ _ (abs_pair_le _ _) _) (g := fun _ => ()) measurable_const
      (shortTwig_cm (E := CompactShape.clocks t × CompactShape.clocks t1 × CompactShape.clocks t2)
        (fun _ _ => q) (fun _ => measurable_const) _ _
        (U := fun c => CompactShape.realize t c.1) ⟨t, fun c => c.1, measurable_fst, fun _ => rfl⟩
        (fun _ => s) measurable_const
        ⟨t1, fun c => c.2.1, measurable_fst.comp measurable_snd, fun _ => rfl⟩
        ⟨t2, fun c => c.2.2, measurable_snd.comp measurable_snd, fun _ => rfl⟩)
  have hP : Measurable (fun c : CompactShape.clocks t => Ef b e q p (CompactShape.realize t c)) :=
    tt_cm (Sites.endpointProductMoment_measurable b.D b.ht.1 id measurable_id
        (fun (_ : Unit) => Twig.clipG b q) (fun _ => measurable_const) _) (g := fun _ => ())
      measurable_const
      (shortTwig_cm (E := CompactShape.clocks t) (fun _ _ => q) (fun _ => measurable_const)
        _ _ (U := fun c => CompactShape.realize t c) ⟨t, fun c => c, measurable_id, fun _ => rfl⟩
        (fun _ => p) measurable_const
        (CompactTree.ClockMeasurable.const _) (CompactTree.ClockMeasurable.const _))
  exact hC.mul hP

set_option maxHeartbeats 1000000 in
private theorem adm (e : Twig.Arm 1) (q s p : Level) :
    Sites.Admissible (fun U => Twig.coeff b e (fun _ => q) s U * Ef b e q p U) := by
  have hfin := free_finite b
  have hwf : IsFiniteMeasure (CompactWeights.ofFree b.D.s (freeMeasure b.D)).free := hfin
  refine ⟨adm_meas b e q s p, ?_⟩
  obtain ⟨Cg, hCg0, hCg⟩ := finite_bound (Twig.clipG b q)
  have hE : ∀ U, ‖Ef b e q p U‖ ≤ Cg * 2 ^ ({e.i,e.j} : Finset ℕ).card := fun U =>
    Sites.endpointProductMoment_bound b.D b.ht.1 id (by norm_num : (0:ℝ) ≤ 2) hCg0
      (fun x hx => by simpa using hx) _ hCg _ _
  have hsc : ∀ T, |Sites.scalarFactor b.site b.D.profile.val
      (pair ((none,false) : JointName 1) ((none,true) : JointName 1)) ({e.i,e.j} : Finset ℕ) T| ≤
      cumulantBound ({e.i,e.j} : Finset ℕ) := fun T =>
    abs_scalarFactor _ _ _ (abs_pair_le _ _) _ _
  have hcb : 0 ≤ cumulantBound ({e.i,e.j} : Finset ℕ) := (abs_nonneg _).trans (hsc (.leaf 0))
  let m := (CompactWeights.ofFree b.D.s (freeMeasure b.D)).free.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hC : ∀ U, |Twig.coeff b e (fun _ => q) s U| ≤
      cumulantBound ({e.i,e.j} : Finset ℕ) * (1 + m) * (1 + m) := fun U =>
    chooseLeafBound _ _ _ _ _ (fun L => chooseLeafBound _ _ _ _ _ (fun R => hsc _))
  refine ⟨cumulantBound ({e.i,e.j} : Finset ℕ) * (1 + m) * (1 + m) * (Cg * 2 ^ ({e.i,e.j} : Finset ℕ).card),
    by positivity, fun U => ?_⟩
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hC U) (hE U) (norm_nonneg _) (by positivity)

private noncomputable def rd (e : Twig.Arm 1) (S : Spine (Twig.Label 1))
    (ζ : Spine.SideOutcome b.D.N S) : Twig.Record b.D 1 :=
  ((fun i => S.readSide ζ (.inl (some i.1,i.2))),fun d => S.readSide ζ (if d then e.y else e.x))

private noncomputable def Jf (e : Twig.Arm 1) (q p : Level) (S : Spine (Twig.Label 1))
    (w : Sample b.D × Spine.SideOutcome b.D.N S) : ℝ :=
  Twig.clipG b q (Twig.lifted (rd b e S w.2)) *
    ⟪Path.unitSpin b.D ((rd b e S w.2).2 false), Path.x b.D p w.1 - Path.x b.D q w.1⟫_ℝ *
    ⟪Path.unitSpin b.D ((rd b e S w.2).2 true), Path.x b.D p w.1 - Path.x b.D q w.1⟫_ℝ

set_option maxHeartbeats 1000000 in
private theorem left_eq (e : Twig.Arm 1) (q p : Level) (U : Twig.Tree 1) (K : Twig.Weight b.D 1)
    (hR : Twig.Reads b e (fun _ => q) U K) :
    Twig.integrated K (fun ω y => Twig.clipG b q (Twig.lifted y) *
      ⟪Path.unitSpin b.D (y.2 false), Path.x b.D p ω - Path.x b.D q ω⟫_ℝ *
      ⟪Path.unitSpin b.D (y.2 true), Path.x b.D p ω - Path.x b.D q ω⟫_ℝ) =
    ∫ ω, ∫ ζ, Jf b e q p (Twig.frame e (fun _ => q) U) (ω, ζ)
      ∂(Spine.trialSideKernel b.D (Twig.frame e (fun _ => q) U) ω) ∂physicalLaw b.D := by
  let S := Twig.frame e (fun _ => q) U
  let _ := forestOutcomeSingleton (S := Configuration b.D.N) S.sideShape
  let _ := Spine.trialSideKernel_markov b.D S
  have hm (j : Bool) : Measurable (fun w : Sample b.D × Spine.SideOutcome b.D.N S =>
      ⟪Path.unitSpin b.D ((rd b e S w.2).2 j), Path.x b.D p w.1 - Path.x b.D q w.1⟫_ℝ) :=
    ((measurable_of_finite (fun ζ : Spine.SideOutcome b.D.N S =>
      Path.unitSpin b.D ((rd b e S ζ).2 j))).comp measurable_snd).inner
      ((inc_meas b.D q p).comp measurable_fst)
  have hJm : Measurable (Jf b e q p S) :=
    (((measurable_of_finite (fun ζ : Spine.SideOutcome b.D.N S =>
      Twig.clipG b q (Twig.lifted (rd b e S ζ)))).comp measurable_snd).mul (hm false)).mul (hm true)
  have hInner : Measurable (fun ω => ∫ ζ, Jf b e q p S (ω, ζ) ∂(Spine.trialSideKernel b.D S ω)) :=
    (hJm.stronglyMeasurable.integral_kernel_prod_right' (κ := Spine.trialSideKernel b.D S)).measurable
  have h2 : ∀ᵐ ω ∂Path.law b.D, (∫ y, Twig.clipG b q (Twig.lifted y) *
      ⟪Path.unitSpin b.D (y.2 false), Path.x b.D p ω - Path.x b.D q ω⟫_ℝ *
      ⟪Path.unitSpin b.D (y.2 true), Path.x b.D p ω - Path.x b.D q ω⟫_ℝ ∂K ω) =
      ∫ ζ, Jf b e q p S (ω, ζ) ∂(Spine.trialSideKernel b.D S ω) := by
    filter_upwards [hR] with ω hω
    rw [hω, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable]
    rfl
  unfold Twig.integrated
  rw [integral_congr_ae h2]
  exact integralCompletion (physicalLaw b.D) hInner

set_option maxHeartbeats 1000000 in
private theorem inner_eq (e : Twig.Arm 1) (q p : Level) (U : Twig.Tree 1)
    (hl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (ω : Sample b.D) :
    ∫ ζ, Jf b e q p (Twig.frame e (fun _ => q) U) (ω, ζ)
      ∂(Spine.trialSideKernel b.D (Twig.frame e (fun _ => q) U) ω) =
    ∫ w, Ff b.D b.H q p (shapeOf U).1 e.old e.x e.y (ω, w)
      ∂((exteriorTreeKernel b.D q (shapeOf U).1 (shapeOf U).2 ×ₖ
        exteriorTreeKernel b.D q (.leaf (X := Unit) 0) ()) ω) := by
  obtain ⟨slot, i, j, hij, side, swap, ex, ey⟩ := e
  obtain rfl : slot = 0 := Subsingleton.elim _ _
  let _ : IsMarkovKernel (exteriorTreeKernel b.D q (shapeOf U).1 (shapeOf U).2) :=
    exteriorTreeKernel_markov b.D q _ _
  let _ : IsMarkovKernel (exteriorTreeKernel b.D q (.leaf (X := Unit) 0) ()) :=
    exteriorTreeKernel_markov b.D q _ _
  let _ := outcomeSingleton (S := Configuration b.D.N) (shapeOf U).1
  have hUn : U.labels.Nodup := by
    rw [hl]
    simp [mark, hij]
  have hmo : (Sum.inl (some (0 : Fin 1), side) : Twig.Label 1) ∈ U.labels := by rw [hl]; simp
  have hmx : (mark i ex : Twig.Label 1) ∈ U.labels := by rw [hl]; simp
  have hmy : (mark j ey : Twig.Label 1) ∈ U.labels := by rw [hl]; simp
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  cases side
  · let _ : IsMarkovKernel (exteriorTreeKernel b.D q
        (.leaf ((Sum.inl (some (0 : Fin 1), true) : Twig.Label 1) ::ₘ 0)) ()) :=
      exteriorTreeKernel_markov b.D q _ _
    have hnS : (Spine.fork q (.cons U (.cons (CompactTree.twig
        (Sum.inl (some (0 : Fin 1), true) : Twig.Label 1)) .nil)) .hole .nil).labels.Nodup := by
      simp only [Spine.labels, CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, hl]
      simp [mark, hij]
    change ∫ ζ, Jf b ⟨0, i, j, hij, false, swap, ex, ey⟩ q p (Spine.fork q (.cons U (.cons
        (CompactTree.twig (Sum.inl (some (0 : Fin 1), true) : Twig.Label 1)) .nil)) .hole .nil) (ω, ζ)
      ∂(Spine.trialSideKernel b.D (Spine.fork q (.cons U (.cons
        (CompactTree.twig (Sum.inl (some (0 : Fin 1), true) : Twig.Label 1)) .nil)) .hole .nil) ω) = _
    rw [side_kernel_left]
    refine (int_shape _ _ _).trans ?_
    rw [leafKernel]
    refine integral_congr_ae (.of_forall fun o => integral_congr_ae (.of_forall fun s => ?_))
    have r := read_left b.D q U _ hnS hUn o s
    simp only [Jf, Ff, rd, Twig.clipG, Twig.lifted]
    erw [r.1 _ hmo, r.1 _ hmx, r.1 _ hmy, r.2]
    rw [real_inner_comm _ (Path.unitSpin b.D (readName (shapeOf U).1 o (mark i ex))),
      real_inner_comm _ (Path.unitSpin b.D (readName (shapeOf U).1 o (mark j ey)))]
    rfl
  · let _ : IsMarkovKernel (exteriorTreeKernel b.D q
        (.leaf ((Sum.inl (some (0 : Fin 1), false) : Twig.Label 1) ::ₘ 0)) ()) :=
      exteriorTreeKernel_markov b.D q _ _
    have hnS : (Spine.fork q (.cons (CompactTree.twig
        (Sum.inl (some (0 : Fin 1), false) : Twig.Label 1)) (.cons U .nil)) .hole .nil).labels.Nodup := by
      simp only [Spine.labels, CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, hl]
      simp [mark, hij]
    change ∫ ζ, Jf b ⟨0, i, j, hij, true, swap, ex, ey⟩ q p (Spine.fork q (.cons
        (CompactTree.twig (Sum.inl (some (0 : Fin 1), false) : Twig.Label 1)) (.cons U .nil)) .hole .nil) (ω, ζ)
      ∂(Spine.trialSideKernel b.D (Spine.fork q (.cons
        (CompactTree.twig (Sum.inl (some (0 : Fin 1), false) : Twig.Label 1)) (.cons U .nil)) .hole .nil) ω) = _
    rw [side_kernel_right]
    refine (int_shape _ _ _).trans ?_
    rw [leafKernel, integral_integral_swap Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun o => integral_congr_ae (.of_forall fun s => ?_))
    have r := read_right b.D q U _ hnS hUn o s
    simp only [Jf, Ff, rd, Twig.clipG, Twig.lifted]
    erw [r.1 _ hmo, r.1 _ hmx, r.1 _ hmy, r.2]
    rw [real_inner_comm _ (Path.unitSpin b.D (readName (shapeOf U).1 o (mark i ex))),
      real_inner_comm _ (Path.unitSpin b.D (readName (shapeOf U).1 o (mark j ey))), cpc_symm]
    rfl

private theorem observed_eq (e : Twig.Arm 1) (z : Twig.PairZ) (U : Twig.Tree 1)
    (hU : e.valid z.2 U) :
    Twig.observed b e z U = rawExteriorPayoff b.D z.2 z.1 (shapeOf U).1 (shapeOf U).2
      e.old e.x e.y (clippedExteriorWeight b.D b.H z.2) := by
  have hij := e.distinct
  have hV : exteriorValid z.2 e.old e.x e.y U := by
    refine ⟨hU.1, ?_, ?_, ?_⟩ <;> rw [hU.2.1] <;> simp [mark, hij, Ne.symm hij]
  unfold Twig.observed sameChildPhysical
  rw [ite_eq_left hV, clip_eq (shapeOf U).1 z.2 (shapeOf U).2 (Sites.forward z.2 U (ordered_U hU.2.2.1 hU.1))]

private theorem key (hS : Twig.Stencils b) (hI : Twig.Increment b) (e : Twig.Arm 1)
    (z : Twig.PairZ) (hz : z.2 < z.1) (U : Twig.Tree 1) (hU : e.valid z.2 U) :
    Twig.raw b e (fun _ => z.2) (Twig.clipG b z.2) z.1 U -
      Twig.raw b e (fun _ => z.2) (Twig.clipG b z.2) z.2 U = Twig.observed b e z U := by
  obtain ⟨K, hR, hSt⟩ := hS 1 e (fun _ => z.2) (fun _ _ _ => le_rfl) U hU
  have hIg : IgnoresMovingPair (D := b.D) (Twig.clipG b z.2) ((none,false) : JointName 1)
      ((none,true) : JointName 1) := by
    intro y y' hyy
    simp only [Twig.clipG]
    rw [hyy (some 0,false) (by simp) (by simp), hyy (some 0,true) (by simp) (by simp)]
  rw [hSt.2 _ hIg z.1 (fun _ => hz.le), hSt.2 _ hIg z.2 (fun _ => le_rfl)]
  have h3 := hI 1 e (fun _ => z.2) K hSt.1 (Twig.clipG b z.2) z.2 z.1 (fun _ => le_rfl) hz.le
  refine h3.trans ?_
  rw [left_eq b e z.2 z.1 U K hR, observed_eq b e z U hU, right_eq]
  exact integral_congr_ae (.of_forall fun ω => inner_eq b e z.2 z.1 U hU.2.1 ω)

end Band

public theorem TwigClipIdentity : SKSharp.Twig.ClipIdentityStatement := by
  intro f b hS hI e z hz
  have hU (U : Twig.Tree 1) (ho : U.orderedForks) (hb : Sites.Before z.2 U) (hocc : U.occupied)
      (hl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (hs : U.size ≤ 5) : e.valid z.2 U :=
    ⟨hb, hl, ho, hocc, hs⟩
  have hP (r : Level) (hr : z.2 ≤ r) :
      Twig.exterior b.D z.2 e (fun U => Twig.coeff b e (fun _ => z.2) z.1 U *
        Twig.raw b e (fun _ => z.2) (Twig.clipG b z.2) r U) =
      Twig.exterior b.D z.2 e (fun U => Twig.coeff b e (fun _ => z.2) z.1 U * Ef b e z.2 r U) :=
    twigRunValid _ _ _ _ _ _ _ (fun U ho hb _ _ _ => by rw [raw_eq_Ef b e z.2 r hr U ho hb])
  change Twig.ordV b e z.2 z.1 z.1 - Twig.ordV b e z.2 z.1 z.2 = _
  rw [ordV_eq, ordV_eq, hP _ hz.le, hP _ le_rfl]
  unfold Twig.exterior
  have := free_finite b
  rw [← (adm b e z.2 z.1 z.1).run_sub (adm b e z.2 z.1 z.2)]
  refine twigRunValid _ _ _ _ _ _ _ (fun U ho hb hocc hl hs => ?_)
  show Twig.coeff b e (fun _ => z.2) z.1 U * Ef b e z.2 z.1 U -
      Twig.coeff b e (fun _ => z.2) z.1 U * Ef b e z.2 z.2 U = _
  rw [← raw_eq_Ef b e z.2 z.1 hz.le U ho hb, ← raw_eq_Ef b e z.2 z.2 le_rfl U ho hb, ← mul_sub,
    key b hS hI e z hz U (hU U ho hb hocc hl hs)]

end SKSharp.Short.Proofs
