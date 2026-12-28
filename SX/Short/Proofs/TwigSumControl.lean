module
public import SX.Short.Statements.TwigCore
public import KCompactIntegrate
public import KChoiceFrameMeas
public import HeatCubicTrialFamily
public import HeatCubicWindowIgnore
public import HeatCubicWindowMotion
public import UActualClock
public import SitesPrices

namespace SKSharp.Short.Proofs
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
open SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open Heat Heat.MarkedNames Heat.Sites
open SKSharp.Heat SKSharp.Heat.CompactShape

mutual
  private def bwT {X : Type} (q : ClockLevel) : CompactTree X → Prop
    | .leaf _ => True
    | .fork r cs => q ≤ r ∧ bwF r cs
  private def bwF {X : Type} (q : ClockLevel) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => bwT q t ∧ bwF q ts
end

private theorem bwT_fork_iff {X : Type} (q r : ClockLevel) (cs : CompactForest X) :
    bwT q (CompactTree.fork r cs) ↔ q ≤ r ∧ bwF r cs := Iff.rfl

private theorem bwF_cons_iff {X : Type} (q : ClockLevel) (t : CompactTree X) (ts : CompactForest X) :
    bwF q (CompactForest.cons t ts) ↔ bwT q t ∧ bwF q ts := Iff.rfl

private theorem bwT_leaf {X : Type} (q : ClockLevel) (A : Multiset X) : bwT q (CompactTree.leaf A) := trivial

private theorem bwF_nil {X : Type} (q : ClockLevel) : bwF q (CompactForest.nil : CompactForest X) := trivial

private theorem bwT_branchAt {X : Type} {lower r : ClockLevel} (x : X) {T : CompactTree X}
    (h : lower ≤ r) (hT : bwT r T) : bwT lower (CompactTree.branchAt r x T) :=
  (bwT_fork_iff _ _ _).2 ⟨h, (bwF_cons_iff _ _ _).2 ⟨hT, (bwF_cons_iff _ _ _).2
    ⟨bwT_leaf _ _, bwF_nil _⟩⟩⟩

mutual
  private theorem choose_congr_bw {X : Type} (w : CompactWeights) (x : X) :
      (T : CompactTree X) → (lower : ClockLevel) → (f g : CompactTree X → ℝ) →
      bwT lower T → (∀ U, bwT lower U → f U = g U) → T.choose w x lower f = T.choose w x lower g
    | .leaf A, lower, f, g, _, h => by
      simp only [CompactTree.choose]
      rw [h _ (bwT_leaf _ _)]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => h _ (bwT_branchAt x hr.1.le (bwT_leaf _ _)))
    | .fork q cs, lower, f, g, hT, h => by
      have hq : lower ≤ q := ((bwT_fork_iff _ _ _).1 hT).1
      have hcs : bwF q cs := ((bwT_fork_iff _ _ _).1 hT).2
      simp only [CompactTree.choose]
      have e0 : CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          CompactTree.chooseChildren w x q cs (fun ds => g (.fork q ds)) :=
        chooseForest_congr_bw w x cs q (fun ds => f (.fork q ds)) (fun ds => g (.fork q ds)) hcs
          (fun ds hds => h _ ((bwT_fork_iff _ _ _).2 ⟨hq, hds⟩))
      have e1 : f (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) =
          g (CompactTree.fork q (CompactForest.cons (CompactTree.twig x) cs)) :=
        h _ ((bwT_fork_iff _ _ _).2 ⟨hq, (bwF_cons_iff _ _ _).2 ⟨bwT_leaf _ _, hcs⟩⟩)
      have e2 : (∫ r in Ioo lower q, f (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free) =
          ∫ r in Ioo lower q, g (CompactTree.branchAt r x (CompactTree.fork q cs)) ∂w.free :=
        setIntegral_congr_fun measurableSet_Ioo
          (fun r hr => h _ (bwT_branchAt x hr.1.le ((bwT_fork_iff _ _ _).2 ⟨hr.2.le, hcs⟩)))
      rw [e0, e1, e2]
  private theorem chooseForest_congr_bw {X : Type} (w : CompactWeights) (x : X) :
      (cs : CompactForest X) → (q : ClockLevel) → (f g : CompactForest X → ℝ) →
      bwF q cs → (∀ ds, bwF q ds → f ds = g ds) →
        CompactTree.chooseChildren w x q cs f = CompactTree.chooseChildren w x q cs g
    | .nil, q, f, g, _, _ => by simp [CompactTree.chooseChildren]
    | .cons t ts, q, f, g, hF, h => by
      have h1 := (bwF_cons_iff _ _ _).1 hF
      simp only [CompactTree.chooseChildren]
      rw [choose_congr_bw w x t q (fun u => f (.cons u ts)) (fun u => g (.cons u ts)) h1.1
          (fun U hU => h _ ((bwF_cons_iff _ _ _).2 ⟨hU, h1.2⟩)),
        chooseForest_congr_bw w x ts q (fun us => f (.cons t us)) (fun us => g (.cons t us)) h1.2
          (fun ds hds => h _ ((bwF_cons_iff _ _ _).2 ⟨h1.1, hds⟩))]
end

private theorem run_congr_bw {X : Type} (w : CompactWeights) (lower : ClockLevel) :
    (xs : List X) → (T : CompactTree X) → (f g : CompactTree X → ℝ) →
    bwT lower T → (∀ U, bwT lower U → f U = g U) → CompactTree.run w lower xs T f = CompactTree.run w lower xs T g
  | [], T, f, g, hT, h => h T hT
  | x :: xs, T, f, g, hT, h => by
    simp only [CompactTree.run]
    exact choose_congr_bw w x T lower _ _ hT (fun U hU => run_congr_bw w lower xs U f g hU h)

mutual
  private theorem bwT_realize {X : Type} : (t : CompactShape X) → (q : ClockLevel) → (c : CompactShape.clocks t) →
      bwT q (CompactShape.realize t c) → CompactShape.clockOrdered q t c
    | .leaf _, _, _, _ => trivial
    | .fork ts, q, c, h => by
      have h' : q ≤ c.1 ∧ bwF c.1 (CompactShape.realizeForest ts c.2) := h
      exact ⟨h'.1, bwF_realizeForest ts c.1 c.2 h'.2⟩
  private theorem bwF_realizeForest {X : Type} : (ts : CompactForestShape X) → (q : ClockLevel) →
      (c : CompactShape.forestClocks ts) →
      bwF q (CompactShape.realizeForest ts c) → CompactShape.forestClockOrdered q ts c
    | .nil, _, _, _ => trivial
    | .cons t ts, q, c, h => by
      have h' : bwT q (CompactShape.realize t c.1) ∧ bwF q (CompactShape.realizeForest ts c.2) := h
      exact ⟨bwT_realize t q c.1 h'.1, bwF_realizeForest ts q c.2 h'.2⟩
end

private theorem productMoment_eq_endpoint {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O)) (hT : bwT 0 T) :
    Sites.productMoment D ht G A T = Sites.endpointProductMoment D ht id G A T := by
  have he : CompactShape.realize (shapeOf T).1 (shapeOf T).2 = T := CompactShape.realize_shapeOf T
  have hT' := hT
  rw [← he] at hT'
  have ho : CompactShape.clockOrdered 0 (shapeOf T).1 (shapeOf T).2 := bwT_realize _ _ _ hT'
  have key : Sites.endpointProductMoment D ht id G A T = Sites.productMoment D ht G A T := by
    conv_lhs => rw [← he, Sites.endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho,
      CompactShape.mapClocks_id]
    conv_rhs => rw [← he, Sites.productMoment, CompactTree.namedEval_realize]
    rfl
  exact key.symm

private theorem foldr_bw {X : Type} {l : ℕ} (τ : Fin l → Level) (hmono : Monotone τ)
    (c : Fin l → Bool → CompactTree X) (hc : ∀ i b, bwT (τ i) (c i b))
    (p : Level) (L R : CompactTree X) (hp : ∀ i, τ i ≤ p) (hL : bwT p L) (hR : bwT p R) :
    ∀ (ks : List (Fin l)), ks.Pairwise (· ≤ ·) → ∀ q : ClockLevel, q ≤ p → (∀ i ∈ ks, q ≤ τ i) →
      bwT q (ks.foldr (fun i T => CompactTree.fork (τ i) (CompactForest.cons (c i false)
        (CompactForest.cons (c i true) (CompactForest.cons T CompactForest.nil))))
        (CompactTree.fork p (CompactForest.cons L (CompactForest.cons R CompactForest.nil))))
  | [], _, q, hqp, _ =>
    (bwT_fork_iff _ _ _).2 ⟨hqp, (bwF_cons_iff _ _ _).2 ⟨hL, (bwF_cons_iff _ _ _).2 ⟨hR, bwF_nil _⟩⟩⟩
  | i :: ks, hpw, q, hqp, hq => by
    have hrel := List.pairwise_cons.1 hpw
    have ih := foldr_bw τ hmono c hc p L R hp hL hR ks hrel.2 (τ i) (hp i)
      (fun j hj => hmono (hrel.1 j hj))
    exact (bwT_fork_iff _ _ _).2 ⟨hq i (by simp), (bwF_cons_iff _ _ _).2 ⟨hc i false,
      (bwF_cons_iff _ _ _).2 ⟨hc i true, (bwF_cons_iff _ _ _).2 ⟨ih, bwF_nil _⟩⟩⟩⟩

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

private theorem tt_choose {E X : Type} [MeasurableSpace E] {F : E → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left)
    (hR : Measurable w.right) (x : X) {q : E → ClockLevel} (hq : Measurable q) :
    TreeTestMeasurable (fun e T => T.choose w x (q e) (F e)) := by
  intro t
  exact (choose_measurable w hL hR x t hF).comp
    (measurable_fst.prodMk ((hq.comp measurable_fst).prodMk measurable_snd))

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

private theorem tt_psi {Z : Type} [MeasurableSpace Z] {n l : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (w : CompactWeights) [SFinite w.free] (hwL : Measurable w.left) (hwR : Measurable w.right)
    (slot : Fin l) (side : Bool) (a b : JointName l) (A : Finset ℕ)
    (l₀ r₀ : Name (JointName l)) (τ : Z → Fin l → Level) (hτ : ∀ k, Measurable fun z => τ z k)
    (G : Z → JointTest l D.N) (hG : ∀ y, Measurable fun z => G z y)
    (s pl : Z → Level) (hs : Measurable s) (hpl : Measurable pl) :
    TreeTestMeasurable (fun (z : Z) (V : CompactTree (Name (JointName l))) =>
      (CompactTree.twig (Sum.inl a)).choose w l₀ (s z) (fun L =>
        (CompactTree.twig (Sum.inl b)).choose w r₀ (s z) (fun R =>
          Sites.scalarFactor Q D.profile.val (pair a b) A (shortTwigTree (τ z) slot side V (s z) L R))) *
      Sites.endpointProductMoment D ht id (G z) A (shortTwigTree (τ z) slot side V (pl z)
        (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))) := by
  intro tV
  have hC : Measurable (fun p : Z × CompactShape.clocks tV =>
      (CompactTree.twig (Sum.inl a)).choose w l₀ (s p.1) (fun L =>
        (CompactTree.twig (Sum.inl b)).choose w r₀ (s p.1) (fun R =>
          Sites.scalarFactor Q D.profile.val (pair a b) A
            (shortTwigTree (τ p.1) slot side (CompactShape.realize tV p.2) (s p.1) L R)))) := by
    refine nested_meas (E := Z × CompactShape.clocks tV) w hwL hwR l₀ r₀ _ _ (hs.comp measurable_fst) ?_
    intro t1 t2
    exact tt_cm (tt_scal Q D.profile.val (pair a b) (abs_pair_le a b) A) (g := fun _ => ()) measurable_const
      (shortTwig_cm (E := (Z × CompactShape.clocks tV) × CompactShape.clocks t1 × CompactShape.clocks t2)
        (fun q => τ q.1.1) (fun k => (hτ k).comp (measurable_fst.comp measurable_fst)) slot side
        (U := fun q => CompactShape.realize tV q.1.2) ⟨tV, fun q => q.1.2, measurable_snd.comp measurable_fst, fun _ => rfl⟩
        (fun q => s q.1.1) (hs.comp (measurable_fst.comp measurable_fst))
        ⟨t1, fun q => q.2.1, measurable_fst.comp measurable_snd, fun _ => rfl⟩
        ⟨t2, fun q => q.2.2, measurable_snd.comp measurable_snd, fun _ => rfl⟩)
  have hP : Measurable (fun p : Z × CompactShape.clocks tV =>
      Sites.endpointProductMoment D ht id (G p.1) A (shortTwigTree (τ p.1) slot side
        (CompactShape.realize tV p.2) (pl p.1) (.leaf (l₀ ::ₘ Sum.inl a ::ₘ 0)) (.leaf (r₀ ::ₘ Sum.inl b ::ₘ 0)))) :=
    tt_cm (Sites.endpointProductMoment_measurable D ht id measurable_id G hG A) measurable_fst
      (shortTwig_cm (E := Z × CompactShape.clocks tV) (fun p => τ p.1) (fun k => (hτ k).comp measurable_fst)
        slot side (U := fun p => CompactShape.realize tV p.2) ⟨tV, fun p => p.2, measurable_snd, fun _ => rfl⟩
        (fun p => pl p.1) (hpl.comp measurable_fst)
        (CompactTree.ClockMeasurable.const _) (CompactTree.ClockMeasurable.const _))
  exact hC.mul hP

private theorem int_diff {μ : Measure ClockLevel} [IsFiniteMeasure μ] {S : Set ClockLevel}
    (hS : MeasurableSet S) {a b : ClockLevel → ℝ} (ha : Measurable a) (hb : Measurable b)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ∈ S, |a r - b r| ≤ C) :
    |(∫ r in S, a r ∂μ) - ∫ r in S, b r ∂μ| ≤ C * μ.real S := by
  have hbd : ∀ᵐ r ∂(μ.restrict S), ‖a r - b r‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS] with r hr
    simpa [Real.norm_eq_abs] using h r hr
  have hdi : Integrable (fun r => a r - b r) (μ.restrict S) :=
    Integrable.of_bound (ha.sub hb).aestronglyMeasurable C hbd
  have hmass : 0 ≤ C * μ.real S := mul_nonneg hC measureReal_nonneg
  by_cases hai : Integrable a (μ.restrict S)
  · have hbi : Integrable b (μ.restrict S) := by
      have he : b = fun r => a r - (a r - b r) := by funext r; ring
      rw [he]; exact hai.sub hdi
    rw [← integral_sub hai hbi]
    have h1 := norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs] at h1
    refine h1.trans (le_of_eq ?_)
    simp [measureReal_def]
  · have hbi : ¬ Integrable b (μ.restrict S) := by
      intro hbi
      apply hai
      have he : a = fun r => b r + (a r - b r) := by funext r; ring
      rw [he]; exact hbi.add hdi
    rw [integral_undef hai, integral_undef hbi]
    simpa using hmass

private theorem choose_leaf_eq {X : Type} (w : CompactWeights) (y : X) (lower : ClockLevel)
    (A : Multiset X) (f : CompactTree X → ℝ) :
    (CompactTree.leaf A).choose w y lower f =
      f (.leaf (y ::ₘ A)) - ∫ r in Ioc lower 1, f (CompactTree.branchAt r y (.leaf A)) ∂w.free := by
  simp only [CompactTree.choose]

private theorem choose_twig_eq {X : Type} (w : CompactWeights) (y z : X) (lower : ClockLevel)
    (f : CompactTree X → ℝ) :
    (CompactTree.twig z).choose w y lower f =
      f (.leaf (y ::ₘ z ::ₘ 0)) -
        ∫ r in Ioc lower 1, f (CompactTree.branchAt r y (CompactTree.twig z)) ∂w.free := by
  simp only [CompactTree.twig, CompactTree.choose]

private theorem choose_pair_eq {X : Type} (w : CompactWeights) (y : X) (lower r : ClockLevel)
    (t1 t2 : CompactTree X) (f : CompactTree X → ℝ) :
    (CompactTree.fork r (.cons t1 (.cons t2 .nil))).choose w y lower f =
      t1.choose w y r (fun u => f (.fork r (.cons u (.cons t2 .nil)))) +
        t2.choose w y r (fun u => f (.fork r (.cons t1 (.cons u .nil)))) +
        (w.left r - 2 * w.right r) * f (.fork r (.cons (CompactTree.twig y) (.cons t1 (.cons t2 .nil)))) -
        ∫ r' in Ioo lower r, f (CompactTree.branchAt r' y (.fork r (.cons t1 (.cons t2 .nil)))) ∂w.free := by
  simp only [CompactTree.choose, CompactTree.chooseChildren, CompactForest.length]
  push_cast
  ring

private theorem run_two_eq {X : Type} (w : CompactWeights) (q : ClockLevel) (old x y : X)
    (F : CompactTree X → ℝ) :
    (CompactTree.twig old).run w q [x, y] F =
      (CompactTree.twig old).choose w x q (fun U => U.choose w y q F) := by
  simp only [CompactTree.run]

private theorem twig_run_diff {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hwL : Measurable w.left) (hwR : Measurable w.right)
    (hfree : w.free.real univ ≤ 1) (hc : ∀ r, |w.left r - 2 * w.right r| ≤ 1)
    (q : ClockLevel) (old x y : X) (F₁ F₂ : CompactTree X → ℝ)
    (h₁ : TreeTestMeasurable (fun _ : Unit => F₁)) (h₂ : TreeTestMeasurable (fun _ : Unit => F₂))
    (P : CompactTree X → Prop) {B : ℝ} (hB : 0 ≤ B) (hP : ∀ U, P U → |F₁ U - F₂ U| ≤ B)
    (p1 : P (.leaf (y ::ₘ x ::ₘ old ::ₘ 0)))
    (p2 : ∀ r ∈ Ioc q 1, P (CompactTree.branchAt r y (.leaf (x ::ₘ old ::ₘ 0))))
    (p3 : ∀ r ∈ Ioc q 1,
      P (.fork r (.cons (.leaf (y ::ₘ old ::ₘ 0)) (.cons (CompactTree.twig x) .nil))))
    (p4 : ∀ r ∈ Ioc q 1, ∀ r' ∈ Ioc r 1,
      P (.fork r (.cons (CompactTree.branchAt r' y (CompactTree.twig old))
        (.cons (CompactTree.twig x) .nil))))
    (p5 : ∀ r ∈ Ioc q 1,
      P (.fork r (.cons (CompactTree.twig old) (.cons (.leaf (y ::ₘ x ::ₘ 0)) .nil))))
    (p6 : ∀ r ∈ Ioc q 1, ∀ r' ∈ Ioc r 1,
      P (.fork r (.cons (CompactTree.twig old)
        (.cons (CompactTree.branchAt r' y (CompactTree.twig x)) .nil))))
    (p7 : ∀ r ∈ Ioc q 1,
      P (.fork r (.cons (CompactTree.twig y) (.cons (CompactTree.twig old)
        (.cons (CompactTree.twig x) .nil)))))
    (p8 : ∀ r ∈ Ioc q 1, ∀ r' ∈ Ioo q r,
      P (CompactTree.branchAt r' y (.fork r (.cons (CompactTree.twig old)
        (.cons (CompactTree.twig x) .nil))))) :
    |(CompactTree.twig old).run w q [x, y] F₁ - (CompactTree.twig old).run w q [x, y] F₂| ≤ 8 * B := by
  have hm : ∀ S, w.free.real S ≤ 1 := fun S => (measureReal_mono (subset_univ S)).trans hfree
  have hBm : ∀ S, B * w.free.real S ≤ B := fun S => mul_le_of_le_one_right hB (hm S)

  have mBr : ∀ (F : CompactTree X → ℝ), TreeTestMeasurable (fun _ : Unit => F) →
      ∀ T : CompactTree X, Measurable (fun r => F (CompactTree.branchAt r y T)) := fun F hF T =>
    (CompactTree.ClockMeasurable.branchAt (CompactTree.ClockMeasurable.const (E := ClockLevel) T)
      measurable_id y).test hF
  have mL : ∀ (F : CompactTree X → ℝ), TreeTestMeasurable (fun _ : Unit => F) →
      ∀ (r : ClockLevel) (T : CompactTree X),
      Measurable (fun r' => F (.fork r (.cons (CompactTree.branchAt r' y T)
        (.cons (CompactTree.twig x) .nil)))) := fun F hF r T =>
    (CompactTree.ClockMeasurable.fork (measurable_const (a := r))
      (CompactForest.ClockMeasurable.cons
        (CompactTree.ClockMeasurable.branchAt (CompactTree.ClockMeasurable.const (E := ClockLevel) T)
          measurable_id y)
        (CompactForest.ClockMeasurable.const _))).test hF
  have mR : ∀ (F : CompactTree X → ℝ), TreeTestMeasurable (fun _ : Unit => F) →
      ∀ (r : ClockLevel) (T : CompactTree X),
      Measurable (fun r' => F (.fork r (.cons (CompactTree.twig old)
        (.cons (CompactTree.branchAt r' y T) .nil)))) := fun F hF r T =>
    (CompactTree.ClockMeasurable.fork (measurable_const (a := r))
      (CompactForest.ClockMeasurable.cons (CompactTree.ClockMeasurable.const _)
        (CompactForest.ClockMeasurable.cons
          (CompactTree.ClockMeasurable.branchAt (CompactTree.ClockMeasurable.const (E := ClockLevel) T)
            measurable_id y)
          (CompactForest.ClockMeasurable.const _)))).test hF
  have mG : ∀ (F : CompactTree X → ℝ), TreeTestMeasurable (fun _ : Unit => F) →
      Measurable (fun r => (CompactTree.branchAt r x (CompactTree.twig old)).choose w y q F) := by
    intro F hF
    have hT : TreeTestMeasurable (fun (_ : Unit) (T : CompactTree X) => T.choose w y q F) :=
      tt_choose (F := fun _ => F) hF w hwL hwR y (q := fun _ => q) measurable_const
    exact (CompactTree.ClockMeasurable.branchAt
      (CompactTree.ClockMeasurable.const (E := ClockLevel) (CompactTree.twig old)) measurable_id x).test hT

  have hLeaf : |(CompactTree.leaf (x ::ₘ old ::ₘ 0)).choose w y q F₁ -
      (CompactTree.leaf (x ::ₘ old ::ₘ 0)).choose w y q F₂| ≤ 2 * B := by
    rw [choose_leaf_eq, choose_leaf_eq]
    have a1 := hP _ p1
    have a2 := int_diff (μ := w.free) measurableSet_Ioc (mBr F₁ h₁ _) (mBr F₂ h₂ _) hB
      (fun r hr => hP _ (p2 r hr))
    have a3 := hBm (Ioc q 1)
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

  have hBirth : ∀ r ∈ Ioc q 1,
      |(CompactTree.branchAt r x (CompactTree.twig old)).choose w y q F₁ -
        (CompactTree.branchAt r x (CompactTree.twig old)).choose w y q F₂| ≤ 6 * B := by
    intro r hr
    show |(CompactTree.fork r (.cons (CompactTree.twig old) (.cons (CompactTree.twig x) .nil))).choose
        w y q F₁ - (CompactTree.fork r (.cons (CompactTree.twig old)
          (.cons (CompactTree.twig x) .nil))).choose w y q F₂| ≤ 6 * B
    rw [choose_pair_eq, choose_pair_eq, choose_twig_eq, choose_twig_eq, choose_twig_eq,
      choose_twig_eq]
    have b1 := hP _ (p3 r hr)
    have b2 := int_diff (μ := w.free) measurableSet_Ioc (mL F₁ h₁ r _) (mL F₂ h₂ r _) hB
      (fun r' hr' => hP _ (p4 r hr r' hr'))
    have b3 := hP _ (p5 r hr)
    have b4 := int_diff (μ := w.free) measurableSet_Ioc (mR F₁ h₁ r _) (mR F₂ h₂ r _) hB
      (fun r' hr' => hP _ (p6 r hr r' hr'))
    have b5 : |(w.left r - 2 * w.right r) * F₁ (.fork r (.cons (CompactTree.twig y)
        (.cons (CompactTree.twig old) (.cons (CompactTree.twig x) .nil)))) -
        (w.left r - 2 * w.right r) * F₂ (.fork r (.cons (CompactTree.twig y)
        (.cons (CompactTree.twig old) (.cons (CompactTree.twig x) .nil))))| ≤ B := by
      rw [← mul_sub, abs_mul]
      calc _ ≤ 1 * B := mul_le_mul (hc r) (hP _ (p7 r hr)) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have b6 := int_diff (μ := w.free) measurableSet_Ioo (mBr F₁ h₁ _) (mBr F₂ h₂ _) hB
      (fun r' hr' => hP _ (p8 r hr r' hr'))
    have c1 := hBm (Ioc r 1)
    have c2 := hBm (Ioo q r)
    rw [abs_le] at b1 b2 b3 b4 b5 b6 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]
  rw [run_two_eq, run_two_eq, choose_twig_eq, choose_twig_eq]
  have d1 := int_diff (μ := w.free) (C := 6 * B) measurableSet_Ioc (mG F₁ h₁) (mG F₂ h₂)
    (by linarith) hBirth
  have d2 : 6 * B * w.free.real (Ioc q 1) ≤ 6 * B :=
    mul_le_of_le_one_right (by linarith) (hm _)
  rw [abs_le] at hLeaf d1 ⊢
  constructor <;> linarith [hLeaf.1, hLeaf.2, d1.1, d1.2]

private def Good {X : Type} (q : ClockLevel) (old x y : X) (U : CompactTree X) : Prop :=
  Sites.Before q U ∧ U.labels = old ::ₘ x ::ₘ y ::ₘ 0 ∧ U.orderedForks ∧ U.occupied ∧
    U.size ≤ 5 ∧ bwT q U

section families
variable {X : Type} (q : ClockLevel) (old x y : X)

private theorem g1 : Good q old x y (.leaf (y ::ₘ x ::ₘ old ::ₘ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h
  · show y ::ₘ x ::ₘ old ::ₘ 0 = old ::ₘ x ::ₘ y ::ₘ 0
    rw [Multiset.cons_swap y x, Multiset.cons_swap y old, Multiset.cons_swap x old]
  · simp [CompactTree.orderedForks]
  · simp [CompactTree.occupied]
  · simp [CompactTree.size]
  · exact bwT_leaf _ _

private theorem g2 {r : ClockLevel} (hr : r ∈ Ioc q 1) :
    Good q old x y (CompactTree.branchAt r y (.leaf (x ::ₘ old ::ₘ 0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.branchAt, CompactTree.twig,
      Multiset.cons_swap]
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.branchAt, CompactTree.twig]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.branchAt,
      CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.branchAt, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.branchAt, CompactTree.twig, hr.1.le]

private theorem g3 {r : ClockLevel} (hr : r ∈ Ioc q 1) :
    Good q old x y (.fork r (.cons (.leaf (y ::ₘ old ::ₘ 0)) (.cons (CompactTree.twig x) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, Multiset.cons_swap]
    exact Multiset.pair_comm y x
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.twig, hr.1.le]

private theorem g4 {r r' : ClockLevel} (hr : r ∈ Ioc q 1) (hr' : r' ∈ Ioc r 1) :
    Good q old x y (.fork r (.cons (CompactTree.branchAt r' y (CompactTree.twig old))
        (.cons (CompactTree.twig x) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.branchAt, CompactTree.twig]
    exact Multiset.pair_comm y x
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.branchAt, CompactTree.twig,
      hr'.1]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.branchAt,
      CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.branchAt, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.branchAt, CompactTree.twig, hr.1.le, hr'.1.le]

private theorem g5 {r : ClockLevel} (hr : r ∈ Ioc q 1) :
    Good q old x y (.fork r (.cons (CompactTree.twig old) (.cons (.leaf (y ::ₘ x ::ₘ 0)) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, Multiset.cons_swap]
    exact Multiset.pair_comm y x
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.twig, hr.1.le]

private theorem g6 {r r' : ClockLevel} (hr : r ∈ Ioc q 1) (hr' : r' ∈ Ioc r 1) :
    Good q old x y (.fork r (.cons (CompactTree.twig old)
        (.cons (CompactTree.branchAt r' y (CompactTree.twig x)) .nil))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.branchAt, CompactTree.twig,
      Multiset.cons_swap]
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.branchAt, CompactTree.twig,
      hr'.1]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.branchAt,
      CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.branchAt, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.branchAt, CompactTree.twig, hr.1.le, hr'.1.le]

private theorem g7 {r : ClockLevel} (hr : r ∈ Ioc q 1) :
    Good q old x y (.fork r (.cons (CompactTree.twig y) (.cons (CompactTree.twig old)
        (.cons (CompactTree.twig x) .nil)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    exact Multiset.pair_comm y x
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.twig]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.twig, hr.1.le]

private theorem g8 {r r' : ClockLevel} (_hr : r ∈ Ioc q 1) (hr' : r' ∈ Ioo q r) :
    Good q old x y (CompactTree.branchAt r' y (.fork r (.cons (CompactTree.twig old)
        (.cons (CompactTree.twig x) .nil)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 cs h; cases h; exact hr'.1
  · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.branchAt, CompactTree.twig]
  · simp [CompactTree.orderedForks, CompactTree.orderedForest, CompactTree.branchAt, CompactTree.twig,
      hr'.2]
  · simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length, CompactTree.branchAt,
      CompactTree.twig]
  · simp [CompactTree.size, CompactForest.size, CompactTree.branchAt, CompactTree.twig]
  · simp [bwT, bwF, CompactTree.branchAt, CompactTree.twig, hr'.1.le, hr'.2.le]

end families

public theorem TwigSumControl : SKSharp.Twig.SumControlStatement := by
  intro f b l e τ hmono G s s' p p' hs hss hp hpp B hB hU
  let ν := freeMeasure b.D
  have : IsFiniteMeasure ν := parisiFreeMeasure_finite b.D.profile.val b.D.s
  let w := CompactWeights.ofFree b.D.s ν
  have : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hwL : Measurable w.left := CompactWeights.ofFree_left_measurable b.D.s ν
  have hwR : Measurable w.right := CompactWeights.ofFree_right_measurable b.D.s ν
  have hMass : b.D.s + ν.real univ ≤ 1 := (Sites.freeMass b.D).le
  have hfree : w.free.real univ ≤ 1 := by
    change ν.real univ ≤ 1
    linarith [b.D.floorRange.1]
  have hρO : hardStart b.O.N ≤ b.O.ρ := by
    rw [b.node.1, b.node.2.2.1]
    exact b.hρ
  have hatom : ∀ z, ν {z} = 0 := fun z => SKSharp.trialCenterAtomless b.O b.D hρO b.pen z
  have hc : ∀ r, |w.left r - 2 * w.right r| ≤ 1 := by
    intro r
    have he : w.left r = w.right r := congrFun (CompactWeights.ofFree_cdf_eq b.D.s ν hatom) r
    have hr := CompactWeights.ofFree_cdf_range b.D.s ν b.D.floorRange.1.le hMass r
    rw [he, abs_le]
    exact ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩
  let Ψ : Level → Level → SKSharp.Twig.Tree l → ℝ := fun s p V =>
    (CompactTree.twig (Sum.inl ((none, false) : JointName l))).choose w e.left s (fun L =>
      (CompactTree.twig (Sum.inl ((none, true) : JointName l))).choose w e.right s (fun R =>
        Sites.scalarFactor b.site b.D.profile.val (pair ((none, false) : JointName l) (none, true))
          {e.i, e.j} (shortTwigTree τ e.slot e.side V s L R))) *
    Sites.endpointProductMoment b.D b.ht.1 id G {e.i, e.j} (shortTwigTree τ e.slot e.side V p
      (.leaf (e.left ::ₘ Sum.inl ((none, false) : JointName l) ::ₘ 0))
      (.leaf (e.right ::ₘ Sum.inl ((none, true) : JointName l) ::ₘ 0)))
  have hΨm : ∀ s p, TreeTestMeasurable (fun _ : Unit => Ψ s p) := fun s p =>
    tt_psi (Z := Unit) b.D b.ht.1 b.site w hwL hwR e.slot e.side (none, false) (none, true)
      {e.i, e.j} e.left e.right (fun _ => τ) (fun _ => measurable_const) (fun _ => G)
      (fun _ => measurable_const) (fun _ => s) (fun _ => p) measurable_const measurable_const
  have hΨ : ∀ s p, (∀ i, τ i ≤ p) → ∀ V, bwT (τ e.slot) V →
      Ψ s p V = SKSharp.Twig.coeff b e τ s V * SKSharp.Twig.raw b e τ G p V := by
    intro s p hp V hV
    have hcV : ∀ (k : Fin l) (b' : Bool), bwT (τ k)
        (if k = e.slot ∧ b' = e.side then V else CompactTree.twig (Sum.inl (some k, b'))) := by
      intro k b'
      split_ifs with h
      · obtain ⟨rfl, -⟩ := h
        exact hV
      · exact bwT_leaf _ _
    have hbw := foldr_bw τ hmono _ hcV p
      (.leaf (e.left ::ₘ Sum.inl ((none, false) : JointName l) ::ₘ 0))
      (.leaf (e.right ::ₘ Sum.inl ((none, true) : JointName l) ::ₘ 0))
      hp (bwT_leaf _ _) (bwT_leaf _ _) (List.finRange l)
      ((List.pairwise_lt_finRange l).imp le_of_lt) 0 zero_le (fun k _ => zero_le)
    simp only [Ψ, SKSharp.Twig.coeff, SKSharp.Twig.raw]
    congr 1
    exact (productMoment_eq_endpoint b.D b.ht.1 G _ _ hbw).symm
  have hgrp : ∀ s p, (∀ i, τ i ≤ p) → SKSharp.Twig.group b e τ G s p =
      (CompactTree.twig e.old).run w (τ e.slot) [e.x, e.y] (Ψ s p) := by
    intro s p hp
    have h0 : SKSharp.Twig.group b e τ G s p =
        (CompactTree.twig e.old).run w (τ e.slot) [e.x, e.y]
          (fun V => SKSharp.Twig.coeff b e τ s V * SKSharp.Twig.raw b e τ G p V) := rfl
    rw [h0]
    exact run_congr_bw _ _ _ _ _ _ (bwT_leaf _ _) (fun V hV => (hΨ s p hp V hV).symm)
  have hp' : ∀ i, τ i ≤ p' := fun i => (hp i).trans hpp
  rw [hgrp s' p' hp', hgrp s p hp]
  have hval : ∀ V, Good (τ e.slot) e.old e.x e.y V → e.valid (τ e.slot) V := by
    intro V h
    unfold SKSharp.Twig.Arm.valid
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  refine twig_run_diff w hwL hwR hfree hc (τ e.slot) e.old e.x e.y (Ψ s' p') (Ψ s p)
    (hΨm _ _) (hΨm _ _) (Good (τ e.slot) e.old e.x e.y) hB ?_ (g1 _ _ _ _)
    (fun r hr => g2 _ _ _ _ hr) (fun r hr => g3 _ _ _ _ hr) (fun r hr r' hr' => g4 _ _ _ _ hr hr')
    (fun r hr => g5 _ _ _ _ hr) (fun r hr r' hr' => g6 _ _ _ _ hr hr') (fun r hr => g7 _ _ _ _ hr)
    (fun r hr r' hr' => g8 _ _ _ _ hr hr')
  intro V hV
  rw [hΨ s' p' hp' V hV.2.2.2.2.2, hΨ s p hp V hV.2.2.2.2.2]
  exact hU V (hval V hV)

end
end SKSharp.Short.Proofs
