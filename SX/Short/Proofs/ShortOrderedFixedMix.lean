module
public import SX.Short.Statements.OrderedCurrent
import ShortMixedResidualPayoff
import ShortMixedJointFork
import ShortMixedAnchorForkRead
import ShortMixedSlotStamp
import ShortMixedRetainedSupport
import PlacementCombFrame
import UQScalarSingleton
import KScalarTreeSlope
import KCompactWindowSupport
import EnergyThermalRank
import EnergyThermalGeometry

open MeasureTheory ProbabilityTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology ENNReal

namespace SKSharp.Short.Proofs

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactShape Heat.CompactTree
  Heat.Spine Heat.CompactRow Scalar Cavity Thermal UpperFlank ShortOrderedData

noncomputable section

private theorem predictor_past (D : Trial) (ht : 0 < D.ρ) {t p : Level} (hp : t ≤ p) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht t) :=
  ((nativePairRead_measurable D ht t _).comp (adapted_anisotropicNativeObservation _ _ t)).mono
    ((anisotropicBrownianFiltration D.N).mono (Real.toNNReal_mono hp)) le_rfl

private theorem bounded_integral_read {Ω Ω' Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Z] [Finite Z] [MeasurableSingletonClass Z] [decEqZ : DecidableEq Z]
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Type} [mB : MeasurableSpace B] {f : Ω → B} {f' : Ω' → B}
    {v : Ω → Z} {v' : Ω' → Z} (hf : Measurable f) (hf' : Measurable f')
    (hv : Measurable v) (hv' : Measurable v')
    (h : ∀ (W : B → ℝ), Measurable W → (∃ C, ∀ b, ‖W b‖ ≤ C) → ∀ z : Z,
      (∫ x, W (f x) * (if v x = z then 1 else 0) ∂μ) =
      ∫ x, W (f' x) * (if v' x = z then 1 else 0) ∂ν)
    (F : B → Z → ℝ) (hF : ∀ z, Measurable (fun b => F b z))
    {C : ℝ} (hC : ∀ b z, ‖F b z‖ ≤ C) :
    (∫ x, F (f x) (v x) ∂μ) = ∫ x, F (f' x) (v' x) ∂ν := by
  let _ := Fintype.ofFinite Z
  have expand (b : B) (z : Z) : F b z = ∑ j : Z, F b j * (if z = j then 1 else 0) := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hi {A : Type} [MeasurableSpace A] {η : Measure A} [IsFiniteMeasure η]
      {g : A → B} {w : A → Z} (hg : Measurable g) (hw : Measurable w) (j : Z) :
      Integrable (fun x => F (g x) j * (if w x = j then 1 else 0)) η := by
    apply Integrable.of_bound (((hF j).comp hg).mul
      (measurable_const.ite (hw (measurableSet_singleton j)) measurable_const)).aestronglyMeasurable C
    exact .of_forall fun x => by
      change ‖F (g x) j * (if w x = j then 1 else 0)‖ ≤ C
      by_cases hx : w x = j
      · simpa only [hx,ite_true,mul_one] using hC (g x) j
      · simp only [hx,ite_false,mul_zero,norm_zero]
        exact (norm_nonneg _).trans (hC (g x) j)
  rw [integral_congr_ae (.of_forall fun x => expand (f x) (v x)),
    integral_congr_ae (.of_forall fun x => expand (f' x) (v' x))]
  rw [integral_finsetSum _ (fun j _ => hi (η := μ) (g := f) (w := v) hf hv j),
    integral_finsetSum _ (fun j _ => hi (η := ν) (g := f') (w := v') hf' hv' j)]
  exact Finset.sum_congr rfl fun j _ => h _ (hF j) ⟨C, fun b => hC b j⟩ j

variable {O : Type}
private theorem count_one {X : Type} {S : Multiset X} (hn : S.Nodup) {x : X} (hx : x ∈ S) :
    @Multiset.count X (Classical.decEq X) x S = 1 :=
  @Multiset.count_eq_one_of_mem X (Classical.decEq X) x S hn hx

private theorem forkSpins_measurable [Fintype O] (D : Trial) (S : Spine (Name O)) (p : Level)
    (P : CompactForest (Name O)) (M : Finset (Name O)) :
    Measurable (fun z : Spine.ForkSample D.N S P =>
      readNames M (S.continuationShape (.fork p P)) (S.readFork p P z)) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p P))
  exact (measurable_of_finite
    (readNames M (S.continuationShape (.fork p P)) :
      Outcome (Configuration D.N) (S.continuationShape (.fork p P)) → _)).comp
    (S.readFork_measurable p P)

private theorem anchored_fork_read (D : Trial) (ht : 0 < D.ρ) [Fintype O]
    {T : CompactTree (Name O)} (hT : T.forward 0) (hn : T.labels.Nodup)
    (a : O) (S : Spine (Name O)) (A : Multiset (Name O)) (ha : Sum.inl a ∈ A)
    (he : T = S.plug (.leaf A)) (Q : Spine (Name O)) (p : Level) (P : CompactForest (Name O))
    (he' : T = Q.plug (.fork p P)) (ha' : Sum.inl a ∈ forestLabels P)
    (M : Finset (Name O)) (hM : ∀ z ∈ M, z ∈ T.labels)
    (F : AnisotropicDisorderBrownianSample D.N → Assignment (Configuration D.N) M → ℝ)
    (hF : ∀ w, Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => F ω w))
    {B : ℝ} (hB : ∀ ω w, ‖F ω w‖ ≤ B) :
    (∫ z : AnchoredOutcome D S, F z.1.1
      (readNames M (S.sideSpinShape A) (S.readSideSpin A z)) ∂anchoredLaw D ht S) =
    ∫ z : Spine.ForkSample D.N Q P, F z.1
      (readNames M (Q.continuationShape (.fork p P)) (Q.readFork p P z))
      ∂Q.forkLaw (trialCompleted D ht) D.profile.val D.s p P := by
  let _ := anchoredLaw_probability D ht S
  let _ := Q.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  have hm : anisotropicBrownianFiltration D.N (p : ℝ).toNNReal ≤ (inferInstance : MeasurableSpace (AnisotropicDisorderBrownianSample D.N)) :=
    (anisotropicBrownianFiltration D.N).le _
  have hN (x : Name O) (hx : x ∈ M) := count_one hn (hM x hx)
  have hfoc : T.focus (.inl a) = some ⟨S,A⟩ := by
    rw [he]
    exact S.focus_plug _ _ ha (S.omitsOutside_of_plug_nodup (.leaf A) (he ▸ hn) ha)
  refine bounded_integral_read (decEqZ := Classical.decEq _) (mB := anisotropicBrownianFiltration D.N (p : ℝ).toNNReal)
    (μ := anchoredLaw D ht S) (ν := Q.forkLaw (trialCompleted D ht) D.profile.val D.s p P)
    (f := fun z : AnchoredOutcome D S => z.1.1) (f' := fun z : Spine.ForkSample D.N Q P => z.1)
    (v := fun z => readNames M (S.sideSpinShape A) (S.readSideSpin A z))
    (v' := fun z => readNames M (Q.continuationShape (.fork p P)) (Q.readFork p P z))
    (measurable_fst.fst.mono le_rfl hm) (measurable_fst.mono le_rfl hm)
    ((measurable_of_finite
      (readNames M (S.sideSpinShape A) : Outcome (Configuration D.N) (S.sideSpinShape A) → _)).comp
      (S.readSideSpin_measurable A)) (forkSpins_measurable D Q p P M)
    ?_ F hF hB
  intro W hW hBW z
  obtain ⟨C,hC⟩ := hBW
  let g : Assignment (Configuration D.N) M → ℝ :=
    fun w => @ite ℝ (w = z) (Classical.propDecidable _) 1 0
  have h₁ := S.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M g W
    (hW.mono hm le_rfl) hC (he ▸ hN)
  have h₂ := CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s Q p P
    (.inl a) ha' (he' ▸ hT) (he' ▸ hn) M g (he' ▸ hN) W hW hC
  rw [← he'] at h₂
  rw [CompactTree.anchoredNamed,hfoc,Option.elim_some] at h₂
  exact h₁.symm.trans h₂

private theorem fork_count {X : Type} (S : Spine X) (p : Level) (P : CompactForest X)
    (hn : (S.plug (.fork p P)).labels.Nodup) {x : X} (hx : x ∈ forestLabels P) :
    (forestShapeLabels (forestShapeOf P).1).count x = 1 := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
  rw [Spine.plug_labels, CompactTree.labels, Multiset.nodup_add] at hn
  exact Multiset.count_eq_one_of_mem hn.2.1 hx

private theorem anchored_pair_square (D : Trial) (ht : 0 < D.ρ) [Fintype O]
    {T : CompactTree (Name O)} (hT : T.forward 0) (hn : T.labels.Nodup)
    (a : O) (S : Spine (Name O)) (A : Multiset (Name O)) (ha : Sum.inl a ∈ A)
    (he : T = S.plug (.leaf A)) (Q : Spine (Name O)) (p : Level) (P : CompactForest (Name O))
    (he' : T = Q.plug (.fork p P)) (ha' : Sum.inl a ∈ forestLabels P)
    (x y : Name O) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (hxy : separatedAtFork x y P) :
    (∫ z : AnchoredOutcome D S, (centeredDrawOverlap D p
      (anchoredSpins D S A z x, anchoredSpins D S A z y) - anchorPredictor D ht p z.1.1)^2
      ∂anchoredLaw D ht S) = physicalThermalSquare D p := by
  let M : Finset (Name O) := ⟨T.labels, hn⟩
  have hM (v : Name O) (hv : v ∈ M) : v ∈ T.labels := hv
  have hc (v : Name O) (hv : v ∈ M) := count_one hn (hM v hv)
  have hx' : x ∈ M := show x ∈ T.labels from he'.symm ▸ Q.mem_plug (.fork p P) hx
  have hy' : y ∈ M := show y ∈ T.labels from he'.symm ▸ Q.mem_plug (.fork p P) hy
  let F (ω : AnisotropicDisorderBrownianSample D.N) (w : Assignment (Configuration D.N) M) :=
    (centeredDrawOverlap D p (readAssignment w x,readAssignment w y) - anchorPredictor D ht p ω)^2
  have hB (ω) (w) : ‖F ω w‖ ≤ 16 := by
    rw [show F ω w = _ ^ 2 from rfl,norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (centeredDrawOverlap_bound D p _) (anchorPredictor_bound D ht p ω))) 2).trans_eq ?_
    norm_num
  have h := anchored_fork_read D ht hT hn a S A ha he Q p P he' ha' M hM F
    (fun _ => (measurable_const.sub (predictor_past D ht le_rfl)).pow_const 2) hB
  have hQ := (Q.clockOrdered_plug 0 (.fork p P)).mp (he' ▸ hT)
  have hS := Q.forkResidual_square_path D ht hQ.2.1 p P hQ.2.2.2 x y hxy
    (fork_count Q p P (he' ▸ hn) hx) (fork_count Q p P (he' ▸ hn) hy) (fun _ => 1)
  let _ := Q.trialSideKernel_markov D
  have hOne (ω : Sample D) :
      (∫ _ : SideOutcome D.N Q, (1 : ℝ) ∂Q.trialSideKernel D ω) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hOne' (ω : Path.Point D) :
      (∫ _ : SideOutcome D.N Q, (1 : ℝ) ∂Q.trialSideKernel D ω) = 1 := hOne ω
  simp only [one_mul, hOne', Energy.drawThermal_integral_eq] at hS
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (h.trans
    ((integral_congr_ae (.of_forall fun z => ?_)).trans hS))
  · dsimp only [F,anchoredSpins]
    rw [read_mem _ hx', read_mem _ hy']
  · dsimp only [F,forkResidual,forkPairTest]
    rw [Q.readFork_active p P M x hx' hx (he' ▸ hc x hx'),
      Q.readFork_active p P M y hy' hy (he' ▸ hc y hy')]
    rfl

private structure ForkView (T : CompactTree (Name O)) (p : Level) (a x y : Name O) where
  spine : Spine (Name O)
  children : CompactForest (Name O)
  tree_eq : T = spine.plug (.fork p children)
  anchor_mem : a ∈ forestLabels children
  left_mem : x ∈ forestLabels children
  right_mem : y ∈ forestLabels children
  separate : separatedAtFork x y children

private theorem anchored_pair_cancel (D : Trial) (ht : 0 < D.ρ) [Fintype O]
    {T : CompactTree (Name O)} (hT : T.forward 0) (hn : T.labels.Nodup)
    (a : O) (S : Spine (Name O)) (A : Multiset (Name O)) (ha : Sum.inl a ∈ A)
    (he : T = S.plug (.leaf A)) {t p : Level} (htp : t ≤ p) {x y : Name O}
    (V : ForkView T p (.inl a) x y)
    (R : Finset O) (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ w, ‖G w‖ ≤ C) (hDep : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hExt : ∀ o ∈ R, Sum.inl o ∈ V.spine.labels) :
    (∫ z : AnchoredOutcome D S, G (old (anchoredSpins D S A z)) *
       anchorPredictor D ht t z.1.1 * (centeredDrawOverlap D p
        (anchoredSpins D S A z x,anchoredSpins D S A z y) - anchorPredictor D ht p z.1.1)
      ∂anchoredLaw D ht S) = 0 := by
  let Q := V.spine
  let P := V.children
  let M : Finset (Name O) := ⟨T.labels,hn⟩
  have hM (v : Name O) (hv : v ∈ M) : v ∈ T.labels := hv
  have hc (v : Name O) (hv : v ∈ M) : @Multiset.count (Name O) (Classical.decEq _) v (Q.plug (.fork p P)).labels = 1 :=
    V.tree_eq ▸ count_one hn (hM v hv)
  have hx : x ∈ M := show x ∈ T.labels from V.tree_eq.symm ▸ Q.mem_plug (.fork p P) V.left_mem
  have hy : y ∈ M := show y ∈ T.labels from V.tree_eq.symm ▸ Q.mem_plug (.fork p P) V.right_mem
  have hR (o : O) (ho : o ∈ R) : Sum.inl o ∈ M := by
    change Sum.inl o ∈ T.labels
    rw [V.tree_eq,Spine.plug_labels]
    exact Multiset.mem_add.mpr (.inl (hExt o ho))
  let F (ω : AnisotropicDisorderBrownianSample D.N) (w : Assignment (Configuration D.N) M) :=
    G (old (readAssignment w)) * anchorPredictor D ht t ω *
      (centeredDrawOverlap D p (readAssignment w x,readAssignment w y) - anchorPredictor D ht p ω)
  have hB (ω) (w) : ‖F ω w‖ ≤ C * 2 * 4 := by
    simp only [F,norm_mul]
    exact mul_le_mul (mul_le_mul (hG _) (anchorPredictor_bound D ht t ω) (norm_nonneg _) hC)
      ((norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D p _)
        (anchorPredictor_bound D ht p ω)).trans_eq (by norm_num))) (norm_nonneg _) (by positivity)
  have h := anchored_fork_read D ht hT hn a S A ha he Q p P V.tree_eq V.anchor_mem M hM F
    (fun _ => (measurable_const.mul (predictor_past D ht htp)).mul
      (measurable_const.sub (predictor_past D ht le_rfl))) hB
  let H (σ : SideOutcome D.N Q) := G (fun o => Q.readSide σ (.inl o))
  let _ := forestOutcomeSingleton (S := Configuration D.N) Q.sideShape
  let W (z : AnisotropicDisorderBrownianSample D.N × SideOutcome D.N Q) :=
    H z.2 * anchorPredictor D ht t z.1
  have hP := (Q.clockOrdered_plug 0 (.fork p P)).mp (V.tree_eq ▸ hT) |>.2.2.2
  have hZero := Q.forkResidual_known_integral_zero D ht p P hP x y V.separate
    (fork_count Q p P (V.tree_eq ▸ hn) V.left_mem) (fork_count Q p P (V.tree_eq ▸ hn) V.right_mem) W
    (((measurable_of_finite H).comp measurable_snd).mul ((anchorPredictor_measurable D ht t).comp measurable_fst))
    (B := C * 2) (fun z => (norm_mul _ _).trans_le
      (mul_le_mul (hG _) (anchorPredictor_bound D ht t _) (norm_nonneg _) hC))
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (h.trans
    ((integral_congr_ae (.of_forall fun z => ?_)).trans hZero))
  · dsimp only [F,anchoredSpins]
    let w := readNames M (S.sideSpinShape A) (S.readSideSpin A z)
    have hG' : G (old (readAssignment w)) = G (old (readName (S.sideSpinShape A) (S.readSideSpin A z))) :=
      hDep _ _ (fun o ho => read_mem w (hR o ho))
    rw [hG',read_mem _ hx,read_mem _ hy]
  · dsimp only [F,W,H,forkResidual,forkPairTest]
    rw [Q.readFork_active p P M x hx V.left_mem (hc x hx),
      Q.readFork_active p P M y hy V.right_mem (hc y hy),
      hDep _ _ (fun o ho => Q.readFork_side p P M (.inl o) (hR o ho) (hExt o ho) (hc _ (hR o ho)) z)]
    rfl

private theorem anchored_cross_bound (D : Trial) (ht : 0 < D.ρ) [Fintype O]
    {T : CompactTree (Name O)} (hT : T.forward 0) (hn : T.labels.Nodup)
    (a : O) (S : Spine (Name O)) (A : Multiset (Name O)) (ha : Sum.inl a ∈ A)
    (he : T = S.plug (.leaf A)) {t p : Level} (htp : t ≤ p) (u v x y : Name O)
    (I : ForkView T t (.inl a) u v) (J : ForkView T p (.inl a) x y)
    (R : Finset O) (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ w, ‖G w‖ ≤ C) (hDep : ∀ f g, (∀ o ∈ R, f o = g o) → G f = G g)
    (hExt : ∀ o ∈ R, Sum.inl o ∈ J.spine.labels) :
    |∫ z : AnchoredOutcome D S, (G (old (anchoredSpins D S A z)) *
      centeredDrawOverlap D t (anchoredSpins D S A z u,anchoredSpins D S A z v)) *
      (centeredDrawOverlap D p (anchoredSpins D S A z x,anchoredSpins D S A z y) -
        anchorPredictor D ht p z.1.1) ∂anchoredLaw D ht S| ≤
      C/2 * (physicalThermalSquare D t + physicalThermalSquare D p) := by
  let L := anchoredLaw D ht S
  let _ := anchoredLaw_probability D ht S
  let g (z : AnchoredOutcome D S) := G (old (anchoredSpins D S A z))
  let X (z : AnchoredOutcome D S) := centeredDrawOverlap D t (anchoredSpins D S A z u,anchoredSpins D S A z v)
  let Y (z : AnchoredOutcome D S) := centeredDrawOverlap D p (anchoredSpins D S A z x,anchoredSpins D S A z y)
  let b (q : Level) (z : AnchoredOutcome D S) := anchorPredictor D ht q z.1.1
  let U := fun z => X z - b t z
  let V := fun z => Y z - b p z
  have hg : Measurable g := anchoredSpins_function_measurable D S A (fun z => G (old z))
  have hX : Measurable X := anchoredSpins_function_measurable D S A
    (fun z => centeredDrawOverlap D t (z u,z v))
  have hY : Measurable Y := anchoredSpins_function_measurable D S A
    (fun z => centeredDrawOverlap D p (z x,z y))
  have hb (q) : Measurable (b q) := (anchorPredictor_measurable D ht q).comp measurable_fst.fst
  have hu : Measurable U := hX.sub (hb t)
  have hv : Measurable V := hY.sub (hb p)
  have hbnd (q) (w : Configuration D.N × Configuration D.N) (z) : ‖centeredDrawOverlap D q w - b q z‖ ≤ 4 :=
    (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D q w)
      (anchorPredictor_bound D ht q z.1.1)).trans_eq (by norm_num))
  have hUb (z) : ‖U z‖ ≤ 4 := hbnd t _ z
  have hVb (z) : ‖V z‖ ≤ 4 := hbnd p _ z
  have hprod (f : AnchoredOutcome D S → ℝ) (hf : Measurable f) {B : ℝ}
      (hB : ∀ z, ‖f z‖ ≤ B) : Integrable (fun z => g z * f z * V z) L :=
    Integrable.of_bound ((hg.mul hf).mul hv).aestronglyMeasurable (C*B*4)
      (.of_forall fun z => (norm_mul _ _).trans_le
        (mul_le_mul ((norm_mul _ _).trans_le (mul_le_mul (hG _) (hB _) (norm_nonneg _) hC))
          (hVb _) (norm_nonneg _) (mul_nonneg hC ((norm_nonneg _).trans (hB z)))))
  have hcan : (∫ z, g z * b t z * V z ∂L) = 0 :=
    anchored_pair_cancel D ht hT hn a S A ha he htp J R G hC hG hDep hExt
  have intsq (f : AnchoredOutcome D S → ℝ) (hf : Measurable f)
      (hB : ∀ z, ‖f z‖ ≤ 4) : Integrable (fun z => f z ^ 2) L :=
    Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable 16 (.of_forall fun z =>
      (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (hB z) 2).trans_eq (by norm_num)))
  change |∫ z, g z * X z * V z ∂L| ≤ _
  rw [integral_congr_ae (.of_forall (fun z => show g z * X z * V z =
    g z * U z * V z + g z * b t z * V z by dsimp only [U]; ring)),
    integral_add (hprod U hu hUb) (hprod (b t) (hb t) (fun z => anchorPredictor_bound D ht t z.1.1)),
    hcan,add_zero]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (((intsq U hu hUb).add (intsq V hv hVb)).const_mul (C/2))
    (.of_forall fun z => ?_)).trans_eq ?_)
  · change |g z * U z * V z| ≤ (C/2) * (U z ^ 2 + V z ^ 2)
    rw [abs_mul,abs_mul]
    have h₁ : |g z| ≤ C := hG _
    have h₂ : |U z| * |V z| ≤ (U z ^ 2 + V z ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|U z| - |V z|),sq_abs (U z),sq_abs (V z)]
    calc
      _ ≤ C * (|U z| * |V z|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h₁ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := by
        rw [show C/2 * (U z ^ 2 + V z ^ 2) = C * ((U z ^ 2 + V z ^ 2)/2) by ring]
        exact mul_le_mul_of_nonneg_left h₂ hC
  · change (∫ z, (C/2) * (U z ^ 2 + V z ^ 2) ∂L) = _
    rw [integral_const_mul,integral_add (intsq U hu hUb) (intsq V hv hVb)]
    congr 1
    exact congrArg₂ (· + ·)
      (anchored_pair_square D ht hT hn a S A ha he I.spine t I.children I.tree_eq I.anchor_mem u v
        I.left_mem I.right_mem I.separate)
      (anchored_pair_square D ht hT hn a S A ha he J.spine p J.children J.tree_eq J.anchor_mem x y
        J.left_mem J.right_mem J.separate)

private abbrev prior (b : Bool) : Label := e (some 0,b)
private abbrev added (b : Bool) : Label := .inr b

private def history (aug : Bool) (q p : Level) : Observations (Name Label) :=
  (q,.inl (prior false),.inl (prior true)) ::
    if aug then [(p,.inl (added false),.inl (added true))] else []

private theorem frame_history (m : Mix) (r : Level) :
    m.frame.treeAt r = combTree (.inl a) (.inl b) r (history m.aug m.q m.p) := by
  rw [m.eq]
  cases h : m.aug <;>
    simp [history,jointAugment,past,jointPast,List.ofFn_succ,renameObservations,renameObserved]

private theorem local_levels {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {k : ℕ} {q p : Level} (h : d.Local k q p) : 0 < q ∧ q < p ∧ p < 1 := by
  have hs := h.strict
  change ((List.ofFn (![q] : Fin 1 → Level)) ++ [p]).Pairwise (· < ·) ∧
    ∀ z ∈ ((List.ofFn (![q] : Fin 1 → Level)) ++ [p]), z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D at hs
  have hl : (List.ofFn (![q] : Fin 1 → Level)) ++ [p] = [q,p] := by simp [List.ofFn_succ]
  rw [hl] at hs
  exact ⟨(hs.2 q (by simp)).1.1,by simpa using hs.1,(hs.2 p (by simp)).1.2⟩

private abbrev zeroStart (m : Mix) : Times := Function.update m.frame.clocks m.frame.vertex 0

mutual
  private theorem retime_stamps {X : Type} (σ : Times) (T : CompactTree X) :
      (T.retimeClocks σ).windowForks univ = (T.windowForks univ).map σ := by
    cases T with
    | leaf => rfl
    | fork p P => simp [CompactTree.retimeClocks,CompactTree.windowForks,retime_forest_stamps σ P]
  termination_by structural T

  private theorem retime_forest_stamps {X : Type} (σ : Times) (P : CompactForest X) :
      (P.retimeClocks σ).windowForks univ = (P.windowForks univ).map σ := by
    cases P with
    | nil => rfl
    | cons T P => simp [CompactForest.retimeClocks,CompactForest.windowForks,
        retime_stamps σ T,retime_forest_stamps σ P]
  termination_by structural P
end

private theorem base_stamps (m : Mix) :
    (m.frame.tree.windowForks univ).map (zeroStart m) =
      if m.aug then m.q ::ₘ m.p ::ₘ 0 ::ₘ 0 else m.q ::ₘ 0 ::ₘ 0 := by
  rw [← retime_stamps,show m.frame.tree.retimeClocks (zeroStart m) = m.frame.treeAt 0 from rfl,
    frame_history,comb_clocks]
  cases h : m.aug <;> simp [history,← Multiset.cons_coe]

private theorem base_stamps_unique (m : Mix) (hq : 0 < m.q) (hqp : m.q < m.p) :
    ((m.frame.tree.windowForks univ).map (zeroStart m)).Nodup := by
  rw [base_stamps]
  cases h : m.aug <;> simp [hq.ne.symm,hqp.ne,(hq.trans hqp).ne.symm]

private theorem old_value (m : Mix) (hq : 0 < m.q) (hqp : m.q < m.p)
    {z : Level} (hz : z ∈ m.frame.tree.forkNodes) (hzv : z ≠ m.frame.vertex) :
    m.frame.clocks z = m.q ∨ m.aug = true ∧ m.frame.clocks z = m.p := by
  let L := m.frame.tree.windowForks univ
  have hz' : z ∈ L := (m.frame.tree.mem_windowForks _ _).mpr ⟨mem_univ _,hz⟩
  have hv : m.frame.vertex ∈ L := (m.frame.tree.mem_windowForks _ _).mpr ⟨mem_univ _,m.frame.point⟩
  have hmem : zeroStart m z ∈ L.map (zeroStart m) := Multiset.mem_map_of_mem _ hz'
  have hinj := Multiset.inj_on_of_nodup_map (base_stamps_unique m hq hqp)
  have hv0 : zeroStart m m.frame.vertex = 0 := Function.update_self _ _ _
  have hn : zeroStart m z ≠ 0 := fun he => hzv (hinj z hz' m.frame.vertex hv (he.trans hv0.symm))
  rw [show L.map (zeroStart m) = _ from base_stamps m] at hmem
  cases ha : m.aug <;>
    simp only [ha,Bool.false_eq_true,ite_false,ite_true,Multiset.mem_cons,Multiset.notMem_zero,or_false] at hmem
  · exact Or.inl ((Function.update_of_ne hzv _ _).symm.trans (hmem.resolve_right hn))
  · rcases hmem with h | h | h
    · exact Or.inl ((Function.update_of_ne hzv _ _).symm.trans h)
    · exact Or.inr ⟨rfl,(Function.update_of_ne hzv _ _).symm.trans h⟩
    · exact (hn h).elim

private theorem frame_fixed_clock (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) {z : Level} (hz : z ∈ m.frame.tree.forkNodes) :
    σ z = m.start z := by
  apply hσ z
  intro hm
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hm)
  exact (m.frame.unused.2 w hw).2 hz

private theorem assigned_tree (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) {σ : Times}
    (hσ : m.fixed R σ) (r : Level) :
    m.frame.tree.retimeClocks (Function.update σ m.frame.vertex r) = m.frame.treeAt r := by
  apply m.frame.tree.retime_congr_forkNodes
  intro z hz
  by_cases hv : z = m.frame.vertex
  · subst z
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hv]
    simpa only [Mix.start,Function.update_of_ne hv] using frame_fixed_clock m hR hσ hz

private theorem route_top (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) {σ : Times}
    (hσ : m.fixed R σ) : σ 1 = 1 := by
  rw [hσ 1 (fun h => m.frame.top_preserved ((freeSlots_sub hR).subset h))]
  exact (Function.update_of_ne m.frame.top_ne m.p _).trans m.frame.atTop

private theorem route_entrance (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) {σ : Times}
    (hσ : m.fixed R σ) : σ m.frame.entrance = 0 := by
  have h : m.frame.entrance ∉ R.freeSlots := by
    intro hm
    obtain ⟨w,hw,hw'⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hm)
    exact (m.frame.unused.2 w hw).1 hw'
  rw [hσ _ h,Mix.start,Function.update_of_ne m.frame.entrance_ne,m.frame.atEntrance]

private theorem allowed_update (m : Mix) (R : Route (Name Label)) {σ : Times}
    (hσ : σ m.frame.vertex = m.p) (hA : R.allowed σ) :
    ∀ᶠ r : Level in 𝓝 m.p, R.allowed (Function.update σ m.frame.vertex r) := by
  let τ (r : Level) := Function.update σ m.frame.vertex r
  have hC (z : Level) : Continuous (fun r : Level => τ r z) := by
    by_cases hz : z = m.frame.vertex
    · subst z
      simp only [τ,Function.update_self]
      change Continuous (id : Level → Level)
      exact continuous_id
    · simpa only [τ,Function.update_of_ne hz] using continuous_const
  have he : τ m.p = σ := by dsimp only [τ]; rw [← hσ,Function.update_eq_self]
  have hlt (z u : Level) (h : σ z < σ u) : ∀ᶠ r in 𝓝 m.p, τ r z < τ r u :=
    (isOpen_lt (hC z) (hC u)).mem_nhds (show τ m.p z < τ m.p u by rwa [he])
  have hDraw : ∀ᶠ r in 𝓝 m.p, ∀ d ∈ R.draws.toFinset, d.Allows (τ r) := by
    apply (Filter.eventually_all_finset _).mpr
    intro d hd
    have h := hA d (List.mem_toFinset.mp hd)
    cases d with
    | stay => exact .of_forall fun _ => trivial
    | join => exact .of_forall fun _ => trivial
    | birth u z b =>
      cases b with
      | none => exact (hlt z u h.1).mono fun r hr => ⟨hr,(τ r u).property.2⟩
      | some b => exact (hlt z u h.1).and (hlt u b h.2)
  exact hDraw.mono fun _ hr d hd => hr d (List.mem_toFinset.mpr hd)

private theorem eventually_strict_route (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) (hA : R.allowed σ) (hq : 0 < m.q) (hqp : m.q < m.p) :
    ∀ᶠ r : Level in 𝓝[>] m.p, StrictAt 0 (R.tree.retimeClocks (Function.update σ m.frame.vertex r)) := by
  have hv := (frame_fixed_clock m hR hσ m.frame.point).trans (Function.update_self _ _ _)
  have h : ∀ᶠ r : Level in 𝓝[>] m.p, R.allowed (Function.update σ m.frame.vertex r) :=
    (allowed_update m R hv hA).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Ioi m.p),h] with r hr hAr
  have hEnt : Function.update σ m.frame.vertex r m.frame.entrance = 0 :=
    (Function.update_of_ne m.frame.entrance_ne _ _).trans (route_entrance m hR hσ)
  have h := order_route (Function.update σ m.frame.vertex r) hR
  rw [hEnt,assigned_tree m hR hσ] at h
  refine h.mpr ⟨?_,hAr⟩
  have hpr : m.p < r := hr
  rw [frame_history,comb_order]
  cases hm : m.aug <;> simp [history,hq,hqp,hpr,hqp.trans hpr,(hq.trans hqp).trans hpr,hq.trans hqp]

private theorem allowed_strict_witness (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) (hA : R.allowed σ) (hq : 0 < m.q) (hqp : m.q < m.p)
    (hp : m.p < 1) :
    ∃ r : Level, m.p < r ∧ StrictAt 0 (R.tree.retimeClocks (Function.update σ m.frame.vertex r)) ∧
      ∀ z ∈ insert 1 R.tree.forkNodes, z ≠ m.frame.vertex → σ z ≠ r := by
  let _ := nhdsWithin_Ioi_neBot' (a := m.p) (b := m.p) ⟨1,hp⟩ le_rfl
  have hne : ∀ᶠ r : Level in 𝓝[>] m.p, ∀ z ∈ insert 1 R.tree.forkNodes, z ≠ m.frame.vertex → σ z ≠ r :=
    (Filter.eventually_all_finset _).mpr fun z _ =>
      (eventually_ne_const_atRight m.p (σ z)).mono fun _ hr _ => hr
  have hleft : ∀ᶠ r : Level in 𝓝[>] m.p, r ∈ Ioi m.p := self_mem_nhdsWithin
  exact (hleft.and ((eventually_strict_route m hR hσ hA hq hqp).and hne)).exists

private def oldNames (aug : Bool) : List (Name Label) :=
  [.inl (prior false),.inl (prior true)] ++
    (if aug then [.inl (added false),.inl (added true)] else []) ++ [.inl a,.inl b]

private theorem base_labels (m : Mix) : m.frame.tree.labels = ↑(oldNames m.aug) := by
  rw [← show (m.frame.treeAt 0).labels = m.frame.tree.labels from CompactTree.retime_labels _ _,
    frame_history,comb_labels]
  cases h : m.aug <;> rfl

private theorem route_labels (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) :
    R.tree.labels = ((marks (O := Label) m.i ++ marks m.j ++ oldNames m.aug : List (Name Label)) : Multiset (Name Label)) := by
  rw [route_names hR,m.frame.fresh,base_labels,Multiset.coe_add]

private theorem panel_names (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) :
    R.tree.labels.Nodup ∧ (∀ b, mark m.i b ∈ R.tree.labels ∧ mark m.j b ∈ R.tree.labels) ∧
    (∀ z ∈ oldNames m.aug, z ∈ R.tree.labels) := by
  rw [route_labels m hR,Multiset.coe_nodup]
  refine ⟨?_,?_,fun z hz => Multiset.mem_coe.mpr (by simp [hz])⟩
  · cases h : m.aug <;>
      simp [oldNames,marks,mark,a,b,prior,added,e,jointInclusion,m.neq]
  · intro f
    cases f <;> simp [marks]

private theorem base_original_mem (m : Mix) :
    Sum.inl a ∈ oldNames m.aug ∧ Sum.inl b ∈ oldNames m.aug ∧
      ∀ f, Sum.inl (prior f) ∈ oldNames m.aug := by
  refine ⟨by simp [oldNames],by simp [oldNames],?_⟩
  intro f
  cases f <;> simp [oldNames]

mutual
  private theorem below_of_retime {X : Type} (σ : Times) (u : Level) (x : X) (B : Prop)
      (T : CompactTree X) (h : Below (σ u) x B (T.retimeClocks σ)) : Below u x B T := by
    cases T with
    | leaf => trivial
    | fork p P =>
      refine ⟨fun e => ?_,below_forest_of_retime σ u x B P h.2⟩
      subst p
      simpa only [CompactForest.retime_labels] using h.1 rfl
  termination_by structural T

  private theorem below_forest_of_retime {X : Type} (σ : Times) (u : Level) (x : X) (B : Prop)
      (P : CompactForest X) (h : BelowForest (σ u) x B (P.retimeClocks σ)) : BelowForest u x B P := by
    cases P with
    | nil => trivial
    | cons T P => exact ⟨below_of_retime σ u x B T h.1,below_forest_of_retime σ u x B P h.2⟩
  termination_by structural P
end

private theorem route_base_below (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) {x : Name Label} (hx : x ∈ oldNames m.aug)
    (B : Prop) (h : Below (zeroStart m u) x B (m.frame.treeAt 0)) : Below u x B R.tree := by
  have hn := (route_names hR) ▸ (panel_names m hR).1
  exact route_below m.frame.unused hR hn hu (by rw [base_labels]; exact hx)
    (below_of_retime (zeroStart m) u x B _ h)

private theorem anchor_below (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) : Below u (.inl a) True R.tree := by
  apply route_base_below m hR hu (base_original_mem m).1
  rw [frame_history]
  exact comb_current _ _ _ _ _

private theorem prior_outside (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) (f : Bool) (h : zeroStart m u ≠ m.q) :
    Below u (.inl (prior f)) False R.tree := by
  apply route_base_below m hR hu ((base_original_mem m).2.2 f)
  rw [frame_history]
  cases f <;> cases hm : m.aug <;>
    simp [history,comb_cons,comb_empty,scalarPairTree,Below,BelowForest,twig,forestLabels,CompactTree.labels,
      Ne.symm h,prior,a,b,added,e,jointInclusion]

private theorem prior_spine {m : Mix} {R : Route (Name Label)} (hR : R ∈ m.panels)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) (he : zeroStart m u ≠ m.q)
    {S : Spine (Name Label)} {P : CompactForest (Name Label)} (hT : R.tree = S.plug (.fork u P))
    (σ : Times) (f : Bool) : Sum.inl (prior f) ∈ (S.retimeClocks σ).labels := by
  rw [spineRetime_labels]
  exact Below.exterior S (hT ▸ prior_outside m hR hu f he)
    (hT ▸ (panel_names m hR).2.2 _ ((base_original_mem m).2.2 f))

private theorem augmented_clock (m : Mix) (h : m.aug = true) :
    ∃ u ∈ m.frame.tree.forkNodes, zeroStart m u = m.p := by
  have hp : m.p ∈ (m.frame.tree.windowForks univ).map (zeroStart m) := by simp [base_stamps,h]
  obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp hp
  exact ⟨u,((m.frame.tree.mem_windowForks _ _).mp hu).2,he⟩

private theorem added_below (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    (hm : m.aug = true) {u : Level} (hu : u ∈ m.frame.tree.forkNodes)
    (he : zeroStart m u = m.p) (hqp : m.q < m.p) (hp : 0 < m.p) (f : Bool) :
    Below u (.inl (added f)) True R.tree := by
  have hmem : Sum.inl (added f) ∈ oldNames m.aug := by cases f <;> simp [oldNames,hm]
  apply route_base_below m hR hu hmem
  rw [he,frame_history]
  cases f <;>
    simp [history,hm,comb_cons,comb_empty,scalarPairTree,Below,BelowForest,twig,forestLabels,
      CompactTree.labels,hqp.ne,hp.ne,prior,a,b,added,e,jointInclusion]

private theorem trim_prior (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) (r : Level) :
    ((R.tree.retimeClocks (Function.update σ m.frame.vertex r)).trimKeep
      (fun z => z ∈ oldNames m.aug)) = some (m.frame.treeAt r) := by
  rw [CompactTree.retime_trim,route_prune (l := m.frame.slots) (T := m.frame.tree)
      (keep := fun z => z ∈ oldNames m.aug) ?_ hR]
  · rw [← CompactTree.retime_trim,assigned_tree m hR hσ]
    apply CompactTree.trimKeep_all_reduced
    · rw [frame_history]
      exact comb_reduced _ _ _ _
    · intro z hz
      rwa [show (m.frame.treeAt r).labels = m.frame.tree.labels from CompactTree.retime_labels _ _,
        base_labels,Multiset.mem_coe] at hz
  · intro z hz
    have hz' := List.mem_map_of_mem (f := Prod.fst) hz
    rw [m.frame.fresh] at hz'
    rcases z with ⟨x,c⟩
    change x ∈ marks m.i ++ marks m.j at hz'
    simp only [marks,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl <;> cases h : m.aug <;> simp [mark,oldNames]

private theorem old_pair_shared (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) {r : Level}
    (ho : (R.tree.retimeClocks (Function.update σ m.frame.vertex r)).orderedForks)
    {x y : Name Label} (hx : x ∈ oldNames m.aug) (hy : y ∈ oldNames m.aug) :
    (R.tree.retimeClocks (Function.update σ m.frame.vertex r)).sharedLevel x y =
      (m.frame.treeAt r).sharedLevel x y := by
  have h := panel_names m hR
  have hn : (R.tree.retimeClocks (Function.update σ m.frame.vertex r)).labels.Nodup := by
    simpa only [CompactTree.retime_labels] using h.1
  exact (CompactTree.trim_pair_geometry (fun z => z ∈ oldNames m.aug) _ _ ho hx hy
    (count_one hn (by rw [CompactTree.retime_labels]; exact h.2.2 x hx))
    (count_one hn (by rw [CompactTree.retime_labels]; exact h.2.2 y hy))
    (trim_prior m hR hσ r)).2

private theorem base_anchor_split (m : Mix) (r : Level) :
    (m.frame.treeAt r).sharedLevel (.inl a) (.inl b) = r := by
  rw [frame_history]
  cases h : m.aug <;>
    simp [history,comb_cons,comb_empty,scalarPairTree,sharedLevel,sharedLevelForest,twig,forestLabels,
      CompactTree.labels,prior,a,b,added,e,jointInclusion]

private theorem base_added_split (m : Mix) (r : Level) (hm : m.aug = true) :
    (m.frame.treeAt r).sharedLevel (.inl (added false)) (.inl (added true)) = m.p := by
  rw [frame_history]
  simp [history,hm,comb_cons,comb_empty,scalarPairTree,sharedLevel,sharedLevelForest,twig,forestLabels,
    CompactTree.labels,prior,a,b,added,e,jointInclusion]

private theorem separated_unique {X : Type} (P : CompactForest X) (u : Level) (hu : u < 1)
    (h : u ∉ forestForkNodes P) (x y : X) (he : sharedLevelForest x y u P = u) :
    separatedAtFork x y P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons T P _ ih =>
    simp only [forestForkNodes,Finset.mem_union,not_or] at h
    rw [sharedLevelForest] at he
    by_cases hb : x ∈ T.labels ∧ y ∈ T.labels
    · exact False.elim (T.sharedLevel_ne_noClock u hu x y h.1 (by simpa only [ite_eq_left hb] using he))
    · exact ⟨hb,ih h.2 (by simpa only [ite_eq_right hb] using he)⟩

private theorem separated_retime {X : Type} (σ : Times) (P : CompactForest X) (x y : X) :
    separatedAtFork x y (P.retimeClocks σ) ↔ separatedAtFork x y P := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T P _ ih => simp only [CompactForest.retimeClocks,separatedAtFork,CompactTree.retime_labels,ih]

private theorem stamp_pair {X : Type} (T : CompactTree X) (hn : T.labels.Nodup)
    (S : Spine X) (P : CompactForest X) (u : Level) (hu : u < 1)
    (hT : T = S.plug (.fork u P)) (hS : S.avoidsWindow {u}) (hP : P.windowForks {u} = 0)
    {x y : X} (hx : x ∈ T.labels) (hy : y ∈ T.labels) (he : T.sharedLevel x y = u) :
    x ∈ forestLabels P ∧ y ∈ forestLabels P ∧ separatedAtFork x y P := by
  have hs := S.excludesClock_of_avoidsWindow {u} u (mem_singleton u) hS
  obtain ⟨h₁,h₂⟩ := S.mem_of_sharedLevel_excluded (.fork u P) u hu hs x y (hT ▸ hx) (hT ▸ hy) (hT ▸ he)
  have hs' := S.omitsOutside_of_plug_nodup (.fork u P) (hT ▸ hn) h₂
  rw [hT,S.sharedLevel_plug (.fork u P) x y h₁ h₂ hs'] at he
  refine ⟨h₁,h₂,separated_unique P u hu (fun h => ?_) x y he⟩
  have hh := (P.mem_windowForks {u} u).mpr ⟨mem_singleton u,h⟩
  rw [hP] at hh
  exact Multiset.notMem_zero _ hh

private def retimed_view {T : CompactTree (Name O)} (σ : Times)
    (S : Spine (Name O)) (P : CompactForest (Name O)) (u p : Level)
    (hp : σ u = p) (hT : T = S.plug (.fork u P)) {a x y : Name O}
    (ha : a ∈ forestLabels P) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (hs : separatedAtFork x y P) : ForkView (T.retimeClocks σ) p a x y where
  spine := S.retimeClocks σ
  children := P.retimeClocks σ
  tree_eq := by rw [hT,Spine.retime_plug,CompactTree.retimeClocks,hp]
  anchor_mem := by rwa [CompactForest.retime_labels]
  left_mem := by rwa [CompactForest.retime_labels]
  right_mem := by rwa [CompactForest.retime_labels]
  separate := (separated_retime σ P x y).mpr hs

mutual
  private theorem forward_limit {X Z : Type} {l : Filter Z} [l.NeBot]
      (T : CompactTree X) (σ : Z → Times) (τ : Times)
      (hσ : ∀ z, Tendsto (fun r => σ r z) l (𝓝 (τ z)))
      (a : Z → Level) (b : Level) (ha : Tendsto a l (𝓝 b))
      (h : ∀ᶠ r in l, (T.retimeClocks (σ r)).forward (a r)) :
      (T.retimeClocks τ).forward b := by
    cases T with
    | leaf => trivial
    | fork q P =>
      exact ⟨le_of_tendsto_of_tendsto ha (hσ q) (h.mono fun _ hr => hr.1),
        forest_forward_limit P σ τ hσ (fun r => σ r q) (τ q) (hσ q) (h.mono fun _ hr => hr.2)⟩
  termination_by structural T

  private theorem forest_forward_limit {X Z : Type} {l : Filter Z} [l.NeBot]
      (P : CompactForest X) (σ : Z → Times) (τ : Times)
      (hσ : ∀ z, Tendsto (fun r => σ r z) l (𝓝 (τ z)))
      (a : Z → Level) (b : Level) (ha : Tendsto a l (𝓝 b))
      (h : ∀ᶠ r in l, (P.retimeClocks (σ r)).forward (a r)) :
      (P.retimeClocks τ).forward b := by
    cases P with
    | nil => trivial
    | cons T P =>
      exact ⟨forward_limit T σ τ hσ a b ha (h.mono fun _ hr => hr.1),
        forest_forward_limit P σ τ hσ a b ha (h.mono fun _ hr => hr.2)⟩
  termination_by structural P
end

private theorem panel_forward (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) (hA : R.allowed σ) (hq : 0 < m.q) (hqp : m.q < m.p)
    (hp : m.p < 1) : (R.tree.retimeClocks σ).forward 0 := by
  let _ := nhdsWithin_Ioi_neBot' (a := m.p) (b := m.p) ⟨1,hp⟩ le_rfl
  have hv : σ m.frame.vertex = m.p :=
    (frame_fixed_clock m hR hσ m.frame.point).trans (Function.update_self _ _ _)
  have hV (z : Level) : Tendsto (fun r => Function.update σ m.frame.vertex r z)
      (𝓝[>] m.p) (𝓝 (σ z)) := by
    by_cases hz : z = m.frame.vertex
    · subst z
      rw [hv]
      simp only [Function.update_self]
      exact nhdsWithin_le_nhds
    · simp only [Function.update_of_ne hz]
      exact tendsto_const_nhds
  exact forward_limit R.tree (fun r => Function.update σ m.frame.vertex r) σ hV
    (fun _ => 0) 0 tendsto_const_nhds ((eventually_strict_route m hR hσ hA hq hqp).mono fun _ hr =>
      forward 0 _ (Deletion.from_strict hr.2))

mutual
  private theorem pair_stamp_mem {X : Type} (T : CompactTree X) (x y : X)
      (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hs : ¬T.shareLeaf x y) :
      T.sharedLevel x y ∈ T.forkNodes := by
    cases T with
    | leaf A => exact (hs ⟨hx,hy⟩).elim
    | fork p P => exact pair_stamp_forest_mem P x y p hs
  termination_by structural T

  private theorem pair_stamp_forest_mem {X : Type} (P : CompactForest X) (x y : X) (p : Level)
      (hs : ¬shareLeafForest x y P) : sharedLevelForest x y p P ∈ insert p (forestForkNodes P) := by
    cases P with
    | nil => simp [sharedLevelForest]
    | cons T P =>
      simp only [shareLeafForest,not_or] at hs
      rw [sharedLevelForest, forestForkNodes]
      split
      · next h => exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (pair_stamp_mem T x y h.1 h.2 hs.1))
      · next h =>
        rcases Finset.mem_insert.mp (pair_stamp_forest_mem P x y p hs.2) with eq | hm
        · exact Finset.mem_insert.mpr (.inl eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hm)
  termination_by structural P
end

private theorem excludes_later {X : Type} (S : Spine X) (σ : Times) (a v r : Level)
    (hS : SideAvoids ({v} : Set Level) S) (ho : (S.retimeClocks σ).ordered a)
    (hcut : (S.retimeClocks σ).cut a ≤ r) (hr : r < σ v) : S.excludesClock v := by
  induction S generalizing a with
  | hole => trivial
  | fork q L S R ih =>
    change a ≤ σ q ∧ (S.retimeClocks σ).ordered (σ q) at ho
    change (S.retimeClocks σ).cut (σ q) ≤ r at hcut
    have hq := ((Spine.le_cut ho.2).trans hcut).trans_lt hr
    exact ⟨fun e => (ne_of_lt hq) (congrArg σ e.symm), (hS.1 v (mem_singleton _)).1,
      ih (σ q) hS.2 ho.2 hcut, (hS.1 v (mem_singleton _)).2⟩

private theorem pair_in_cut_child {X : Type} (L R : CompactForest X) (C : CompactTree X)
    {u v : Level} (hv : v < 1) (hu : u ≠ v)
    (hL : v ∉ forestForkNodes L) (hR : v ∉ forestForkNodes R) {x y : X}
    (h : sharedLevelForest x y u (L.append (.cons C R)) = v) :
    x ∈ C.labels ∧ y ∈ C.labels := by
  rw [Rearranged.append_level] at h
  have h' : sharedLevelForest x y u (.cons C R) = v := by
    by_contra hn
    exact CompactForest.sharedLevel_ne_noClock v hv x y _ hn L hL h
  rw [sharedLevelForest] at h'
  by_cases hxy : x ∈ C.labels ∧ y ∈ C.labels
  · exact hxy
  · rw [ite_eq_right hxy] at h'
    exact (CompactForest.sharedLevel_ne_noClock v hv x y u hu R hR h').elim

private theorem window_empty_excludes {X : Type} {P : CompactForest X} {q : Level}
    (h : P.windowForks {q} = 0) : q ∉ forestForkNodes P := by
  intro hm
  have hh := (P.mem_windowForks {q} q).mpr ⟨mem_singleton _,hm⟩
  rw [h] at hh
  exact Multiset.notMem_zero _ hh

private theorem one_current_child (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) (huv : u ≠ m.frame.vertex)
    (S : Spine (Name Label)) (P : CompactForest (Name Label))
    (hT : R.tree = S.plug (.fork u P)) (hnd : (R.tree.windowForks univ).Nodup)
    (σ : Times) (hF : (R.tree.retimeClocks σ).forward 0) (hσ : σ u < σ m.frame.vertex)
    (hv : m.frame.vertex < 1) (hab : R.tree.sharedLevel (.inl a) (.inl b) = m.frame.vertex)
    (hj : R.tree.sharedLevel (mark m.j false) (mark m.j true) = m.frame.vertex) :
    ∃ (L : CompactForest (Name Label)) (C : CompactTree (Name Label)) (Z : CompactForest (Name Label)),
      P = L.append (.cons C Z) ∧
      Sum.inl a ∈ C.labels ∧ Sum.inl b ∈ C.labels ∧
      mark m.j false ∈ C.labels ∧ mark m.j true ∈ C.labels := by
  have hNames := panel_names m hR
  have ha : Sum.inl a ∈ forestLabels P :=
    (Below.in_fork S (hT ▸ anchor_below m hR hu)).mpr trivial
  have hS₁ : SideAvoids {m.frame.vertex} S := sides_avoid _ S ha (hT ▸ hNames.1) (by
    intro z hz
    have hz' := Set.mem_singleton_iff.mp hz
    subst z
    exact hT ▸ anchor_below m hR m.frame.point)
  have hO : ((S.retimeClocks σ).plug (.fork (σ u) (P.retimeClocks σ))).forward 0 := by
    rwa [← CompactTree.retimeClocks,← Spine.retime_plug,← hT]
  have hO' := (Spine.clockOrdered_plug _ _ _).mp hO
  have hS := excludes_later S σ 0 m.frame.vertex (σ u) hS₁ hO'.1 hO'.2.2.1 hσ
  have hLevel {x y : Name Label} (hx : x ∈ R.tree.labels) (hy : y ∈ R.tree.labels)
      (h : R.tree.sharedLevel x y = m.frame.vertex) : sharedLevelForest x y u P = m.frame.vertex := by
    obtain ⟨hx',hy'⟩ := S.mem_of_sharedLevel_excluded (.fork u P) _ hv hS x y
      (hT ▸ hx) (hT ▸ hy) (hT ▸ h)
    rw [hT,S.sharedLevel_plug (.fork u P) x y hx' hy'
      (S.omitsOutside_of_plug_nodup (.fork u P) (hT ▸ hNames.1) hy')] at h
    exact h
  have hAB := hLevel (hNames.2.2 _ (base_original_mem m).1) (hNames.2.2 _ (base_original_mem m).2.1) hab
  have hJ := hLevel (hNames.2.1 false).2 (hNames.2.1 true).2 hj
  have hw := unique_slot (T := R.tree) hnd ((route_has_slot hR _).mpr (.inr m.frame.point))
  rw [hT,S.windowForks_plug _ _ (S.avoidsWindow_singleton_of_excludesClock _ hS),
    CompactTree.windowForks,ite_eq_right (show u ∉ ({m.frame.vertex} : Set Level) from huv)] at hw
  obtain ⟨L,C,Z,Q,hP,hL,_,hZ,_⟩ := P.windowFork_unique_spine {m.frame.vertex} _ hw
  rw [hP] at hAB hJ
  exact ⟨L,C.plug (.fork m.frame.vertex Q),Z,hP,
    (pair_in_cut_child L Z _ hv huv (window_empty_excludes hL) (window_empty_excludes hZ) hAB).1,
    (pair_in_cut_child L Z _ hv huv (window_empty_excludes hL) (window_empty_excludes hZ) hAB).2,
    (pair_in_cut_child L Z _ hv huv (window_empty_excludes hL) (window_empty_excludes hZ) hJ).1,
    (pair_in_cut_child L Z _ hv huv (window_empty_excludes hL) (window_empty_excludes hZ) hJ).2⟩

mutual
  private theorem scalar_tree_parity {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (a : Level) (T : CompactTree X) (x : ℝ) :
      scalarTreeValue β μ a T (-x) = (-1 : ℝ)^T.labels.card * scalarTreeValue β μ a T x := by
    cases T with
    | leaf A =>
      change (if A.card % 2 = 0 then 1 else scalarMagnetization β μ a (-x)) =
        (-1 : ℝ)^A.card * (if A.card % 2 = 0 then 1 else scalarMagnetization β μ a x)
      by_cases h : A.card % 2 = 0
      · have he : Even A.card := ⟨A.card/2,by omega⟩
        rw [ite_eq_left h,ite_eq_left h,he.neg_one_pow,one_mul]
      · have he : Odd A.card := ⟨A.card/2,by omega⟩
        rw [ite_eq_right h,ite_eq_right h,he.neg_one_pow,neg_one_mul]
        exact parisiGradient_odd β hβ μ (a : ℝ) x a.property
    | fork q P =>
      let F := scalarForestValue β μ (max a q) P
      change compactTransition β μ a q F (-x) =
        (-1 : ℝ)^(forestLabels P).card * compactTransition β μ a q F x
      unfold compactTransition
      rw [scalarTransition_reflection β hβ μ _ _ _ (scalarForestPayoffJet β hβ μ _ P).continuous.measurable]
      have hp := funext (scalar_forest_parity β hβ μ (max a q) P)
      change (fun z => F (-z)) = (fun z => (-1 : ℝ)^(forestLabels P).card * F z) at hp
      rw [hp]
      unfold scalarTransitionExpectation
      rw [integral_const_mul]
  termination_by structural T

  private theorem scalar_forest_parity {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
      (a : Level) (P : CompactForest X) (x : ℝ) :
      scalarForestValue β μ a P (-x) = (-1 : ℝ)^(forestLabels P).card * scalarForestValue β μ a P x := by
    cases P with
    | nil => simp [scalarForestValue,forestLabels]
    | cons T P =>
      simp only [scalarForestValue,forestLabels,Multiset.card_add,pow_add,
        scalar_tree_parity β hβ μ a T x,scalar_forest_parity β hβ μ a P x]
      ring
  termination_by structural P
end

private theorem scalar_odd_abs {F : ℝ → ℝ} (J : BoundedPayoffJet F) (hF : Function.Odd F)
    {K : ℝ} (hK : 0 ≤ K) (hJ : ∀ w, ‖J.first w‖ ≤ K) (w : ℝ) : |F w| ≤ K * |w| := by
  have hL : LipschitzWith K.toNNReal F := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun z => (J.hasFirst z).differentiableAt)
    intro z
    rw [(J.hasFirst z).deriv]
    exact (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hK]; exact hJ z))
  simpa only [Real.dist_eq,hF.map_zero,sub_zero,Real.coe_toNNReal K hK] using hL.dist_le_mul w 0

private def scalarPrice (β : ℝ) : ℝ :=
  (scalarTreeSlopeCap β 17)^2 * scalarFieldSquareConstant β

private theorem scalar_price_nonneg (β : ℝ) : 0 ≤ scalarPrice β := by
  unfold scalarPrice scalarFieldSquareConstant
  positivity

private theorem scalar_price_mono {α β : ℝ} (hα : 0 ≤ α) (h : α ≤ β) :
    scalarPrice α ≤ scalarPrice β := by
  have hβ := hα.trans h
  unfold scalarPrice scalarFieldSquareConstant scalarTreeSlopeCap
  gcongr

private theorem compactTransition_abs_dom_local (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Level)
    {F H : ℝ → ℝ} (hM : Measurable H) {B : ℝ} (hB : ∀ y, ‖H y‖ ≤ B)
    (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |compactTransition β μ a b F x| ≤ compactTransition β μ a b H x := by
  unfold compactTransition scalarTransitionExpectation
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (compactTransition_integrable β μ a b hM hB x)
    (.of_forall fun _ => hF _))

private theorem odd_forest_price {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (S : Spine X) (t : Level) (P : CompactForest X) (keep : X → Bool)
    (hS : scalarSpineOrdered 0 S) (ht : S.cut 0 ≤ t) (hsize : P.size ≤ 17)
    (L R : CompactForest X) (V : CompactTree X)
    (he : selectForestMarks keep P = L.append (.cons V R))
    (hEven : Even (forestLabels (selectForestMarks keep P)).card)
    (hOdd : Odd V.labels.card) :
    |scalarSelected β μ keep (S.plug (.fork t P))| ≤ scalarPrice β * (t : ℝ) := by
  let K := scalarTreeSlopeCap β 17
  let F := maskedScalarForest β μ t keep P
  let W := L.append R
  have hW : Odd (forestLabels W).card := by
    rw [he,Spine.append_labels,forestLabels,Multiset.card_add,Multiset.card_add] at hEven
    dsimp only [W]
    rw [Spine.append_labels,Multiset.card_add]
    obtain ⟨k,hk⟩ := hEven
    obtain ⟨j,hj⟩ := hOdd
    refine ⟨k-j-1,by omega⟩
  have hsz : V.size + W.size ≤ 17 := by
    have h := (selectForestMarks_size keep P).trans_le hsize
    rw [he,size_append_forest,CompactForest.size] at h
    unfold W
    rw [size_append_forest]
    omega
  have hVodd : Function.Odd (scalarTreeValue β μ t V) := by
    intro x
    rw [scalar_tree_parity β hβ μ t V x,hOdd.neg_one_pow,neg_one_mul]
  have hWodd : Function.Odd (scalarForestValue β μ t W) := by
    intro x
    rw [scalar_forest_parity β hβ μ t W x,hW.neg_one_pow,neg_one_mul]
  have hv (x) := scalar_odd_abs (scalarTreePayoffJet β hβ μ t V) hVodd
    (scalarTreeSlopeCap_nonneg β 17) (fun z => (scalarTree_spatialSlope_bound β hβ μ t V z).trans
      (scalarTreeSlopeCap_mono β (show V.size ≤ 17 by omega))) x
  have hw (x) := scalar_odd_abs (scalarForestPayoffJet β hβ μ t W) hWodd
    (scalarTreeSlopeCap_nonneg β 17) (fun z => (scalarForest_spatialSlope_bound β hβ μ t W z).trans
      (scalarTreeSlopeCap_mono β (show W.size ≤ 17 by omega))) x
  let B (x : ℝ) := min 1 (K^2*x^2)
  have hB : Measurable B := (continuous_const.min (continuous_const.mul (continuous_id.pow 2))).measurable
  have hBb (x) : ‖B x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ B x from le_min (by norm_num) (by positivity))]
    exact min_le_left _ _
  have hD (x : ℝ) : |F x| ≤ B x := by
    apply le_min
    · exact norm_maskedScalarForest_le_one β μ t keep P x
    · have he' : F x = scalarTreeValue β μ t V x * scalarForestValue β μ t W x := by
        unfold F maskedScalarForest W
        rw [he,scalarForestValue_append,scalarForestValue_append,scalarForestValue]
        ring
      rw [he',abs_mul]
      have h := mul_le_mul (hv x) (hw x) (abs_nonneg _) (mul_nonneg (scalarTreeSlopeCap_nonneg β 17) (abs_nonneg _))
      convert h using 1
      simp only [K,←sq_abs x]; ring
  unfold scalarSelected
  rw [scalarSpineLift_plug β μ keep 0 S hS,
    show maskedScalarTree β μ (S.cut 0) keep (.fork t P) = compactTransition β μ (S.cut 0) t F by
      funext w
      change compactTransition β μ (S.cut 0) t (maskedScalarForest β μ (max (S.cut 0) t) keep P) w = _
      rw [max_eq_right ht]]
  have h := scalarSpineLift_abs_dom β hβ μ keep 0 S hS
    (measurable_compactTransition β hβ μ (S.cut 0) t hB)
    (compactTransition_bound β μ (S.cut 0) t hBb)
    (fun w => compactTransition_abs_dom_local β μ (S.cut 0) t hB hBb hD w) 0
  refine h.trans ?_
  rw [← compactTransition_semigroup β hβ μ 0 (S.cut 0) t (scalarSpineOrdered_le_cut 0 S hS) ht hB hBb,
    scalarTransition_root_expectation β hβ μ t hB hBb]
  have hMom := scalarField_secondMoment β hβ μ t
  simp_rw [← scalarField_eq_optimalStateReal β hβ μ t]
  exact ((integral_mono_of_nonneg (.of_forall fun _ => le_min (by norm_num) (by positivity))
    (hMom.1.const_mul (K^2)) (.of_forall fun ω => min_le_right 1 (K^2 * (scalarField β μ t ω)^2))).trans_eq
    (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left hMom.2 (sq_nonneg K)).trans_eq (by
      unfold scalarPrice K
      ring))

private theorem child_with_name {X : Type} (P : CompactForest X) (x : X) (hx : x ∈ forestLabels P) :
    ∃ (L : CompactForest X) (T : CompactTree X) (R : CompactForest X),
      P = L.append (.cons T R) ∧ x ∈ T.labels := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact (Multiset.notMem_zero _ hx).elim
  | cons T P _ ih =>
    rcases Multiset.mem_add.mp hx with h | h
    · exact ⟨.nil,T,P,rfl,h⟩
    · obtain ⟨L,V,R,he,hm⟩ := ih h
      exact ⟨.cons T L,V,R,congrArg (CompactForest.cons T) he,hm⟩

private theorem separated_append {X : Type} (L R : CompactForest X) (x y : X) :
    separatedAtFork x y (L.append R) ↔ separatedAtFork x y L ∧ separatedAtFork x y R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append,separatedAtFork]
  | cons T L _ ih => simp only [CompactForest.append,separatedAtFork,ih,and_assoc]

private theorem select_append {X : Type} (keep : X → Bool) (L R : CompactForest X) :
    selectForestMarks keep (L.append R) = (selectForestMarks keep L).append (selectForestMarks keep R) := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons T L _ ih => simp only [CompactForest.append,selectForestMarks,ih]

private theorem select_set_labels {X : Type} (A : Finset X) (L : Multiset X)
    (hn : L.Nodup) (hA : ∀ x ∈ A, x ∈ L) :
    L.filter (fun x => decide (x ∈ A) = true) = A.val := by
  apply (Multiset.Nodup.ext (hn.filter _) A.nodup).mpr
  intro x
  simp only [Multiset.mem_filter,decide_eq_true_eq,Finset.mem_val]
  exact ⟨And.right,fun hx => ⟨hA x hx,hx⟩⟩

private theorem one_selected_child {X : Type}
    (P L Z : CompactForest X) (C : CompactTree X) (he : P = L.append (.cons C Z))
    (hn : (forestLabels P).Nodup) (x y : X) (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P)
    (hs : separatedAtFork x y P) (B : Finset X) (hxB : x ∈ B) (hyB : y ∈ B)
    (hB : ∀ w ∈ B, w ∈ C.labels ∨ w = x ∨ w = y) :
    ∃ (L' : CompactForest X) (V : CompactTree X) (R' : CompactForest X),
      P = L'.append (.cons V R') ∧ ((V.labels.filter (fun z => decide (z ∈ B) = true)).card = 1) := by
  have hh : separatedAtFork x y L ∧ ¬(x ∈ C.labels ∧ y ∈ C.labels) ∧ separatedAtFork x y Z :=
    (separated_append L (.cons C Z) x y).mp (he ▸ hs)
  have hN := hn
  rw [he,Spine.append_labels,forestLabels,Multiset.nodup_add,Multiset.nodup_add] at hN
  have hLC : ∀ w ∈ forestLabels L, w ∉ C.labels := fun w hw hc =>
    Multiset.disjoint_left.mp hN.2.2 hw (Multiset.mem_add.mpr (.inl hc))
  have hZC : ∀ w ∈ forestLabels Z, w ∉ C.labels := fun w hw hc =>
    Multiset.disjoint_left.mp hN.2.1.2.2 hc hw
  obtain ⟨w,hw,hwB,hwC,hwxy⟩ :
      ∃ w, w ∈ forestLabels P ∧ w ∈ B ∧ w ∉ C.labels ∧ (w = x ∨ w = y) := by
    by_cases hxc : x ∈ C.labels
    · exact ⟨y,hy,hyB,fun hyc => hh.2.1 ⟨hxc,hyc⟩,.inr rfl⟩
    · exact ⟨x,hx,hxB,hxc,.inl rfl⟩
  have one (V : CompactTree X) (hwV : w ∈ V.labels) (hvN : V.labels.Nodup)
      (hno : ∀ z ∈ V.labels, z ∉ C.labels) (hSep : ¬(x ∈ V.labels ∧ y ∈ V.labels)) :
      (V.labels.filter (fun z => decide (z ∈ B) = true)).card = 1 := by
    have heq : V.labels.filter (fun z => decide (z ∈ B) = true) = {w} := by
      apply (Multiset.Nodup.ext (hvN.filter _) (by simp)).mpr
      intro z
      simp only [Multiset.mem_filter,decide_eq_true_eq,Multiset.mem_singleton]
      refine ⟨fun ⟨hz,hBz⟩ => ?_,fun e => ⟨e.symm ▸ hwV,e.symm ▸ hwB⟩⟩
      rcases (hB z hBz).resolve_left (hno z hz) with rfl | rfl
      · exact hwxy.elim Eq.symm (fun e => (hSep ⟨hz,e ▸ hwV⟩).elim)
      · exact hwxy.elim (fun e => (hSep ⟨e ▸ hwV,hz⟩).elim) Eq.symm
    rw [heq,Multiset.card_singleton]
  rw [he,Spine.append_labels,forestLabels,Multiset.mem_add,Multiset.mem_add] at hw
  rcases hw with hw | hw
  · obtain ⟨A,V,D,hL,hV⟩ := child_with_name L w hw
    have hL' := hN.1
    rw [hL,Spine.append_labels,forestLabels,Multiset.nodup_add,Multiset.nodup_add] at hL'
    have hSep : ¬(x ∈ V.labels ∧ y ∈ V.labels) := by
      have h := hh.1
      rw [hL,separated_append] at h
      exact h.2.1
    refine ⟨A,V,D.append (.cons C Z),?_,one V hV hL'.2.1.1
      (fun z hz => hLC z (by
        rw [hL,Spine.append_labels,forestLabels]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hz))))) hSep⟩
    rw [he,hL,CompactForest.append_assoc]
    rfl
  · obtain ⟨A,V,D,hZ,hV⟩ := child_with_name Z w (hw.resolve_left hwC)
    have hZ' := hN.2.1.2.1
    rw [hZ,Spine.append_labels,forestLabels,Multiset.nodup_add,Multiset.nodup_add] at hZ'
    have hSep : ¬(x ∈ V.labels ∧ y ∈ V.labels) := by
      have h := hh.2.2
      rw [hZ,separated_append] at h
      exact h.2.1
    refine ⟨L.append (.cons C A),V,D,?_,one V hV hZ'.2.1.1
      (fun z hz => hZC z (by
        rw [hZ,Spine.append_labels,forestLabels]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hz))))) hSep⟩
    rw [he,hZ,CompactForest.append_assoc]
    rfl

private theorem scalar_selected_fork_price {X : Type} (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (S : Spine X) (t : Level) (P L Z : CompactForest X) (C : CompactTree X) (he : P = L.append (.cons C Z))
    (hS : scalarSpineOrdered 0 S) (ht : S.cut 0 ≤ t) (hsize : P.size ≤ 17)
    (hn : (forestLabels P).Nodup)
    {x y : X} (hx : x ∈ forestLabels P) (hy : y ∈ forestLabels P) (hs : separatedAtFork x y P)
    (B : Finset X) (hxB : x ∈ B) (hyB : y ∈ B) (hE : Even B.card)
    (hB : ∀ w ∈ B, w ∈ C.labels ∨ w = x ∨ w = y) :
    |scalarSelected β μ (fun w => decide (w ∈ B)) (S.plug (.fork t P))| ≤ scalarPrice β * (t : ℝ) := by
  let keep (w : X) := decide (w ∈ B)
  obtain ⟨L',V,R',he',hV⟩ := one_selected_child P L Z C he hn x y hx hy hs B hxB hyB hB
  have hE' : Even (forestLabels (selectForestMarks keep P)).card := by
    rw [selectForestMarks_labels,select_set_labels B _ hn]
    · exact hE
    · intro w hw
      rcases hB w hw with h | rfl | rfl
      · rw [he,Spine.append_labels,forestLabels]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl h)))
      · exact hx
      · exact hy
  have hV' : Odd (selectTreeMarks keep V).labels.card := by
    rw [selectTreeMarks_labels,hV]
    exact ⟨0,rfl⟩
  have he'' : selectForestMarks keep P =
      (selectForestMarks keep L').append (.cons (selectTreeMarks keep V) (selectForestMarks keep R')) := by
    rw [he',select_append,selectForestMarks]
  exact odd_forest_price β hβ μ S t P keep hS ht hsize _ _ _ he'' hE' hV'

private theorem cumulant_bound_from_mark {X : Type} {β : ℝ} {μ : Paper.ParisiMeasure}
    {T : CompactTree X} (A B C : X → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : |scalarSelected β μ B T| ≤ ε)
    (hAB : |scalarSelected β μ (fun z => A z || B z) T| ≤ ε)
    (hBC : |scalarSelected β μ (fun z => B z || C z) T| ≤ ε)
    (hABC : |scalarSelected β μ (fun z => (A z || B z) || C z) T| ≤ ε) :
    |scalarThreeConnected β μ A B C T| ≤ 6 * ε := by
  have h₁ := scalarSelected_bound β μ A T
  have h₂ := scalarSelected_bound β μ C T
  have h₃ := scalarSelected_bound β μ (fun z => A z || C z) T
  have h₄ := mul_le_mul h₁ hBC (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have h₅ := mul_le_mul hB h₃ (abs_nonneg _) hε
  have h₆ := mul_le_mul hAB h₂ (abs_nonneg _) hε
  have h₇ := mul_le_mul (mul_le_mul h₁ hB (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)) h₂
    (abs_nonneg _) (mul_nonneg (by norm_num) hε)
  have hLast : |2*(scalarSelected β μ A T*scalarSelected β μ B T*scalarSelected β μ C T)| ≤ 2*ε := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs,one_mul,mul_one] using h₇)
      (by norm_num)
  unfold scalarThreeConnected
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add hABC ?_)) ?_)) ?_)) hLast).trans_eq (by ring))
  · simpa only [abs_mul,Real.norm_eq_abs,one_mul] using h₄
  · simpa only [abs_mul,Real.norm_eq_abs,mul_one] using h₅
  · simpa only [abs_mul,Real.norm_eq_abs,mul_one] using h₆

private theorem base_size (m : Mix) : m.frame.tree.size ≤ 9 := by
  rw [← CompactTree.retimeClocks_size (zeroStart m),show m.frame.tree.retimeClocks (zeroStart m) = m.frame.treeAt 0 from rfl,
    frame_history,comb_size]
  cases h : m.aug <;> simp [history]

private theorem slot_count (m : Mix) : m.frame.slots.length = 4 := by
  simpa only [List.length_map,List.length_append,marks,List.length_cons,List.length_nil] using
    congrArg List.length m.frame.fresh

private theorem panel_size (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels) : R.tree.size ≤ 17 := by
  have h := (route_size hR).1
  rw [slot_count m] at h
  have := base_size m
  omega

private theorem panel_factor (D : Trial) (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    (σ : Times) (hA : R.allowed σ) :
    |R.factor (.ofFree D.s (freeMeasure D)) σ| ≤ 19^4 := by
  let _ := freeMeasure_finite_reserve D
  have hs : ‖D.s‖+ (freeMeasure D).real univ = 1 := by
    rw [Real.norm_of_nonneg D.floorRange.1.le,measureReal_def,
      show freeMeasure D univ = ENNReal.ofReal (1-D.s) from parisiFreeMeasure_univ _ _,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (D.floorRange.2.trans (by norm_num)))]
    ring
  have h := route_coeff_bound (CompactWeights.ofFree_bounded D.s (freeMeasure D)) hR σ
  rw [R.factor_eq,ite_eq_left hA,← Real.norm_eq_abs]
  rw [hs,slot_count m] at h
  refine h.trans ?_
  have hsz : m.frame.tree.size ≤ 9 := base_size m
  have hs' : ((m.frame.tree.size + 2*4 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast (show m.frame.tree.size+2*4 ≤ 17 by omega)
  gcongr
  linarith

private def scalarNames (m : Mix) (left right : Bool) : List (Name Label) :=
  (if left then [.inl a,.inl b] else []) ++ marks m.i ++ (if right then marks m.j else [])

private def keepSet {X : Type} (B : Finset X) (w : X) : Bool := decide (w ∈ B)

private theorem scalar_ordered {X : Type} (S : Spine X) (a : Level) (h : S.ordered a) :
    scalarSpineOrdered a S := by
  induction S generalizing a with
  | hole => trivial
  | fork q L S R ih => exact ⟨h.1,ih q h.2⟩

private theorem mixed_scalar_bound (D : Trial) (clock : WeakClock D) (m : Mix)
    (U : CompactTree (Name Label)) (hU : U.forward 0) (hn : U.labels.Nodup) (hsz : U.size ≤ 17)
    (t : Level) (I : ForkView U t (.inl a) (mark m.i false) (mark m.i true))
    (L : CompactForest (Name Label)) (C : CompactTree (Name Label)) (Z : CompactForest (Name Label))
    (he : I.children = L.append (.cons C Z))
    (ha : Sum.inl a ∈ C.labels) (hb : Sum.inl b ∈ C.labels)
    (hj₀ : mark m.j false ∈ C.labels) (hj₁ : mark m.j true ∈ C.labels) :
    |projectedScalarFactor D a b m.i m.j U| ≤ 6 * scalarPrice (siteScalarBeta D) * (varianceMap D t : ℝ) := by
  let β := siteScalarBeta D
  let μ := imageProfile D
  let φ := varianceMap D
  let S := I.spine.retimeClocks φ
  let P := I.children.retimeClocks φ
  let A := keepPair (.inl a : Name Label) (.inl b)
  let B := keepPair (mark (O := Label) m.i false) (mark m.i true)
  let K := keepPair (mark (O := Label) m.j false) (mark m.j true)
  have hβ : β ≠ 0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hc := trialVarianceClock_properties D clock
  have hTree : U.retimeClocks φ = S.plug (.fork (φ t) P) := by
    rw [I.tree_eq,Spine.retime_plug,CompactTree.retimeClocks]
  have hFor := U.forward_retime φ hc.2.1.monotone 0 hU
  rw [show φ 0 = 0 from hc.2.2.1,hTree] at hFor
  have hOrd := (S.clockOrdered_plug 0 (.fork (φ t) P)).mp hFor
  have hND : (forestLabels P).Nodup := by
    have hN : (U.retimeClocks φ).labels.Nodup := by simpa only [CompactTree.retime_labels] using hn
    rw [hTree,Spine.plug_labels,CompactTree.labels,Multiset.nodup_add] at hN
    exact hN.2.1
  have hSize : P.size ≤ 17 := by
    have h := S.size_le_plug (.fork (φ t) P)
    rw [← hTree,CompactTree.retimeClocks_size,CompactTree.size] at h
    omega
  let C' := C.retimeClocks φ
  have hP : P = (L.retimeClocks φ).append (.cons C' (Z.retimeClocks φ)) := by
    change I.children.retimeClocks φ = _
    rw [he,CompactForest.retime_append,CompactForest.retimeClocks]
  have hMask (u v : Bool) : |scalarSelected β μ
      (keepSet (scalarNames m u v).toFinset) (S.plug (.fork (φ t) P))| ≤
        scalarPrice β * (φ t : ℝ) := by
    have hN : (scalarNames m u v).Nodup := by
      cases u <;> cases v <;>
        simp [scalarNames,marks,mark,a,b,e,jointInclusion,m.neq]
    apply scalar_selected_fork_price β hβ μ S (φ t) P _ _ C' hP (scalar_ordered S 0 hOrd.1) hOrd.2.2.1 hSize hND
      (by rw [CompactForest.retime_labels]; exact I.left_mem)
      (by rw [CompactForest.retime_labels]; exact I.right_mem)
      ((separated_retime φ I.children _ _).mpr I.separate) (scalarNames m u v).toFinset
    · cases u <;> cases v <;> simp [scalarNames,marks]
    · cases u <;> cases v <;> simp [scalarNames,marks]
    · rw [List.toFinset_card_of_nodup hN]
      cases u <;> cases v <;> norm_num [scalarNames,marks]
    · intro z hz
      rw [CompactTree.retime_labels]
      cases u <;> cases v <;>
        simp only [scalarNames,marks,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.cons_append,
          List.append_nil,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz
      all_goals rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  have hbOnly : keepSet (scalarNames m false false).toFinset = B := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [keepSet,B,keepPair_iff,scalarNames,marks]
  have hab : keepSet (scalarNames m true false).toFinset = (fun z => A z || B z) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [keepSet,A,B,keepPair_iff,scalarNames,marks,or_assoc]
  have hbc : keepSet (scalarNames m false true).toFinset = (fun z => B z || K z) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [keepSet,B,K,keepPair_iff,scalarNames,marks,or_assoc]
  have habc : keepSet (scalarNames m true true).toFinset = (fun z => (A z || B z) || K z) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [keepSet,A,B,K,keepPair_iff,scalarNames,marks,or_assoc]
  unfold projectedScalarFactor
  rw [Rearranged.restore_ordered _ _ U hU,hTree]
  rw [mul_assoc]
  exact cumulant_bound_from_mark A B K (mul_nonneg (scalar_price_nonneg β) (φ t).property.1)
    (hbOnly ▸ hMask false false) (hab ▸ hMask true false) (hbc ▸ hMask false true) (habc ▸ hMask true true)

private def clipNames : Finset Label := {prior false,prior true}

private theorem chosen_two : chosen = {(some 0,false),(some 0,true)} := by
  ext z
  rcases z with ⟨x,f⟩
  cases x with
  | none => simp [chosen]
  | some i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    cases f <;> simp [chosen]

private theorem projected_four (i : ℕ) :
    projectedNames e chosen i = {.inl (prior false),.inl (prior true),mark i false,mark i true} := by
  rw [chosen_two]
  ext z
  simp [projectedNames,prior,or_comm,or_left_comm,or_assoc]

private theorem clip_dep {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (f g : Label → Configuration d.D.N) (h : ∀ z ∈ clipNames, f z = g z) :
    d.Mtest m f = d.Mtest m g := by
  change centeredPairClipAt d.D d.H m.q (f (prior false)) (f (prior true)) =
    centeredPairClipAt d.D d.H m.q (g (prior false)) (g (prior true))
  rw [h _ (by simp [clipNames]),h _ (by simp [clipNames])]

private theorem width_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) : 0 ≤ d.H :=
  mul_nonneg (radius_pos d.D.positiveSize).le (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)

private theorem row_thermal_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (U : CompactTree (Name Label)) (ho : U.forward 0) (hn : U.labels.Nodup)
    (hA : Sum.inl a ∈ U.labels)
    (hM : ∀ f, Sum.inl (prior f) ∈ U.labels ∧ mark m.i f ∈ U.labels)
    (t : Level) (htp : t ≤ m.p) (hlev : U.sharedLevel (mark m.i false) (mark m.i true) = t)
    (hL : ¬ U.shareLeaf (mark m.i false) (mark m.i true))
    (hJ : ¬ U.shareLeaf (mark m.j false) (mark m.j true))
    (hlevJ : U.sharedLevel (mark m.j false) (mark m.j true) = m.p)
    (I : ForkView U t (.inl a) (mark m.i false) (mark m.i true))
    (J : ForkView U m.p (.inl a)
      (if m.aug then .inl (added false) else mark m.j false)
      (if m.aug then .inl (added true) else mark m.j true))
    (hExt : ∀ f, Sum.inl (prior f) ∈ J.spine.labels) :
    |d.Mrow m U| ≤ |projectedScalarFactor d.D a b m.i m.j U| * (d.H * (d.T t + d.T m.p)) := by
  let G := d.Mtest m
  let D := d.D
  let ht := d.f.ht.1
  let M := projectedNames e chosen m.i
  have hGM : ∀ z ∈ clipNames, Sum.inl z ∈ M := by
    intro z hz
    dsimp only [M]
    rw [projected_four]
    simp only [clipNames,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  have hMM : ∀ z ∈ M, z ∈ U.labels := by
    intro z hz
    dsimp only [M] at hz
    rw [projected_four] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hM false).1
    · exact (hM true).1
    · exact (hM false).2
    · exact (hM true).2
  have hi (f : Bool) : mark m.i f ∈ M := by
    dsimp only [M]
    rw [projected_four]
    cases f <;> simp
  obtain ⟨F,_,hF,hFa,_⟩ := U.focus_of_nodup (.inl a) hn hA
  have hb : ∀ w, ‖G w‖ ≤ 2*d.H := fun w =>
    centeredPairClipAt_bound D (width_nonneg d) m.q (w (prior false)) (w (prior true))
  have hO := (F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp (hF ▸ ho)
  have hex : ∀ z ∈ clipNames, Sum.inl z ∈ J.spine.labels := by
    intro z hz
    simp only [clipNames,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hExt false
    · exact hExt true
  have hx := anchored_cross_bound D ht ho hn a F.stem F.terminal hFa hF htp _ _ _ _
    I J clipNames G (by positivity [width_nonneg d]) hb (clip_dep d m) hex
  have hI (z) : markedFluctuation D m.i U (anchoredSpins D F.stem F.terminal z) =
      centeredDrawOverlap D t (anchoredSpins D F.stem F.terminal z (mark m.i false),
        anchoredSpins D F.stem F.terminal z (mark m.i true)) := by
    simp only [markedFluctuation,hL,ite_false,hlev,centeredDrawOverlap,atPair]
  have hP : (2*d.H)/2 = d.H := by ring
  rw [hP] at hx
  have hphys : |clippedProductMoment D ht D.profile.val
      (if m.aug then augmentedMixedTest D G m.p (added false) (added true) else G)
      (if m.aug then {m.i} else {m.i,m.j}) U - mixedProjectedMoment D ht G m.p a m.i M U| ≤
      d.H * (d.T t + d.T m.p) := by
    rw [clippedProductMoment_eq _ _ _ _ _ ho]
    cases hm : m.aug
    · simp only [hm,Bool.false_eq_true,ite_false] at hx
      simp only [Bool.false_eq_true,ite_false]
      have h := anchored_original_projection_error D ht G m.p a m.i m.j m.neq M F.stem F.terminal
        hFa hO.1 (hF ▸ ho) (hF ▸ hn) clipNames (clip_dep d m) hGM (hF ▸ hMM) hi
      rw [← hF] at h
      rw [h]
      simpa only [markedFluctuation,hL,hJ,ite_false,hlev,hlevJ,centeredDrawOverlap,atPair] using hx
    · simp only [hm,ite_true] at hx
      simp only [ite_true]
      rw [productMoment_one_eq_observedCharge]
      have h := anchored_augmented_projection_error D ht G m.p a (added false) (added true) m.i M
        F.stem F.terminal hFa hO.1 (hF ▸ ho) (hF ▸ hn) clipNames (clip_dep d m) hGM (hF ▸ hMM) hi
      rw [← hF] at h
      rw [h]
      simpa only [hI,old] using hx
  unfold Mrow mixedRowCharge mixedProjectedCharge
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hphys (abs_nonneg _)

private theorem row_collision {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (m : Mix)
    (U : CompactTree (Name Label)) (hU : U.forward 0)
    (h : U.shareLeaf (mark m.i false) (mark m.i true)) : d.Mrow m U = 0 := by
  unfold Mrow mixedRowCharge mixedProjectedCharge
  dsimp only
  rw [clippedProductMoment_eq _ _ _ _ _ hU]
  have hP : mixedProjectedMoment d.D d.f.ht.1 (d.Mtest m) m.p a m.i (projectedNames e chosen m.i) U = 0 := by
    simp [mixedProjectedMoment,clippedAnchorNamed,mixedProjectedTest,markedFluctuation,h]
  rw [hP]
  cases hm : m.aug <;>
    simp [productMoment,CompactTree.namedEval,markedFluctuation,h,Finset.prod_insert,
      show m.i ∉ ({m.j} : Labels) from by simpa using m.neq]

private theorem assigned_old (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) {u : Level} (hu : u ∈ m.frame.tree.forkNodes)
    (hv : u ≠ m.frame.vertex) : σ u = zeroStart m u := by
  rw [frame_fixed_clock m hR hσ hu,Mix.start,zeroStart,Function.update_of_ne hv,Function.update_of_ne hv]

private theorem stamp_lt_top (m : Mix) (hq : 0 < m.q) (hqp : m.q < m.p) (hp : m.p < 1)
    {u : Level} (hu : u ∈ m.frame.tree.forkNodes) : u < 1 := by
  refine lt_of_le_of_ne u.property.2 (fun he => ?_)
  subst u
  have h := old_value m hq hqp hu m.frame.top_ne
  rw [m.frame.atTop] at h
  rcases h with h | ⟨_,h⟩
  · exact (hqp.trans hp).ne h.symm
  · exact hp.ne h.symm

private theorem aug_view (m : Mix) {R : Route (Name Label)} (hR : R ∈ m.panels)
    {σ : Times} (hσ : m.fixed R σ) {r : Level}
    (ho : (R.tree.retimeClocks (Function.update σ m.frame.vertex r)).orderedForks)
    (hqp : m.q < m.p) (hq : 0 < m.q) (hp : m.p < 1) (hm : m.aug = true)
    (hnd : (R.tree.windowForks univ).Nodup) :
    ∃ J : ForkView (R.tree.retimeClocks σ) m.p (.inl a) (.inl (added false)) (.inl (added true)),
      ∀ f, Sum.inl (prior f) ∈ J.spine.labels := by
  obtain ⟨u,hu,he⟩ := augmented_clock m hm
  have hPos := hq.trans hqp
  have huv : u ≠ m.frame.vertex := fun eq => by
    subst u
    exact hPos.ne ((Function.update_self _ _ _ : zeroStart m m.frame.vertex = 0).symm.trans he)
  have hPhys : σ u = m.p := (assigned_old m hR hσ hu huv).trans he
  obtain ⟨S,P,hT,_,_⟩ := R.tree.windowFork_unique_spine {u} u
    (unique_slot hnd ((route_has_slot hR _).mpr (.inr hu)))
  have hBelow := anchor_below m hR hu
  have ha : Sum.inl a ∈ forestLabels P := (Below.in_fork S (hT ▸ hBelow)).mpr trivial
  have hInside (f : Bool) : Sum.inl (added f) ∈ forestLabels P :=
    (Below.in_fork S (hT ▸ added_below m hR hm hu he hqp hPos f)).mpr trivial
  let τ := Function.update σ m.frame.vertex r
  have hτ : τ u = m.p := (Function.update_of_ne huv _ _).trans hPhys
  let S' := S.retimeClocks τ
  let P' := P.retimeClocks τ
  have hEq : R.tree.retimeClocks τ = S'.plug (.fork m.p P') := by
    rw [hT,Spine.retime_plug,CompactTree.retimeClocks,hτ]
  have hN : (S'.plug (.fork m.p P')).labels.Nodup := by
    rw [← hEq,CompactTree.retime_labels]
    exact (panel_names m hR).1
  have hM (f : Bool) : Sum.inl (added f) ∈ (.fork m.p P' : CompactTree (Name Label)).labels := by
    change Sum.inl (added f) ∈ forestLabels (P.retimeClocks τ)
    rw [CompactForest.retime_labels]
    exact hInside f
  have hOld (f : Bool) : Sum.inl (added f) ∈ oldNames m.aug := by cases f <;> simp [oldNames,hm]
  have hh := (old_pair_shared m hR hσ ho (hOld false) (hOld true)).trans (base_added_split m r hm)
  change (R.tree.retimeClocks τ).sharedLevel _ _ = m.p at hh
  rw [hEq,S'.sharedLevel_plug (.fork m.p P') _ _ (hM false) (hM true)
    (S'.omitsOutside_of_plug_nodup _ hN (hM true))] at hh
  have ho' : (S'.plug (.fork m.p P')).orderedForks := hEq ▸ ho
  have hAfter := P'.forestAfter_of_orderedForest m.p m.p le_rfl
    (S'.strict_plug_split (.fork m.p P') ho')
  have hSep := (separated_retime τ P _ _).mp
    (P'.separated_of_after_shared m.p hp (.inl (added false)) (.inl (added true)) hAfter hh)
  exact ⟨retimed_view σ S P u m.p hPhys hT ha (hInside false) (hInside true) hSep,
    prior_spine hR hu (he.trans_ne hqp.ne.symm) hT σ⟩

private theorem gate_places (m : Mix) (U : CompactTree (Name Label))
    (h : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) U ≠ 0) :
    ¬U.shareLeaf (mark m.j false) (mark m.j true) ∧
      U.sharedLevel (mark m.j false) (mark m.j true) = m.frame.vertex ∧
      (¬U.shareLeaf (mark m.i false) (mark m.i true) →
        U.sharedLevel (mark m.i false) (mark m.i true) ≠ m.frame.vertex) := by
  by_cases hj : U.shareLeaf (mark m.j false) (mark m.j true)
  · simp [clockGateProduct,clockGateFactor,mixedSplitGates,hj] at h
  by_cases he : U.sharedLevel (mark m.j false) (mark m.j true) = m.frame.vertex
  · refine ⟨hj,he,fun hi hi' => ?_⟩
    simp [clockGateProduct,clockGateFactor,mixedSplitGates,hardClockGate,hj,he,hi,hi'] at h
  · simp [clockGateProduct,clockGateFactor,mixedSplitGates,hardClockGate,hj,he] at h

private theorem site_beta_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    0 ≤ siteScalarBeta d.D ∧ siteScalarBeta d.D ≤ s.β := by
  have hN : 2 ≤ d.D.N := by rw [d.f.size]; have := d.f.hm; omega
  have hβ : d.D.β = s.β := d.x.time.2.1
  have hρ : d.D.ρ ≤ 1/2 := d.x.time.2.2.1.trans_le d.x.ht
  have hh := (Energy.thermalSpeed_bounds d.D hβ hN hρ).2.1.2
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (zero_le_one.trans s.beta.le))⟩

private def scopeConstant (s : ShortScope) : ℝ := 24 * 19^4 * scalarPrice s.β

private theorem fixed_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hk : scopeConstant s ≤ (k : ℝ)) : d.FixedMix k := by
  intro m hLocal R hR hFree σ hσ
  let U := R.tree.retimeClocks σ
  let B := (k : ℝ)^2*d.H*d.x.v*(d.T m.q + d.T m.p)
  have hH := width_nonneg d
  have hv₀ := (Geometry.bandValue_pos d.D d.x.i).le
  have hTherm (p : Level) : 0 ≤ d.T p := (Energy.physicalThermalSquare_mem d.D p).1
  have hB : 0 ≤ B := by dsimp only [B]; positivity [hTherm m.q,hTherm m.p]
  by_cases hG : clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree = 0
  · simpa only [ShortOrderedData.charge,hG,zero_mul,abs_zero] using hB
  by_cases hA : R.allowed σ
  swap
  · simpa only [ShortOrderedData.charge,Route.panel,Route.factor_eq,ite_eq_right hA,zero_mul,mul_zero,abs_zero] using hB
  obtain ⟨hq,hqp,hp⟩ := local_levels d hLocal
  have ho : U.forward 0 := panel_forward m hR hσ hA hq hqp hp
  by_cases hI : R.tree.shareLeaf (mark m.i false) (mark m.i true)
  · have he := row_collision d m U ho ((CompactTree.retime_shareLeaf σ _ _ _).mpr hI)
    simpa only [ShortOrderedData.charge,Route.panel,show R.tree.retimeClocks σ = U from rfl,he,mul_zero,abs_zero] using hB
  obtain ⟨hJ,hJV,hIV⟩ := gate_places m R.tree hG
  have hNames := panel_names m hR
  let u := m.slot R
  have huR : u ∈ R.tree.forkNodes := pair_stamp_mem R.tree _ _ (hNames.2.1 false).1 (hNames.2.1 true).1 hI
  have hu : u ∈ m.frame.tree.forkNodes := ((route_has_slot hR u).mp huR).resolve_left hFree
  have huv : u ≠ m.frame.vertex := hIV hI
  have hu1 := stamp_lt_top m hq hqp hp hu
  have hv1 := stamp_lt_top m hq hqp hp m.frame.point
  let t := σ u
  have hOld := old_value m hq hqp hu huv
  have ht : t = m.q ∨ t = m.p := by
    change σ u = _ ∨ σ u = _
    rw [frame_fixed_clock m hR hσ hu,Mix.start,Function.update_of_ne huv]
    exact hOld.imp id And.right
  have htp : t ≤ m.p := ht.elim (fun h => h ▸ hqp.le) (fun h => h ▸ le_rfl)
  have hnd := route_unique_clocks m.frame.unused hR ((base_stamps_unique m hq hqp).of_map (zeroStart m))
  obtain ⟨S,P,hT,hS,hP⟩ := R.tree.windowFork_unique_spine {u} u (unique_slot hnd huR)
  obtain ⟨hx,hy,hs⟩ := stamp_pair R.tree hNames.1 S P u hu1 hT hS hP
    (hNames.2.1 false).1 (hNames.2.1 true).1 rfl
  have ha : Sum.inl a ∈ forestLabels P :=
    (Below.in_fork S (hT ▸ anchor_below m hR hu)).mpr trivial
  let I := retimed_view σ S P u t rfl hT ha hx hy hs
  obtain ⟨r,hpr,hrOrd,hrNe⟩ := allowed_strict_witness m hR hσ hA hq hqp hp
  let τ := Function.update σ m.frame.vertex r
  have hτTop : τ 1 = 1 := (Function.update_of_ne m.frame.top_ne _ _).trans (route_top m hR hσ)
  have hab := (old_pair_shared m hR hσ hrOrd.2 (base_original_mem m).1 (base_original_mem m).2.1).trans
    (base_anchor_split m r)
  rw [CompactTree.retime_sharedLevel _ hτTop] at hab
  have hAB : R.tree.sharedLevel (.inl a) (.inl b) = m.frame.vertex := by
    by_contra hn
    exact hrNe _ (sharedLevel_in_slots _ _ _) hn ((Function.update_of_ne hn _ _).symm.trans hab)
  have hτ : τ u < τ m.frame.vertex := by
    change Function.update σ m.frame.vertex r u < Function.update σ m.frame.vertex r m.frame.vertex
    rw [Function.update_of_ne huv,Function.update_self]
    exact htp.trans_lt hpr
  obtain ⟨L,C,Z,hC,haC,hbC,hjC₀,hjC₁⟩ := one_current_child m hR hu huv S P hT hnd τ
    (forward 0 _ (Deletion.from_strict hrOrd.2)) hτ hv1 hAB hJV
  have hCN : I.children = (L.retimeClocks σ).append (.cons (C.retimeClocks σ) (Z.retimeClocks σ)) := by
    change P.retimeClocks σ = _
    rw [hC,CompactForest.retime_append,CompactForest.retimeClocks]
  have hnU : U.labels.Nodup := by
    change (R.tree.retimeClocks σ).labels.Nodup
    simpa only [CompactTree.retime_labels] using hNames.1
  have hsz : U.size ≤ 17 := by change (R.tree.retimeClocks σ).size ≤ 17; rw [CompactTree.retimeClocks_size]; exact panel_size m hR
  have hScalar := mixed_scalar_bound d.D d.f.hc m U ho hnU hsz t I _ _ _ hCN
    (by rwa [CompactTree.retime_labels]) (by rwa [CompactTree.retime_labels])
    (by rwa [CompactTree.retime_labels]) (by rwa [CompactTree.retime_labels])
  have hvp : σ m.frame.vertex = m.p :=
    (frame_fixed_clock m hR hσ m.frame.point).trans (Function.update_self _ _ _)
  obtain ⟨J,hJExt⟩ :
      ∃ J : ForkView U m.p (.inl a)
        (if m.aug then .inl (added false) else mark m.j false)
        (if m.aug then .inl (added true) else mark m.j true),
        ∀ f, Sum.inl (prior f) ∈ J.spine.labels := by
    cases hm : m.aug
    · obtain ⟨Q,W,hW,hQ,hWW⟩ := R.tree.windowFork_unique_spine {m.frame.vertex} _
        (unique_slot hnd ((route_has_slot hR _).mpr (.inr m.frame.point)))
      obtain ⟨h₁,h₂,h₃⟩ := stamp_pair R.tree hNames.1 Q W _ hv1 hW hQ hWW
        (hNames.2.1 false).2 (hNames.2.1 true).2 hJV
      have h₄ : Sum.inl a ∈ forestLabels W := (Below.in_fork Q
        (hW ▸ anchor_below m hR m.frame.point)).mpr trivial
      exact ⟨retimed_view σ Q W _ m.p hvp hW h₄ h₁ h₂ h₃,prior_spine hR m.frame.point
        ((Function.update_self _ _ _ : zeroStart m m.frame.vertex = 0).trans_ne hq.ne) hW σ⟩
    · exact aug_view m hR hσ hrOrd.2 hqp hq hp hm hnd
  have htU : U.sharedLevel (mark m.i false) (mark m.i true) = t := CompactTree.retime_sharedLevel σ
    (route_top m hR hσ) _ _ _
  have hpU : U.sharedLevel (mark m.j false) (mark m.j true) = m.p := by
    change (R.tree.retimeClocks σ).sharedLevel _ _ = _
    rw [CompactTree.retime_sharedLevel _ (route_top m hR hσ),hJV,hvp]
  have hUL : U.labels = R.tree.labels := CompactTree.retime_labels _ _
  have hThermal := row_thermal_bound d m U ho hnU
    (hUL.symm ▸ hNames.2.2 _ (base_original_mem m).1)
    (fun f => hUL.symm ▸ show _ ∈ R.tree.labels ∧ _ ∈ R.tree.labels from
      ⟨hNames.2.2 _ ((base_original_mem m).2.2 f),(hNames.2.1 f).1⟩)
    t htp htU (fun h => hI ((CompactTree.retime_shareLeaf σ _ _ _).mp h))
    (fun h => hJ ((CompactTree.retime_shareLeaf σ _ _ _).mp h)) hpU I J hJExt
  have hsmall := (trialVarianceClock_properties d.D d.f.hc).2.1.monotone htp
  have hCap : (varianceMap d.D t : ℝ) ≤ 2*k*d.x.v :=
    (show (varianceMap d.D t : ℝ) ≤ (varianceMap d.D m.p : ℝ) from hsmall).trans
      ((le_add_of_nonneg_left (parisiCDF_nonneg d.D.profile.val m.p)).trans hLocal.cap)
  have hSum : d.T t + d.T m.p ≤ 2 * (d.T m.q + d.T m.p) := by
    rcases ht with he | he
    · rw [he]
      linarith only [hTherm m.q,hTherm m.p]
    · rw [he]
      linarith only [hTherm m.q]
  have hβ := site_beta_bound d
  have hK := scalar_price_mono hβ.1 hβ.2
  have hScalar' : |projectedScalarFactor d.D a b m.i m.j U| ≤
      6 * scalarPrice s.β * (2*k*d.x.v) := hScalar.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) hCap
      (varianceMap d.D t).property.1 (by positivity [scalar_price_nonneg s.β]))
  have hgate : |clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree| ≤ 1 :=
    norm_clockGateProduct_le_one (hardClockGate_range _) _ _
  have hfac := panel_factor d.D m hR σ hA
  rw [ShortOrderedData.charge,Route.panel,abs_mul,abs_mul]
  calc
    _ ≤ 1 * (19^4 * (6 * scalarPrice s.β * (2*k*d.x.v) * (d.H * (d.T t + d.T m.p)))) := by
      exact mul_le_mul hgate
        (mul_le_mul hfac (hThermal.trans (mul_le_mul_of_nonneg_right hScalar'
          (by positivity [hTherm t,hTherm m.p]))) (abs_nonneg _) (by norm_num))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ ≤ scopeConstant s * ((k : ℝ)*d.H*d.x.v*(d.T m.q + d.T m.p)) := by
      have hC₀ : 0 ≤ 19^4 * (6 * scalarPrice s.β * (2*k*d.x.v)) * d.H := by
        positivity [scalar_price_nonneg s.β]
      calc
        _ = (19^4 * (6 * scalarPrice s.β * (2*k*d.x.v)) * d.H) * (d.T t + d.T m.p) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hSum hC₀).trans_eq (by unfold scopeConstant; ring)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hk (by positivity [hTherm m.q,hTherm m.p])).trans_eq (by ring)

public theorem ShortOrderedFixedMix : SKSharp.ShortOrderedFixedMixStatement := by
  intro s
  obtain ⟨K,hK⟩ := exists_nat_ge (scopeConstant s)
  filter_upwards [eventually_ge_atTop K] with k hk
  exact .of_forall fun _ d _ _ => fixed_bound d k (hK.trans (Nat.cast_le.mpr hk))

end
end SKSharp.Short.Proofs
