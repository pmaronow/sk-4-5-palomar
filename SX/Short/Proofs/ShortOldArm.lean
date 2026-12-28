module
public import SX.Short.Statements.Mixed
import ShortMixedResidualPayoff
import ShortMixedAnchorForkRead
import ShortMixedJointFork
import ShortMixedPrefixTrim
import ShortMixedRetainedSupport
import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter Multiset QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.CompactTree Heat.Placement Heat.MarkedNames Heat.Sites
open Cavity Thermal Scalar
open scoped Classical Topology ENNReal

noncomputable section

set_option maxHeartbeats 850000

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

private abbrev NativePath (D : Trial) := AnisotropicDisorderBrownianSample D.N

private structure Anchor {O : Type} (a : O) (T : CompactTree (Name O)) where
  stem : Spine (Name O)
  terminal : Multiset (Name O)
  tree_eq : T = stem.plug (.leaf terminal)
  mem : Sum.inl a ∈ terminal
  forward : T.forward 0
  nodup : T.labels.Nodup

private theorem Anchor.exists_of_mem {O : Type} {a : O} {T : CompactTree (Name O)}
    (hT : T.forward 0) (hn : T.labels.Nodup) (ha : Sum.inl a ∈ T.labels) :
    Nonempty (Anchor a T) := by
  obtain ⟨A, _, he, hm, _⟩ := T.focus_of_nodup (.inl a) hn ha
  exact ⟨⟨A.stem, A.terminal, he, hm, hT, hn⟩⟩

private structure Fork {X : Type} (T : CompactTree X) (p : Level) where
  stem : Spine X
  children : CompactForest X
  tree_eq : T = stem.plug (.fork p children)

private abbrev Anchor.read {O : Type} {a : O} {T : CompactTree (Name O)}
    (A : Anchor a T) (D : Trial) := anchoredSpins D A.stem A.terminal

private abbrev Fork.read {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p) (D : Trial)
    (v : Spine.ForkSample D.N F.stem F.children) :=
  readName (F.stem.continuationShape (.fork p F.children)) (F.stem.readFork p F.children v)

private theorem Fork.read_side {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p)
    (D : Trial) (hn : T.labels.Nodup) {x : X} (hx : x ∈ F.stem.labels)
    (v : Spine.ForkSample D.N F.stem F.children) :
    F.read D v x = F.stem.readSide v.2.1 x := by
  have hc : (F.stem.plug (.fork p F.children)).labels.count x = 1 := by
    rw [← F.tree_eq]
    apply Multiset.count_eq_one_of_mem hn
    rw [F.tree_eq, Spine.plug_labels]
    exact Multiset.mem_add.mpr (.inl hx)
  let M : Finset X := {x}
  exact (read_mem (readNames M _ (F.stem.readFork p F.children v))
    (Finset.mem_singleton_self x)).symm.trans
    (F.stem.readFork_side p F.children M x (Finset.mem_singleton_self x) hx hc v)

private theorem Fork.read_active {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p)
    (D : Trial) (hn : T.labels.Nodup) {x : X} (hx : x ∈ forestLabels F.children)
    (v : Spine.ForkSample D.N F.stem F.children) :
    F.read D v x = Spine.readForkChild F.children v.2.2 x := by
  have hc : (F.stem.plug (.fork p F.children)).labels.count x = 1 := by
    rw [← F.tree_eq]
    exact Multiset.count_eq_one_of_mem hn (F.tree_eq.symm ▸ F.stem.mem_plug (.fork p F.children) hx)
  let M : Finset X := {x}
  exact (read_mem (readNames M _ (F.stem.readFork p F.children v))
    (Finset.mem_singleton_self x)).symm.trans
    (F.stem.readFork_active p F.children M x (Finset.mem_singleton_self x) hx hc v)

private theorem Fork.order {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p)
    (hT : T.forward 0) : F.stem.sideOrdered ∧ F.children.forward p := by
  have h := (F.stem.clockOrdered_plug 0 (.fork p F.children)).mp (F.tree_eq ▸ hT)
  exact ⟨h.2.1, h.2.2.2⟩

private theorem Fork.count {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p)
    (hn : T.labels.Nodup) {x : X} (hx : x ∈ forestLabels F.children) :
    (forestShapeLabels (forestShapeOf F.children).1).count x = 1 := by
  rw [← labels_realizeForest _ (forestShapeOf F.children).2, realize_forestShapeOf]
  exact Multiset.count_eq_one_of_mem (by
    have hn' := F.tree_eq ▸ hn
    rw [Spine.plug_labels] at hn'
    exact (Multiset.nodup_add.mp hn').2.1) hx

private theorem Anchor.eval {O : Type} {a : O} {T : CompactTree (Name O)}
    (A : Anchor a T) (D : Trial) (ht : 0 < D.ρ)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (F : Assignment (Configuration D.N) M → ℝ) (W : NativePath D → ℝ)
    (hW : Measurable W) {B : ℝ} (hB : ∀ ω, ‖W ω‖ ≤ B) :
    T.anchoredNamed (trialCompleted D ht) D.profile.val D.s (.inl a) M F W =
      ∫ z, W z.1.1 * F (readNames M (A.stem.sideSpinShape A.terminal)
        (A.stem.readSideSpin A.terminal z)) ∂anchoredLaw D ht A.stem := by
  have hn := A.tree_eq ▸ A.nodup
  have hf := A.stem.focus_plug (.inl a) A.terminal A.mem
    (A.stem.omitsOutside_of_plug_nodup (.leaf A.terminal) hn A.mem)
  conv_lhs => rw [A.tree_eq, CompactTree.anchoredNamed, hf, Option.elim_some]
  exact A.stem.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A.terminal M F W
    hW hB (fun x hx => Multiset.count_eq_one_of_mem hn (A.tree_eq ▸ hM x hx))

private def pointIndicator {V : Type} (a v : V) : ℝ :=
  if v = a then 1 else 0

private theorem integrate_finite_read {Ω E V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → E) (read : Ω → V) (hm : Measurable read) (H : E → V → ℝ)
    (hH : ∀ a, Measurable (fun z => H (path z) a)) {K : ℝ} (hK : ∀ z a, ‖H (path z) a‖ ≤ K) :
    (∫ z, H (path z) (read z) ∂μ) =
      ∑ a, ∫ z, H (path z) a * pointIndicator a (read z) ∂μ := by
  let f (a : V) (z : Ω) := H (path z) a * pointIndicator a (read z)
  have hi (a : V) : Integrable (f a) μ := by
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => pointIndicator a (read z)) from
      Measurable.ite (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
      K (.of_forall fun z => ?_)
    by_cases he : read z = a
    · simpa [f, pointIndicator, he] using hK z a
    · simpa [f, pointIndicator, he] using (norm_nonneg (H (path z) a)).trans (hK z a)
  have he (z : Ω) : H (path z) (read z) = ∑ a, f a z := by
    rw [Finset.sum_eq_single (read z)]
    · simp [f, pointIndicator]
    · intro a _ ha
      simp [f, pointIndicator, ha.symm]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun a _ => hi a)

private theorem anchor_fork_integral {O : Type} {a : O} {T : CompactTree (Name O)}
    (D : Trial) (ht : 0 < D.ρ) (A : Anchor a T) {p : Level} (F : Fork T p)
    (ha : Sum.inl a ∈ forestLabels F.children)
    (H : NativePath D → (Name O → Configuration D.N) → ℝ)
    (hH : ∀ w, Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω w))
    {B : ℝ} (hB : ∀ ω w, ‖H ω w‖ ≤ B) :
    (∫ z, H z.1.1 (A.read D z) ∂anchoredLaw D ht A.stem) =
      ∫ z, H z.1 (F.read D z) ∂F.stem.forkLaw (trialCompleted D ht) D.profile.val D.s p F.children := by
  let M : Finset (Name O) := ⟨T.labels, A.nodup⟩
  let J (ω : NativePath D) (w : Assignment (Configuration D.N) M) := H ω (Rearranged.extend w)
  let ar (z : AnchoredOutcome D A.stem) :=
    readNames M (A.stem.sideSpinShape A.terminal) (A.stem.readSideSpin A.terminal z)
  let fr (z : Spine.ForkSample D.N F.stem F.children) :=
    readNames M (F.stem.continuationShape (.fork p F.children)) (F.stem.readFork p F.children z)
  have har : Measurable ar := by
    let _ := outcomeSingleton (S := Configuration D.N) (A.stem.sideSpinShape A.terminal)
    exact (measurable_of_finite (readNames M (A.stem.sideSpinShape A.terminal))).comp
      (A.stem.readSideSpin_measurable A.terminal)
  have hfr : Measurable fr := by
    let _ := outcomeSingleton (S := Configuration D.N) (F.stem.continuationShape (.fork p F.children))
    exact (measurable_of_finite (readNames M (F.stem.continuationShape (.fork p F.children)))).comp
      (F.stem.readFork_measurable p F.children)
  have ha' (z) : Rearranged.extend (ar z) = A.read D z :=
    Rearranged.complete_read ((A.stem.sideSpinShape_labels A.terminal).trans (congrArg labels A.tree_eq.symm))
      (A.stem.readSideSpin A.terminal z)
  have hf' (z) : Rearranged.extend (fr z) = F.read D z :=
    Rearranged.complete_read ((F.stem.continuationShape_labels (.fork p F.children)).trans
      (congrArg labels F.tree_eq.symm))
      (F.stem.readFork p F.children z)
  let _ := anchoredLaw_probability D ht A.stem
  let _ := F.stem.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p F.children
  have hJ (w) : Measurable (fun ω => J ω w) :=
    (hH _).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  simp_rw [← ha', ← hf']
  change (∫ z, J z.1.1 (ar z) ∂anchoredLaw D ht A.stem) = ∫ z, J z.1 (fr z) ∂_
  rw [integrate_finite_read _ _ _ har J (fun w => (hJ w).comp measurable_fst.fst) (fun z w => hB _ _),
    integrate_finite_read _ _ _ hfr J (fun w => (hJ w).comp measurable_fst) (fun z w => hB _ _)]
  apply Finset.sum_congr rfl
  intro w _
  rw [← A.eval D ht M (fun _ hx => hx) (pointIndicator w) (J · w) (hJ w) (fun ω => hB ω _)]
  conv_lhs => rw [F.tree_eq]
  exact CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s
    F.stem p F.children (.inl a) ha (F.tree_eq ▸ A.forward) (F.tree_eq ▸ A.nodup) M (pointIndicator w)
    (fun x hx => F.tree_eq ▸ Multiset.count_eq_one_of_mem A.nodup hx) (J · w) (hH _) (fun ω => hB ω _)

private theorem predictor_adapted (D : Trial) (ht : 0 < D.ρ) {q p : Level} (hqp : q ≤ p) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht q) :=
  ((nativePairRead_measurable D ht q _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q)).mono
    ((anisotropicBrownianFiltration D.N).mono (Real.toNNReal_mono hqp)) le_rfl

private def pairRead {O : Type} (D : Trial) (q : Level) (x y : Name O)
    (w : Name O → Configuration D.N) : ℝ :=
  centeredDrawOverlap D q (w x, w y)

private def pairResidual {O : Type} (D : Trial) (ht : 0 < D.ρ) (q : Level) (x y : Name O)
    (ω : NativePath D) (w : Name O → Configuration D.N) : ℝ :=
  pairRead D q x y w - anchorPredictor D ht q ω

private theorem norm_mul_bound {x y a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem pair_residual_bound {O : Type} (D : Trial) (ht : 0 < D.ρ) (q : Level) (x y : Name O)
    (ω : NativePath D) (w : Name O → Configuration D.N) : ‖pairResidual D ht q x y ω w‖ ≤ 4 := by
  refine (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D q _)
    (anchorPredictor_bound D ht q ω)).trans_eq ?_)
  norm_num

private theorem residual_read {O : Type} {T : CompactTree (Name O)} {p : Level} (F : Fork T p)
    (D : Trial) (ht : 0 < D.ρ) (hn : T.labels.Nodup) {x y : Name O}
    (hx : x ∈ forestLabels F.children) (hy : y ∈ forestLabels F.children)
    (z : Spine.ForkSample D.N F.stem F.children) :
    pairResidual D ht p x y z.1 (F.read D z) = forkResidual D ht p F.children x y (z.1, z.2.2) := by
  simp only [pairResidual, pairRead, forkResidual, forkPairTest, F.read_active D hn hx, F.read_active D hn hy]
  rfl

private theorem centered_square {O : Type} [Fintype O] {a : O} {T : CompactTree (Name O)} (A : Anchor a T)
    (D : Trial) (ht : 0 < D.ρ) {p : Level} (F : Fork T p)
    (ha : Sum.inl a ∈ forestLabels F.children) {x y : Name O}
    (hx : x ∈ forestLabels F.children) (hy : y ∈ forestLabels F.children)
    (hxy : separatedAtFork x y F.children)
    (G : (O → Configuration D.N) → ℝ) (H : Spine.SideOutcome D.N F.stem → ℝ)
    (hG : ∀ z : Spine.ForkSample D.N F.stem F.children, G (old (F.read D z)) = H z.2.1) :
    (∫ z, (G (old (A.read D z)) * pairResidual D ht p x y z.1.1 (A.read D z)) ^ 2
      ∂anchoredLaw D ht A.stem) =
    ∫ ω, (∫ side, (H side)^2 ∂F.stem.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D := by
  let E := fun (ω : NativePath D) (w : Name O → Configuration D.N) =>
    (G (old w) * pairResidual D ht p x y ω w)^2
  let B := ∑ w : O → Configuration D.N, ‖G w‖
  have hGb (w) : ‖G w‖ ≤ B := Finset.single_le_sum (fun v _ => norm_nonneg (G v)) (Finset.mem_univ w)
  have he := anchor_fork_integral D ht A F ha E
    (fun w => (measurable_const.mul (measurable_const.sub (predictor_adapted D ht le_rfl))).pow_const 2)
    (fun ω w => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_bound (hGb _) (pair_residual_bound D ht p x y ω w)) 2))
  change (∫ z, E z.1.1 (A.read D z) ∂_) = _
  rw [he]
  simp only [E, hG, mul_pow, residual_read F D ht A.nodup hx hy]
  exact F.stem.forkResidual_square_path D ht (F.order A.forward).1 p F.children (F.order A.forward).2
    x y hxy (F.count A.nodup hx) (F.count A.nodup hy) (fun z => (H z)^2)

private theorem centered_zero {O : Type} {a : O} {T : CompactTree (Name O)} (A : Anchor a T)
    (D : Trial) (ht : 0 < D.ρ) {p : Level} (F : Fork T p)
    (ha : Sum.inl a ∈ forestLabels F.children) {u v : Name O}
    (hu : u ∈ forestLabels F.children) (hv : v ∈ forestLabels F.children)
    (huv : separatedAtFork u v F.children)
    (J : NativePath D → (Name O → Configuration D.N) → ℝ)
    (hJ : ∀ w, Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] (J · w))
    {B : ℝ} (hB : ∀ ω w, ‖J ω w‖ ≤ B)
    (K : NativePath D × Spine.SideOutcome D.N F.stem → ℝ)
    (hK : Measurable K) (hKB : ∀ z, ‖K z‖ ≤ B)
    (he : ∀ z : Spine.ForkSample D.N F.stem F.children, J z.1 (F.read D z) = K (z.1, z.2.1)) :
    (∫ z, J z.1.1 (A.read D z) * pairResidual D ht p u v z.1.1 (A.read D z)
      ∂anchoredLaw D ht A.stem) = 0 := by
  rw [anchor_fork_integral D ht A F ha (fun ω w => J ω w * pairResidual D ht p u v ω w)
    (fun w => (hJ w).mul (measurable_const.sub (predictor_adapted D ht le_rfl)))
    (fun ω w => norm_mul_bound (hB ω w) (pair_residual_bound D ht p u v ω w))]
  simp only [he, residual_read F D ht A.nodup hu hv]
  exact F.stem.forkResidual_known_integral_zero D ht p F.children (F.order A.forward).2
    u v huv (F.count A.nodup hu) (F.count A.nodup hv) K hK hKB

private theorem earlier_residual_square {O : Type} {a : O} {T : CompactTree (Name O)} (A : Anchor a T)
    (D : Trial) (ht : 0 < D.ρ) {p : Level} (F : Fork T p)
    (ha : Sum.inl a ∈ forestLabels F.children) {u v : Name O}
    (hu : u ∈ forestLabels F.children) (hv : v ∈ forestLabels F.children)
    (huv : separatedAtFork u v F.children) :
    (∫ z, (pairResidual D ht p u v z.1.1 (A.read D z)) ^ 2 ∂anchoredLaw D ht A.stem) =
      physicalThermalSquare D p := by
  let _ := F.stem.trialSideKernel_markov D
  have hOne (ω : Path.Point D) : (F.stem.trialSideKernel D ω).real univ = 1 := by
    let _ : IsProbabilityMeasure (F.stem.trialSideKernel D ω) :=
      (F.stem.trialSideKernel_markov D).isProbabilityMeasure (ω : Sample D)
    exact probReal_univ
  rw [anchor_fork_integral D ht A F ha (fun ω w => (pairResidual D ht p u v ω w)^2)
    (fun w => (measurable_const.sub (predictor_adapted D ht le_rfl)).pow_const 2)
    (fun ω w => (norm_pow _ _).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (pair_residual_bound D ht p u v ω w) 2))]
  simp only [residual_read F D ht A.nodup hu hv]
  have h := F.stem.forkResidual_square_path D ht (F.order A.forward).1 p F.children
    (F.order A.forward).2 u v huv (F.count A.nodup hu) (F.count A.nodup hv) (fun _ => (1:ℝ))
  simpa only [one_mul, integral_const, smul_eq_mul, mul_one, hOne,
    Energy.drawThermal_integral_eq] using h

private theorem earlier_pair_price {O : Type} [Fintype O] {a : O} {T : CompactTree (Name O)}
    (A : Anchor a T) (D : Trial) (ht : 0 < D.ρ) {q p : Level} (hqp : q ≤ p) (F : Fork T p)
    (ha : Sum.inl a ∈ forestLabels F.children) {x y u v : Name O}
    (hu : u ∈ forestLabels F.children) (hv : v ∈ forestLabels F.children)
    (huv : separatedAtFork u v F.children)
    (hxy : (x ∈ F.stem.labels ∧ y ∈ F.stem.labels) ∨
      ∃ J : Fork T q, Sum.inl a ∈ forestLabels J.children ∧ x ∈ forestLabels J.children ∧
        y ∈ forestLabels J.children ∧ separatedAtFork x y J.children)
    (G : (O → Configuration D.N) → ℝ) (H : Spine.SideOutcome D.N F.stem → ℝ)
    (hG : ∀ z : Spine.ForkSample D.N F.stem F.children, G (old (F.read D z)) = H z.2.1)
    {C : ℝ} (hC : ∀ w, ‖G w‖ ≤ C) (hH : ∀ z, ‖H z‖ ≤ C) :
    |∫ z, (G (old (A.read D z)) * pairRead D q x y (A.read D z)) *
          pairResidual D ht p u v z.1.1 (A.read D z) ∂anchoredLaw D ht A.stem| ≤
      √(∫ ω, (∫ side, (H side)^2 ∂F.stem.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D) *
        √(physicalThermalSquare D q) := by
  let μ := anchoredLaw D ht A.stem
  let _ := anchoredLaw_probability D ht A.stem
  let _ := forestOutcomeSingleton (S := Configuration D.N) F.stem.sideShape
  rcases hxy with hSide | ⟨J, hJa, hx, hy, hSep⟩
  · let K (z : NativePath D × Spine.SideOutcome D.N F.stem) :=
      H z.2 * pairRead D q x y (F.stem.readSide z.2)
    have he := centered_zero A D ht F ha hu hv huv (fun _ w => G (old w) * pairRead D q x y w)
      (fun _ => measurable_const)
      (fun _ w => norm_mul_bound (hC _) (centeredDrawOverlap_bound D q _)) K
      ((measurable_of_finite (fun s : Spine.SideOutcome D.N F.stem =>
        H s * pairRead D q x y (F.stem.readSide s))).comp measurable_snd)
      (fun z => norm_mul_bound (hH _) (centeredDrawOverlap_bound D q _))
      (fun z => by rw [hG]; simp only [K, pairRead, F.read_side D A.nodup hSide.1,
        F.read_side D A.nodup hSide.2])
    rw [he, abs_zero]
    positivity
  · let R (z : AnchoredOutcome D A.stem) := pairResidual D ht p u v z.1.1 (A.read D z)
    let X (z : AnchoredOutcome D A.stem) := pairRead D q x y (A.read D z)
    let B (z : AnchoredOutcome D A.stem) := anchorPredictor D ht q z.1.1
    let W (z : AnchoredOutcome D A.stem) := G (old (A.read D z)) * R z
    have hRm : Measurable R :=
      (anchoredSpins_function_measurable D A.stem A.terminal (pairRead D p u v)).sub
        ((anchorPredictor_measurable D ht p).comp measurable_fst.fst)
    have hX : MemLp X ⊤ μ := MemLp.of_bound
      (anchoredSpins_function_measurable D A.stem A.terminal (pairRead D q x y)).aestronglyMeasurable
      2 (.of_forall fun _ => centeredDrawOverlap_bound D q _)
    have hB : MemLp B ⊤ μ := MemLp.of_bound
      ((anchorPredictor_measurable D ht q).comp measurable_fst.fst).aestronglyMeasurable
      2 (.of_forall fun z => anchorPredictor_bound D ht q z.1.1)
    have hW : MemLp W ⊤ μ := MemLp.of_bound
      ((anchoredSpins_function_measurable D A.stem A.terminal (G ∘ old)).mul hRm).aestronglyMeasurable
      (C * 4) (.of_forall fun z => norm_mul_bound (hC _) (pair_residual_bound D ht p u v z.1.1 (A.read D z)))
    let K (z : NativePath D × Spine.SideOutcome D.N F.stem) := H z.2 * anchorPredictor D ht q z.1
    have hzero := centered_zero A D ht F ha hu hv huv (fun ω w => G (old w) * anchorPredictor D ht q ω)
      (fun _ => measurable_const.mul (predictor_adapted D ht hqp))
      (fun ω w => norm_mul_bound (hC _) (anchorPredictor_bound D ht q ω)) K
      (((measurable_of_finite H).comp measurable_snd).mul ((anchorPredictor_measurable D ht q).comp measurable_fst))
      (fun z => norm_mul_bound (hH _) (anchorPredictor_bound D ht q z.1)) (fun z => by rw [hG])
    have hZ : (∫ z, W z * B z ∂μ) = 0 := by
      refine (integral_congr_ae (.of_forall fun z => ?_)).trans hzero
      dsimp only [W, B]
      ring
    have he : (∫ z, (G (old (A.read D z)) * X z) * R z ∂μ) = ∫ z, W z * (X z - B z) ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub ((hW.fun_mul hX).integrable le_top) ((hW.fun_mul hB).integrable le_top),
        hZ, sub_zero]
      exact integral_congr_ae (.of_forall fun z => by dsimp only [W]; ring)
    change |∫ z, (G (old (A.read D z)) * X z) * R z ∂μ| ≤ _
    rw [he]
    have h := abs_product_integral (hW.mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ from le_top))
      ((hX.sub hB).mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ from le_top))
    change _ ≤ √(∫ z, (W z)^2 ∂μ) * √(∫ z, (pairResidual D ht q x y z.1.1 (A.read D z))^2 ∂μ) at h
    rw [earlier_residual_square A D ht J hJa hx hy hSep] at h
    exact h.trans_eq (congrArg (fun r : ℝ => √r * √(physicalThermalSquare D q))
      (centered_square A D ht F ha hu hv huv G H hG))

mutual
  private theorem choose_trim {X : Type} (w : CompactWeights) (keep : X → Prop)
      {x : X} (hx : ¬keep x) (a : Level) (T : CompactTree X) (f g : CompactTree X → ℝ)
      (he : ∀ U, U.trimKeep keep = T.trimKeep keep → f U = g U) :
      T.choose w x a f = T.choose w x a g := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose, CompactTree.choose, he (.leaf (x ::ₘ A)) (by simp [trimKeep, hx])]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc (fun p _ => he _ (Sites.no_branch hx p _))
    | fork q P =>
      rw [CompactTree.choose, CompactTree.choose, he (.fork q (.cons (.twig x) P)) (by
        rw [Deletion.trim_fork, Deletion.trim_fork, CompactForest.trimKeep, Sites.no_twig hx])]
      have hc := choose_forest_trim w keep hx q P (fun U => f (.fork q U)) (fun U => g (.fork q U))
        (fun U hu => he (.fork q U) (by rw [Deletion.trim_fork, Deletion.trim_fork, hu]))
      rw [hc]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo (fun p _ => he _ (Sites.no_branch hx p _))
  termination_by structural T

  private theorem choose_forest_trim {X : Type} (w : CompactWeights) (keep : X → Prop)
      {x : X} (hx : ¬keep x) (a : Level) (P : CompactForest X) (f g : CompactForest X → ℝ)
      (he : ∀ U, U.trimKeep keep = P.trimKeep keep → f U = g U) :
      chooseChildren w x a P f = chooseChildren w x a P g := by
    cases P with
    | nil => rfl
    | cons T P =>
      rw [chooseChildren, chooseChildren]
      exact congrArg₂ (· + ·)
        (choose_trim w keep hx a T _ _ (fun U hu => he (.cons U P) (by simp only [CompactForest.trimKeep, hu])))
        (choose_forest_trim w keep hx a P _ _ (fun U hu => he (.cons T U) (by simp only [CompactForest.trimKeep, hu])))
  termination_by structural P
end

private theorem run_trim_congr {X : Type} (w : CompactWeights) (keep : X → Prop)
    (a : Level) (l : List X) (hl : ∀ x ∈ l, ¬keep x) (T : CompactTree X) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.trimKeep keep = T.trimKeep keep → f U = g U) :
    T.run w a l f = T.run w a l g := by
  induction l generalizing T with
  | nil => exact he T rfl
  | cons x l ih =>
    rw [CompactTree.run, CompactTree.run]
    exact choose_trim w keep (hl x List.mem_cons_self) a T _ _ (fun U hu =>
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) U (fun V hv => he V (hv.trans hu)))

private theorem run_forward_congr {X : Type} (w : CompactWeights) (a : Level)
    (l : List X) (T : CompactTree X) (hT : Deletion.Ordered a T) (f g : CompactTree X → ℝ)
    (he : ∀ U, Deletion.Ordered a U → f U = g U) :
    T.run w a l f = T.run w a l g := by
  induction l generalizing T with
  | nil => exact he T hT
  | cons x l ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x a T hT _ _ (fun U hu => ih U hu)

private theorem run_price {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hw : w.Bounded 1 1) (p : Level) (hp : w.free {p} = 0) (l : List X)
    (T : CompactTree X) (hT : Deletion.Ordered 0 T) (keep : X → Prop)
    (hl : ∀ x ∈ l, ¬keep x) (f : CompactTree X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ U, Deletion.Ordered 0 U → U.trimKeep keep = T.trimKeep keep →
      U.windowForks {p} = T.windowForks {p} → U.labels = (↑l : Multiset X) + T.labels → ‖f U‖ ≤ C) :
    ‖T.run w 0 l f‖ ≤ compactRunEnvelope 3 C l.length T.size := by
  let k (U : CompactTree X) :=
    if Deletion.Ordered 0 U then
      if U.trimKeep keep = T.trimKeep keep then
        if U.windowForks {p} = T.windowForks {p} then
          if U.labels = (↑l : Multiset X) + T.labels then f U else 0
        else 0
      else 0
    else 0
  have he : T.run w 0 l f = T.run w 0 l k := by
    let f₁ (U : CompactTree X) := if Deletion.Ordered 0 U then f U else 0
    let f₂ (U : CompactTree X) := if U.trimKeep keep = T.trimKeep keep then f₁ U else 0
    let f₃ (U : CompactTree X) := if U.windowForks {p} = T.windowForks {p} then f₂ U else 0
    calc
      _ = T.run w 0 l f₁ := run_forward_congr w 0 l T hT _ _ (by simp +contextual [f₁])
      _ = T.run w 0 l f₂ := run_trim_congr w keep 0 l hl T _ _ (by simp +contextual [f₂])
      _ = T.run w 0 l f₃ := T.run_congr_window w {p} hp 0 l _ _ (by simp +contextual [f₃])
      _ = _ := T.run_labels w 0 l _ _ (fun U h => by
        simp only [f₃, f₂, f₁, k, h, ite_true]
        split_ifs <;> rfl)
  rw [he]
  have h := T.run_bound w hw hC 0 l k (fun U => by
    unfold k
    split_ifs with ho htr hwin hL
    · exact hb U ho htr hwin hL
    all_goals simpa only [norm_zero] using hC) T.size le_rfl
  norm_num at h ⊢
  exact h

mutual
  private def findFork {X : Type} (p : Level) : CompactTree X → Option (Spine X × CompactForest X)
    | .leaf _ => none
    | .fork q P =>
      if q = p then some (.hole, P)
      else (findForestFork p P).map fun (L, S, R, C) => (.fork q L S R, C)

  private def findForestFork {X : Type} (p : Level) :
      CompactForest X → Option (CompactForest X × Spine X × CompactForest X × CompactForest X)
    | .nil => none
    | .cons T P =>
      match findFork p T with
      | some (S, C) => some (.nil, S, P, C)
      | none => (findForestFork p P).map fun (L, S, R, C) => (.cons T L, S, R, C)
end

mutual
  private theorem find_fork_absent {X : Type} (p : Level) (T : CompactTree X) (h : p ∉ T.forkNodes) :
      findFork p T = none := by
    cases T with
    | leaf => rfl
    | fork q P =>
      simp only [forkNodes, Finset.mem_insert, not_or] at h
      have hqp : q ≠ p := Ne.symm h.1
      simp only [findFork, hqp, ite_false, find_forest_absent p P h.2, Option.map_none]
  termination_by structural T

  private theorem find_forest_absent {X : Type} (p : Level) (P : CompactForest X) (h : p ∉ forestForkNodes P) :
      findForestFork p P = none := by
    cases P with
    | nil => rfl
    | cons T P =>
      simp only [forestForkNodes, Finset.mem_union, not_or] at h
      simp only [findForestFork, find_fork_absent p T h.1, find_forest_absent p P h.2, Option.map_none]
  termination_by structural P
end

private theorem find_forest_append {X : Type} (p : Level) (L R C : CompactForest X) (T : CompactTree X)
    (S : Spine X) (hL : p ∉ forestForkNodes L) (hT : findFork p T = some (S, C)) :
    findForestFork p (L.append (.cons T R)) = some (L, S, R, C) := by
  cases L with
  | nil => simp only [CompactForest.append, findForestFork, hT]
  | cons U L =>
    simp only [forestForkNodes, Finset.mem_union, not_or] at hL
    simp only [CompactForest.append, findForestFork, find_fork_absent p U hL.1,
      find_forest_append p L R C T S hL.2 hT, Option.map_some]
termination_by structural L

private theorem find_fork_plug {X : Type} (p : Level) (S : Spine X) (P : CompactForest X)
    (hS : S.excludesClock p) : findFork p (S.plug (.fork p P)) = some (S, P) := by
  induction S with
  | hole => simp only [Spine.plug, findFork, ite_true]
  | fork q L S R ih =>
    simp only [Spine.plug, findFork, hS.1.symm, ite_false,
      find_forest_append p L R P _ S hS.2.1 (ih hS.2.2.1), Option.map_some]

private theorem trim_plug_congr {X : Type} (keep : X → Prop) (S : Spine X) (T U : CompactTree X)
    (h : T.trimKeep keep = U.trimKeep keep) :
    (S.plug T).trimKeep keep = (S.plug U).trimKeep keep := by
  induction S with
  | hole => exact h
  | fork q L S R ih =>
    rw [Spine.plug, Spine.plug, Deletion.trim_fork, Deletion.trim_fork,
      Spine.trim_append, Spine.trim_append, CompactForest.trimKeep, CompactForest.trimKeep, ih]

private theorem trim_fork_eq {X : Type} (keep : X → Prop) (p : Level) (S : Spine X) (P : CompactForest X)
    (hS : S.excludesClock p) (hP : p ∉ forestForkNodes P)
    (B : CompactTree X) (hB : p ∈ B.forkNodes)
    (ht : (S.plug (.fork p P)).trimKeep keep = some B) :
    B = (S.trimSide keep).plug (.fork p (P.trimKeep keep)) := by
  cases he : P.trimKeep keep with
  | nil =>
    have hc : (CompactTree.fork p P).trimKeep keep = (CompactTree.leaf (0 : Multiset X)).trimKeep keep := by
      simp [he, CompactTree.trimKeep]
    have hh := (trim_plug_congr keep S _ _ hc).symm.trans ht
    exact False.elim ((S.notMem_plug_forkNodes (.leaf 0) hS (by simp [forkNodes]))
      ((S.plug (.leaf 0)).trimKeep_forkNodes keep B hh hB))
  | cons V R =>
    cases R with
    | nil =>
      have hc : (CompactTree.fork p P).trimKeep keep = some V := by simp [Deletion.trim_fork, he, Deletion.contract]
      have hv : p ∉ V.forkNodes := by
        intro hp
        apply hP (P.trimKeep_forkNodes keep ?_)
        simp [he, forestForkNodes, hp]
      have hE := Option.some.inj (ht.symm.trans (S.trim_side_plug keep (.fork p P) V hc))
      exact False.elim (((S.trimSide keep).notMem_plug_forkNodes V (S.trimSide_excludesClock keep hS) hv)
        (hE ▸ hB))
    | cons W R =>
      have hc : (CompactTree.fork p P).trimKeep keep = some (.fork p (.cons V (.cons W R))) := by
        simp [Deletion.trim_fork, he, Deletion.contract]
      exact Option.some.inj (ht.symm.trans (S.trim_side_plug keep _ _ hc))

private theorem separated_append {X : Type} (x y : X) (L R : CompactForest X) :
    separatedAtFork x y (L.append R) ↔ separatedAtFork x y L ∧ separatedAtFork x y R := by
  cases L with
  | nil => simp [CompactForest.append, separatedAtFork]
  | cons T L => simp only [CompactForest.append, separatedAtFork, separated_append x y L R, and_assoc]
termination_by structural L

private theorem separated_of_absent {X : Type} (x y : X) (P : CompactForest X) (h : x ∉ forestLabels P) :
    separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons T P =>
    simp only [forestLabels, Multiset.mem_add, not_or] at h
    exact ⟨fun H => h.1 H.1, separated_of_absent x y P h.2⟩
termination_by structural P

private theorem separated_trim {X : Type} (x y : X) (keep : X → Prop) (hx : keep x) (hy : keep y)
    (P : CompactForest X) : separatedAtFork x y (P.trimKeep keep) ↔ separatedAtFork x y P := by
  cases P with
  | nil => rfl
  | cons T P =>
    have ht := T.trimKeep_labels keep
    cases h : T.trimKeep keep with
    | none =>
      have he : x ∉ T.labels := by
        intro hm
        have hh := Multiset.mem_filter.mpr ⟨hm, hx⟩
        rw [← ht, h] at hh
        exact Multiset.notMem_zero x hh
      simpa only [CompactForest.trimKeep, h, separatedAtFork, he, false_and, not_false_eq_true, true_and] using
        separated_trim x y keep hx hy P
    | some U =>
      rw [h, Option.elim_some] at ht
      simp only [CompactForest.trimKeep, h, separatedAtFork, ht, Multiset.mem_filter, hx, hy, and_true,
        separated_trim x y keep hx hy P]
termination_by structural P

private theorem separated_symm {X : Type} (x y : X) (P : CompactForest X) :
    separatedAtFork x y P → separatedAtFork y x P := by
  cases P with
  | nil => exact id
  | cons T P => exact fun h => ⟨fun h' => h.1 h'.symm, separated_symm x y P h.2⟩
termination_by structural P

private theorem separated_of_unique_clock {X : Type} (p : Level) (hp : p < 1) (P : CompactForest X)
    (hn : p ∉ forestForkNodes P) (x y : X) (he : sharedLevelForest x y p P = p) :
    separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons T P =>
    simp only [forestForkNodes, Finset.mem_union, not_or] at hn
    by_cases hb : x ∈ T.labels ∧ y ∈ T.labels
    · rw [sharedLevelForest, ite_eq_left hb] at he
      exact False.elim (T.sharedLevel_ne_noClock p hp x y hn.1 he)
    · rw [sharedLevelForest, ite_eq_right hb] at he
      exact ⟨hb, separated_of_unique_clock p hp P hn.2 x y he⟩
termination_by structural P

private theorem cross_fork {X : Type} (S : Spine X) (T : CompactTree X) (x y a : X)
    (hn : (S.plug T).labels.Nodup) (hx : x ∈ T.labels) (ha : a ∈ T.labels)
    (hy : y ∉ T.labels) (hy' : y ∈ (S.plug T).labels) :
    ∃ (q : Level) (F : Fork (S.plug T) q),
      (S.plug T).sharedLevel x y = q ∧
        a ∈ forestLabels F.children ∧ x ∈ forestLabels F.children ∧ y ∈ forestLabels F.children ∧
        separatedAtFork x y F.children := by
  induction S with
  | hole => exact False.elim (hy hy')
  | fork p L S R ih =>
    let V := S.plug T
    let P := L.append (.cons V R)
    have hn' : (CompactTree.fork p P).labels.Nodup := hn
    have hnV : V.labels.Nodup := by
      simp only [labels, P, Spine.append_labels, forestLabels, Multiset.nodup_add] at hn'
      exact hn'.2.1.1
    have hSide := (Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx
    have hxL : x ∉ forestLabels L := hSide.1
    have hxR : x ∉ forestLabels R := hSide.2.2
    change y ∈ forestLabels P at hy'
    have he : sharedLevelForest x y p P = if y ∈ V.labels then V.sharedLevel x y else p := by
      dsimp only [P]
      rw [Rearranged.append_level, Rearranged.skip _ (fun h => hxL h.1), sharedLevelForest,
        Rearranged.skip _ (fun h => hxR h.1)]
      simp only [show x ∈ V.labels from S.mem_plug T hx, true_and]
    by_cases hyV : y ∈ V.labels
    · obtain ⟨q, F, hq, hA, hX, hY, hSep⟩ := ih hnV hyV
      exact ⟨q, ⟨.fork p L F.stem R, F.children, by
        change CompactTree.fork p (L.append (.cons V R)) =
          CompactTree.fork p (L.append (.cons (F.stem.plug (.fork q F.children)) R))
        rw [← F.tree_eq]⟩, (he.trans (ite_eq_left hyV)).trans hq, hA, hX, hY, hSep⟩
    · have hmem (z : X) (hz : z ∈ V.labels) : z ∈ forestLabels P := by
        dsimp only [P]
        rw [Spine.append_labels, forestLabels]
        exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hz)))
      refine ⟨p, ⟨.hole, P, rfl⟩, he.trans (ite_eq_right hyV),
        hmem a (S.mem_plug T ha), hmem x (S.mem_plug T hx), hy', ?_⟩
      apply (separated_append x y L (.cons V R)).mpr
      exact ⟨separated_of_absent x y L hxL, fun h => hyV h.2, separated_of_absent x y R hxR⟩

private theorem recover_fork {X : Type} (p : Level) (T : CompactTree X) (keep : X → Prop)
    (hWin : T.windowForks {p} = p ::ₘ 0) (S₀ : Spine X) (P₀ : CompactForest X)
    (hS₀ : S₀.excludesClock p) (ht : T.trimKeep keep = some (S₀.plug (.fork p P₀))) :
    ∃ F : Fork T p, F.stem.excludesClock p ∧ p ∉ forestForkNodes F.children ∧
      F.stem.trimSide keep = S₀ ∧ F.children.trimKeep keep = P₀ := by
  obtain ⟨S, P, hT, hS, hP⟩ := T.windowFork_unique_spine {p} p hWin
  have hSn := S.excludesClock_of_avoidsWindow {p} p (mem_singleton p) hS
  have hPn : p ∉ forestForkNodes P := fun hp => by
    have he := (P.mem_windowForks {p} p).mpr ⟨mem_singleton p, hp⟩
    rw [hP] at he
    exact Multiset.notMem_zero p he
  have hb : p ∈ (S₀.plug (.fork p P₀)).forkNodes :=
    CompactTree.plug_forkNodes S₀ (.fork p P₀) (Finset.mem_insert_self _ _)
  have he := trim_fork_eq keep p S P hSn hPn _ hb (hT ▸ ht)
  have he' := congrArg (findFork p) he
  rw [find_fork_plug _ _ _ hS₀, find_fork_plug _ _ _ (S.trimSide_excludesClock keep hSn)] at he'
  exact ⟨⟨S, P, hT⟩, hSn, hPn, congrArg Prod.fst (Option.some.inj he').symm,
    congrArg Prod.snd (Option.some.inj he').symm⟩

mutual
  private theorem ordered_of_forward {X : Type} (a : Level) (T : CompactTree X)
      (h : T.forward a) : Deletion.Ordered a T := by
    cases T with
    | leaf => trivial
    | fork p P => exact ⟨h.1, ordered_forest_of_forward p P h.2⟩
  termination_by structural T

  private theorem ordered_forest_of_forward {X : Type} (a : Level) (P : CompactForest X)
      (h : P.forward a) : Deletion.OrderedForest a P := by
    cases P with
    | nil => trivial
    | cons T P => exact ⟨ordered_of_forward a T h.1, ordered_forest_of_forward a P h.2⟩
  termination_by structural P
end

private theorem earlier_fork_or_side {X : Type} {T : CompactTree X} {p q : Level}
    (F : Fork T p) (hT : T.forward 0) (hn : T.labels.Nodup)
    {a x y : X} (ha : a ∈ forestLabels F.children) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hq : T.sharedLevel x y = q) (hqp : q < p) :
    (x ∈ F.stem.labels ∧ y ∈ F.stem.labels) ∨
      ∃ J : Fork T q, a ∈ forestLabels J.children ∧ x ∈ forestLabels J.children ∧
        y ∈ forestLabels J.children ∧ separatedAtFork x y J.children := by
  let U := CompactTree.fork p F.children
  have hn' : (F.stem.plug U).labels.Nodup := F.tree_eq ▸ hn
  have hs : T.labels = F.stem.labels + U.labels := (congrArg labels F.tree_eq).trans (F.stem.plug_labels U)
  have hnp : ¬(x ∈ U.labels ∧ y ∈ U.labels) := by
    intro h
    have ho : Deletion.Ordered p U := ⟨le_rfl, ordered_forest_of_forward p _ (F.order hT).2⟩
    have hle := U.sharedLevel_ge_of_forksAtLeast x y p (U.forksAtLeast_of_ordered ho)
    have he := F.stem.sharedLevel_plug U x y h.1 h.2 (F.stem.omitsOutside_of_plug_nodup U hn' h.2)
    rw [← he, ← F.tree_eq, hq] at hle
    exact (not_le_of_gt hqp) hle
  by_cases hX : x ∈ U.labels
  · have hY := fun h => hnp ⟨hX, h⟩
    have hq' : (F.stem.plug U).sharedLevel x y = q := F.tree_eq ▸ hq
    obtain ⟨r, J, hr, hA, hX', hY', hSep⟩ := cross_fork F.stem U x y a hn' hX ha hY (F.tree_eq ▸ hy)
    have he : r = q := hr.symm.trans hq'
    exact .inr ⟨⟨J.stem, J.children, F.tree_eq.trans (J.tree_eq.trans
      (congrArg (fun z => J.stem.plug (.fork z J.children)) he))⟩, hA, hX', hY', hSep⟩
  · by_cases hY : y ∈ U.labels
    · have hq' : (F.stem.plug U).sharedLevel y x = q := by
        rw [CompactTree.sharedLevel_comm, ← F.tree_eq, hq]
      obtain ⟨r, J, hr, hA, hY', hX', hSep⟩ := cross_fork F.stem U y x a hn' hY ha hX (F.tree_eq ▸ hx)
      have he : r = q := hr.symm.trans hq'
      exact .inr ⟨⟨J.stem, J.children, F.tree_eq.trans (J.tree_eq.trans
        (congrArg (fun z => J.stem.plug (.fork z J.children)) he))⟩, hA, hX', hY',
        separated_symm y x J.children hSep⟩
    · rw [hs, Multiset.mem_add] at hx hy
      exact .inl ⟨hx.resolve_right hX, hy.resolve_right hY⟩

private theorem active_pair {X : Type} {T : CompactTree X} {p : Level} (F : Fork T p)
    (hp : p < 1) (hn : T.labels.Nodup) (hS : F.stem.excludesClock p) (hP : p ∉ forestForkNodes F.children)
    {x y : X} (hx : x ∈ T.labels) (hy : y ∈ T.labels) (he : T.sharedLevel x y = p) :
    x ∈ forestLabels F.children ∧ y ∈ forestLabels F.children ∧ separatedAtFork x y F.children := by
  let U := CompactTree.fork p F.children
  have h := F.stem.mem_of_sharedLevel_excluded U p hp hS x y (F.tree_eq ▸ hx) (F.tree_eq ▸ hy) (F.tree_eq ▸ he)
  have h' := F.stem.sharedLevel_plug U x y h.1 h.2
    (F.stem.omitsOutside_of_plug_nodup U (F.tree_eq ▸ hn) h.2)
  exact ⟨h.1, h.2, separated_of_unique_clock p hp F.children hP x y
    (h'.symm.trans (F.tree_eq ▸ he))⟩

private def combEquiv {X Y : Type} (n : ℕ) (e : X → Y) : (B : Observations X) →
    Spine.SideOutcome n (comb B) ≃ᵐ Spine.SideOutcome n (comb (renameObservations e B))
  | [] => MeasurableEquiv.refl _
  | (_, _, _) :: B =>
    (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.refl _).prodCongr (combEquiv n e B))

private theorem comb_rename_occurs {X Y : Type} (n : ℕ) (e : X → Y) (he : Function.Injective e)
    (x : X) (u : Configuration n) : ∀ (B : Observations X) (z : Spine.SideOutcome n (comb B)),
    occursForest (e x) u (comb (renameObservations e B)).sideShape (combEquiv n e B z) ↔
      occursForest x u (comb B).sideShape z
  | [], _ => Iff.rfl
  | (q, c, d) :: B, z => by
    have ih := comb_rename_occurs n e he x u B z.2.2
    change (occurs (e x) u (.fork (forestShapeOf (CompactForest.cons (twig (e c))
        (CompactForest.cons (twig (e d)) CompactForest.nil))).1) z.1 ∨
      (occurs (e x) u (.fork (forestShapeOf (CompactForest.nil : CompactForest Y)).1) z.2.1 ∨
      occursForest (e x) u (comb (renameObservations e B)).sideShape (combEquiv n e B z.2.2))) ↔
      (occurs x u (.fork (forestShapeOf (CompactForest.cons (twig c)
        (CompactForest.cons (twig d) CompactForest.nil))).1) z.1 ∨
      (occurs x u (.fork (forestShapeOf (CompactForest.nil : CompactForest X)).1) z.2.1 ∨
        occursForest x u (comb B).sideShape z.2.2))
    rw [ih]
    simp [occurs, occursForest, forestShapeOf, shapeOf, twig, he.eq_iff]

private theorem comb_rename_read {X Y : Type} (n : ℕ) (e : X → Y) (he : Function.Injective e)
    (x : X) (B : Observations X) (z : Spine.SideOutcome n (comb B)) :
    (comb (renameObservations e B)).readSide (combEquiv n e B z) (e x) = (comb B).readSide z x := by
  let f (u : Configuration n) := occursForest (e x) u (comb (renameObservations e B)).sideShape (combEquiv n e B z)
  let g (u : Configuration n) := occursForest x u (comb B).sideShape z
  have h : f = g := funext fun u => propext (comb_rename_occurs n e he x u B z)
  unfold Spine.readSide readName
  exact congrArg (fun P : Configuration n → Prop =>
    @dite _ (∃ u, P u) (Classical.propDecidable _) (fun hP => Classical.choose hP) (fun _ => default)) h

private theorem comb_rename_kernel {X Y : Type} (D : Trial) (e : X → Y) : ∀ B : Observations X,
    ((comb B).trialSideKernel D).map (combEquiv D.N e B) =
      (comb (renameObservations e B)).trialSideKernel D
  | [] => Kernel.map_id _
  | (q, c, d) :: B => by
    have ih := comb_rename_kernel D e B
    let _ := (comb B).trialSideKernel_markov D
    let L : CompactForest X := .cons (twig c) (.cons (twig d) .nil)
    let L' : CompactForest Y := .cons (twig (e c)) (.cons (twig (e d)) .nil)
    let N : CompactForest X := .nil
    let N' : CompactForest Y := .nil
    let _ := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
    let _ := trialPathForest_markov D q (forestShapeOf N).1 (forestShapeOf N).2
    change (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ×ₖ
      (trialPathForest D q (forestShapeOf N).1 (forestShapeOf N).2 ×ₖ (comb B).trialSideKernel D)).map
      (Prod.map id (Prod.map id (combEquiv D.N e B))) =
      trialPathForest D q (forestShapeOf L').1 (forestShapeOf L').2 ×ₖ
        (trialPathForest D q (forestShapeOf N').1 (forestShapeOf N').2 ×ₖ
        (comb (renameObservations e B)).trialSideKernel D)
    rw [← ih, ← Kernel.map_prod_map _ _ measurable_id
      (measurable_id.prodMap (combEquiv D.N e B).measurable),
      ← Kernel.map_prod_map _ _ measurable_id (combEquiv D.N e B).measurable,
      Kernel.map_id, Kernel.map_id]
    rfl

private abbrev TestName (h : ℕ) := JointName h ⊕ Bool
private abbrev TreeName (h : ℕ) := Name (TestName h)
private abbrev inclusion (h : ℕ) := jointInclusion (JointName h)
private abbrev movingName (h : ℕ) (b : Bool) : TestName h := inclusion h (none, b)
private abbrev augName (h : ℕ) (b : Bool) : TestName h := .inr b
private abbrev pastObs {h : ℕ} (t : JointTimes h) : Observations (TreeName h) :=
  renameObservations (renameObserved (inclusion h)) (jointPast t.1)
private abbrev pastStem {h : ℕ} (t : JointTimes h) := comb (pastObs t)
private abbrev extendTest {D : Trial} {h : ℕ} (G : JointTest h D.N) (w : TestName h → Configuration D.N) :=
  G (w ∘ inclusion h)

private theorem side_average_rename (D : Trial) {h : ℕ} (t : JointTimes h) (G : JointTest h D.N)
    (ω : Sample D) :
    rawPrefixRead D (pastStem t) (extendTest (D := D) G) ω = jointSideAverage D t G ω := by
  let B := jointPast t.1
  let e := renameObserved (inclusion h)
  let E := combEquiv D.N e B
  have he : Function.Injective e := renameObserved_injective (inclusion h).injective
  let _ := forestOutcomeSingleton (S := Configuration D.N) (pastStem t).sideShape
  unfold rawPrefixRead jointSideAverage
  rw [← comb_rename_kernel D e B, Kernel.map_apply _ E.measurable,
    integral_map E.measurable.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun z => ?_)
  apply congrArg G
  funext o
  exact comb_rename_read D.N e he (.inl o) B z

private def keepObserved {O : Type} : Name O → Prop
  | .inl _ => True
  | .inr _ => False

private def earlierNames (h : ℕ) : Finset (JointName h) :=
  Finset.univ.filter (fun o : JointName h => o.1.isSome)

private abbrev includedEarlier (h : ℕ) : Finset (TestName h) :=
  (earlierNames h).map (inclusion h)

private theorem extend_test_depends {D : Trial} {h : ℕ} (G : JointTest h D.N) (hG : shortTieIgnores D G)
    (w w' : TestName h → Configuration D.N) (he : ∀ o ∈ includedEarlier h, w o = w' o) :
    extendTest (D := D) G w = extendTest (D := D) G w' := by
  apply hG
  rintro ⟨o, b⟩ ha hb
  cases o with
  | none =>
    cases b
    · exact (ha rfl).elim
    · exact (hb rfl).elim
  | some k =>
    exact he (inclusion h (some k,b)) (Finset.mem_map.mpr ⟨(some k,b), by simp [earlierNames], rfl⟩)

private theorem past_observations {h : ℕ} (t : JointTimes h) :
    pastObs t = List.ofFn (fun k => (t.1 k, (.inl (.inl (some k,false)) : TreeName h),
      .inl (.inl (some k,true)))) := by
  simp only [renameObservations, jointPast, List.map_ofFn]
  rfl

private theorem comb_names {X : Type} (B : Observations X) :
    (comb B).labels = (↑(B.flatMap fun z => [z.2.1,z.2.2]) : Multiset X) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    simp [comb, Spine.labels, forestLabels, twig, labels, ih]

private theorem past_stem_mem {h : ℕ} (t : JointTimes h) (o : TestName h) (ho : o ∈ includedEarlier h) :
    Sum.inl o ∈ (pastStem t).labels := by
  obtain ⟨⟨z,b⟩, hz, rfl⟩ := Finset.mem_map.mp ho
  cases z with
  | none => simp [earlierNames] at hz
  | some k =>
    rw [comb_names, Multiset.mem_coe]
    refine List.mem_flatMap.mpr ⟨(t.1 k, .inl (.inl (some k,false)), .inl (.inl (some k,true))), ?_, ?_⟩
    · rw [past_observations]
      exact List.mem_ofFn.mpr ⟨k,rfl⟩
    · cases b <;> simp [jointInclusion]

private theorem past_name_form {h : ℕ} (t : JointTimes h) (z : TreeName h)
    (hz : z ∈ (pastObs t).flatMap (fun o => [o.2.1,o.2.2])) :
    ∃ k : Fin h, ∃ b : Bool, z = .inl (.inl (some k,b)) := by
  obtain ⟨o, ho, hz⟩ := List.mem_flatMap.mp hz
  rw [past_observations] at ho
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  exact hz.elim (fun e => ⟨k,false,e⟩) (fun e => ⟨k,true,e⟩)

private theorem past_names_nodup {h : ℕ} (t : JointTimes h) :
    ((pastObs t).flatMap (fun z => [z.2.1,z.2.2])).Nodup := by
  rw [past_observations, List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hn : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private def initialChildren {h : ℕ} (aug : Bool) (r : Level) : CompactForest (TreeName h) :=
  if aug then
    .cons (twig (.inl (augName h false))) (.cons (twig (.inl (augName h true)))
      (.cons (scalarPairTree (.inl (movingName h false)) (.inl (movingName h true)) r) .nil))
  else
    .cons (twig (.inl (movingName h false))) (.cons (twig (.inl (movingName h true))) .nil)

private def initialTree {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level) : CompactTree (TreeName h) :=
  (pastStem t).plug (.fork t.2 (initialChildren aug r))

private theorem comb_append_plug {X : Type} (A B : Observations X) (T : CompactTree X) :
    (comb (A ++ B)).plug T = (comb A).plug ((comb B).plug T) := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    obtain ⟨q,a,b⟩ := z
    simp only [List.cons_append, comb, Spine.plug, ih]

private theorem initial_eq {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level) :
    initialTree t aug r = combTree (.inl (movingName h false)) (.inl (movingName h true))
      (if aug then r else t.2) (if aug then jointAugment (jointPast t.1) t.2 else pastObs t) := by
  cases aug
  · rfl
  · simp only [initialTree, initialChildren, ↓reduceIte, combTree, Spine.pairChart,
      jointAugment, comb_append_plug]
    rfl

private theorem initial_size {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level) :
    (initialTree t aug r).size ≤ 3 * h + 6 := by
  rw [initial_eq, comb_size]
  have hl : (pastObs t).length = h := by simp [past_observations]
  cases aug
  · simpa only [Bool.false_eq_true, ite_false, hl] using (Nat.le_add_right (3*h+3) 3)
  · simp only [↓reduceIte, jointAugment, List.length_append, List.length_singleton]
    change 3*((pastObs t).length+1)+3 ≤ _
    omega

private theorem comb_ordered {X : Type} (B : Observations X) (a p : Level)
    (hB : (a :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·)) :
    (comb B).ordered a ∧ (comb B).cut a ≤ p := by
  induction B generalizing a with
  | nil => exact ⟨trivial, List.rel_of_pairwise_cons hB (by simp)⟩
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    have h' : (a :: q :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·) := hB
    have hq : a ≤ q := List.rel_of_pairwise_cons h' (by simp)
    exact ⟨⟨hq, (ih q h'.of_cons).1⟩, (ih q h'.of_cons).2⟩

private theorem comb_side_ordered {X : Type} (B : Observations X) : (comb B).sideOrdered := by
  induction B with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    exact ⟨⟨trivial,trivial,trivial⟩, trivial, ih⟩

private theorem initial_order {D : Trial} {h : ℕ} (t : JointTimes h)
    (ht : t ∈ jointDomain D h (· ≤ ·)) (aug : Bool) (r : Level) (hr : t.2 ≤ r) :
    Deletion.Ordered 0 (initialTree t aug r) := by
  apply ordered_of_forward
  have ho : ((0 : Level) :: ((pastObs t).map Prod.fst ++ [t.2])).Pairwise (· ≤ ·) := by
    apply List.pairwise_cons.mpr
    refine ⟨fun _ _ => bot_le, ?_⟩
    rw [renameObservations_clocks]
    rw [jointPast, List.map_ofFn]
    exact ht.1
  obtain ⟨hs, hc⟩ := comb_ordered (pastObs t) 0 t.2 ho
  apply ((pastStem t).clockOrdered_plug 0 (.fork t.2 (initialChildren aug r))).mpr
  refine ⟨hs, comb_side_ordered _, hc, ?_⟩
  cases aug
  · exact ⟨trivial,trivial,trivial⟩
  · exact ⟨trivial,trivial,⟨hr,trivial,trivial,trivial⟩,trivial⟩

private theorem comb_excludes {X : Type} (B : Observations X) (p : Level)
    (hB : ∀ z ∈ B, z.1 ≠ p) : (comb B).excludesClock p := by
  induction B with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q,a,b⟩ := z
    exact ⟨Ne.symm (hB _ List.mem_cons_self), by simp [forestForkNodes, twig, forkNodes],
      ih (fun z hz => hB z (List.mem_cons_of_mem _ hz)), by simp [forestForkNodes]⟩

private theorem initial_window {X : Type} (B : Observations X) (p : Level) (T : CompactTree X)
    (hB : ∀ z ∈ B, z.1 ≠ p) : ((comb B).plug T).windowForks {p} = T.windowForks {p} := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,a,b⟩ := z
    have hn : q ∉ ({p} : Set Level) := hB _ List.mem_cons_self
    simp [comb, Spine.plug, CompactForest.append, CompactTree.windowForks,
      CompactForest.windowForks, hn, ih (fun z hz => hB z (List.mem_cons_of_mem _ hz))]

private theorem earlier_clock_ne {h : ℕ} (t : JointTimes h) (ht : ∀ l, t.1 l < t.2) :
    ∀ z ∈ pastObs t, z.1 ≠ t.2 := by
  rw [past_observations]
  intro z hz
  obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hz
  exact ne_of_lt (ht l)

private theorem initial_window_eq {h : ℕ} (t : JointTimes h) (ht : ∀ l, t.1 l < t.2)
    (aug : Bool) (r : Level) (hr : aug = true → t.2 < r) :
    (initialTree t aug r).windowForks {t.2} = t.2 ::ₘ 0 := by
  rw [initialTree, initial_window (pastObs t) t.2 _ (earlier_clock_ne t ht)]
  cases aug
  · simp [initialChildren, CompactTree.windowForks, CompactForest.windowForks]
  · have hn : r ≠ t.2 := ne_of_gt (hr rfl)
    simp [initialChildren, CompactTree.windowForks, CompactForest.windowForks, scalarPairTree, hn]

private def currentNames {h : ℕ} (aug : Bool) : List (TreeName h) :=
  (if aug then [.inl (augName h false), .inl (augName h true)] else []) ++
    [.inl (movingName h false), .inl (movingName h true)]

private theorem current_labels {h : ℕ} (aug : Bool) (r : Level) :
    forestLabels (@initialChildren h aug r) = (↑(currentNames (h := h) aug) : Multiset (TreeName h)) := by
  cases aug <;> rfl

private theorem initial_labels {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level) :
    (initialTree t aug r).labels =
      (↑((pastObs t).flatMap (fun o => [o.2.1,o.2.2]) ++ currentNames (h := h) aug) : Multiset (TreeName h)) := by
  rw [initialTree, Spine.plug_labels, comb_names, labels, current_labels, Multiset.coe_add]

private theorem initial_keep {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level) :
    (initialTree t aug r).trimKeep keepObserved = some (initialTree t aug r) := by
  apply CompactTree.trimKeep_all_reduced
  · rw [initial_eq]
    exact comb_reduced _ _ _ _
  · rw [initial_labels]
    intro z hz
    rw [Multiset.mem_coe, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨k,b,rfl⟩ := past_name_form t z hz
      trivial
    · cases aug <;> simp [currentNames, keepObserved] at hz ⊢ <;>
        rcases hz with rfl | rfl | rfl | rfl <;> trivial

private theorem inserted_nodup {h : ℕ} (t : JointTimes h) (aug : Bool) (r : Level)
    (i j : ℕ) (hij : i ≠ j) :
    ((↑(marks (O := TestName h) i ++ marks (O := TestName h) j) : Multiset (TreeName h)) +
      (initialTree t aug r).labels).Nodup := by
  rw [initial_labels, Multiset.coe_add, Multiset.coe_nodup, List.nodup_append']
  refine ⟨by simp [marks, mark, hij], ?_, ?_⟩
  · apply List.nodup_append'.mpr
    refine ⟨past_names_nodup t, ?_, ?_⟩
    · cases aug
      · simp [currentNames]
      · simp [currentNames, augName, movingName, jointInclusion]
    · intro z hz hz'
      obtain ⟨k,b,rfl⟩ := past_name_form t z hz
      cases aug <;> simp [currentNames, movingName, augName, jointInclusion] at hz'
  · intro z hz hzt
    rw [List.mem_append] at hzt
    rcases hzt with hzt | hzt
    · obtain ⟨k,b,rfl⟩ := past_name_form t z hzt
      simp [marks, mark] at hz
    · cases aug <;> simp [currentNames] at hzt <;>
        rcases hzt with rfl | rfl | rfl | rfl <;> simp [marks, mark] at hz

private theorem draw_energy_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {h : ℕ} (t : JointTimes h) (G : JointTest h D.N) :
    (∫ ω, jointSideAverage D t (fun w => (G w)^2) ω * Energy.drawThermal D t.2 ω ∂Path.law D) =
      shortEnergy D t G := by
  exact integral_congr_ae ((Energy.drawThermal_eq D hN ht t.2).mono (fun ω he => by
    dsimp only at he ⊢
    rw [he]))

private def residualName {h : ℕ} (aug : Bool) (j : ℕ) (b : Bool) : TreeName h :=
  if aug then .inl (augName h b) else mark j b

private theorem charge_price (D : Trial) (ht : 0 < D.ρ) (hN : 2 ≤ D.N)
    {h : ℕ} (t : JointTimes h) (G : JointTest h D.N) (hG : shortTieIgnores D G) (hp : t.2 < 1)
    (i j : ℕ) (hij : i ≠ j) (aug : Bool) (U : CompactTree (TreeName h)) (hU : U.forward 0)
    (hn : U.labels.Nodup) (F : Fork U t.2) (hf : F.stem.trimSide keepObserved = pastStem t)
    (ha : Sum.inl (movingName h false) ∈ forestLabels F.children)
    (hi : ∀ b, mark i b ∈ U.labels) {q : Level} (hq : U.sharedLevel (mark i false) (mark i true) = q)
    (hqp : q < t.2)
    (hu : residualName (h := h) aug j false ∈ forestLabels F.children)
    (hv : residualName (h := h) aug j true ∈ forestLabels F.children)
    (hsep : separatedAtFork (residualName aug j false) (residualName aug j true) F.children)
    (hj : aug = false → U.sharedLevel (mark j false) (mark j true) = t.2) :
    let H := extendTest (D := D) G
    let V := if aug then augmentedMixedTest D H t.2 (augName h false) (augName h true) else H
    let I : Labels := if aug then {i} else {i,j}
    let M := projectedNames (inclusion h) (earlierNames h) i
    |clippedProductMoment D ht D.profile.val V I U -
      mixedProjectedMoment D ht H t.2 (movingName h false) i M U| ≤
      √(shortEnergy D t G) * √(physicalThermalSquare D q) := by
  intro H V I M
  let R := includedEarlier h
  have hH : ∀ w w', (∀ o ∈ R, w o = w' o) → H w = H w' := extend_test_depends G hG
  have hSide (o : TestName h) (ho : o ∈ R) : Sum.inl o ∈ F.stem.labels := by
    have hm := past_stem_mem t o ho
    rw [← hf, Spine.trimSide_labels] at hm
    exact (Multiset.mem_filter.mp hm).1
  have hUmem (o : TestName h) (ho : o ∈ R) : Sum.inl o ∈ U.labels := by
    rw [F.tree_eq, Spine.plug_labels]
    exact Multiset.mem_add.mpr (.inl (hSide o ho))
  have hProjected (z : TreeName h) :
      z ∈ M ↔ (∃ o ∈ earlierNames h, Sum.inl (inclusion h o) = z) ∨ z = mark i false ∨ z = mark i true := by
    simp only [M, projectedNames, Finset.mem_union, Finset.mem_map, Function.Embedding.trans_apply,
      Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hRM (o : TestName h) (ho : o ∈ R) : Sum.inl o ∈ M := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ho
    exact (hProjected _).mpr (.inl ⟨x,hx,rfl⟩)
  have hiM (b : Bool) : mark i b ∈ M := by
    cases b
    · exact (hProjected _).mpr (.inr (.inl rfl))
    · exact (hProjected _).mpr (.inr (.inr rfl))
  have hM (z : TreeName h) (hz : z ∈ M) : z ∈ U.labels := by
    rcases (hProjected z).mp hz with ⟨o,ho,rfl⟩ | rfl | rfl
    · exact hUmem _ (Finset.mem_map.mpr ⟨o,ho,rfl⟩)
    · exact hi false
    · exact hi true
  have haU : Sum.inl (movingName h false) ∈ U.labels := F.tree_eq.symm ▸ F.stem.mem_plug _ ha
  obtain ⟨A⟩ := Anchor.exists_of_mem hU hn haU
  let J (z : Spine.SideOutcome D.N F.stem) := H (fun o => F.stem.readSide z (.inl o))
  have hJ (z : Spine.ForkSample D.N F.stem F.children) : H (old (F.read D z)) = J z.2.1 := by
    apply hH
    exact fun o ho => F.read_side D hn (hSide o ho) z
  let C := ∑ w : TestName h → Configuration D.N, ‖H w‖
  have hHb (w) : ‖H w‖ ≤ C := Finset.single_le_sum (fun w _ => norm_nonneg (H w)) (Finset.mem_univ w)
  have hEarlier := earlier_fork_or_side F hU hn ha (hi false) (hi true) hq hqp
  have hPrice := earlier_pair_price A D ht hqp.le F ha hu hv hsep hEarlier H J hJ hHb (fun _ => hHb _)
  have hnS : F.stem.labels.Nodup := by
    have hn' := F.tree_eq ▸ hn
    rw [Spine.plug_labels] at hn'
    exact (Multiset.nodup_add.mp hn').1
  have hTrim := rawPrefixRead_trim D ht F.stem (F.order hU).1 (fun w => (H w)^2) R
    (fun w w' he => congrArg (fun x : ℝ => x^2) (hH w w' he)) hSide hnS keepObserved (fun _ _ => trivial)
  have hE : (∫ ω, (∫ side, (J side)^2 ∂F.stem.trialSideKernel D ω) *
        Energy.drawThermal D t.2 ω ∂Path.law D) = shortEnergy D t G := by
    rw [← draw_energy_eq D hN ht t G]
    apply integral_congr_ae
    filter_upwards [hTrim] with ω hω
    rw [hf] at hω
    change rawPrefixRead D F.stem (fun w => (H w)^2) ω * Energy.drawThermal D t.2 ω = _
    rw [hω]
    exact congrArg (· * Energy.drawThermal D t.2 ω) (side_average_rename D t (fun w => (G w)^2) ω)
  rw [hE] at hPrice
  have hsi : ¬U.shareLeaf (mark i false) (mark i true) := fun h =>
    (not_lt_of_ge hp.le) ((hq.symm.trans (U.sharedLevel_eq_one_of_share _ _ hn h)) ▸ hqp)
  have hRead (w : TreeName h → Configuration D.N) :
      markedFluctuation D i U w = pairRead D q (mark i false) (mark i true) w := by
    simp only [markedFluctuation, hsi, ite_false, hq]
    rfl
  rw [clippedProductMoment_eq D ht V I U hU]
  cases aug
  · have hj' := hj rfl
    have hsj : ¬U.shareLeaf (mark j false) (mark j true) := fun h =>
      (ne_of_lt hp) (hj'.symm.trans (U.sharedLevel_eq_one_of_share _ _ hn h))
    change |productMoment D ht H {i,j} U - mixedProjectedMoment D ht H t.2 (movingName h false) i M U| ≤ _
    have he := anchored_original_projection_error D ht H t.2 (movingName h false) i j hij
      M A.stem A.terminal A.mem ((A.stem.clockOrdered_plug 0 _).mp (A.tree_eq ▸ hU)).1
      (A.tree_eq ▸ hU) (A.tree_eq ▸ hn) R hH hRM (fun z hz => A.tree_eq ▸ hM z hz) hiM
    dsimp only at he
    rw [← A.tree_eq] at he
    rw [he]
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (.of_forall fun z => ?_)))) hPrice
    dsimp only
    rw [hRead]
    simp only [pairResidual, residualName, Bool.false_eq_true, ite_false, markedFluctuation, hsj, hj']
    rfl
  · change |productMoment D ht (augmentedMixedTest D H t.2 (augName h false) (augName h true)) {i} U -
      mixedProjectedMoment D ht H t.2 (movingName h false) i M U| ≤ _
    rw [productMoment_one_eq_observedCharge]
    have he := anchored_augmented_projection_error D ht H t.2 (movingName h false)
      (augName h false) (augName h true) i M A.stem A.terminal A.mem
      ((A.stem.clockOrdered_plug 0 _).mp (A.tree_eq ▸ hU)).1 (A.tree_eq ▸ hU) (A.tree_eq ▸ hn)
      R hH hRM (fun z hz => A.tree_eq ▸ hM z hz) hiM
    dsimp only at he
    rw [← A.tree_eq] at he
    rw [he]
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae (.of_forall fun z => ?_)))) hPrice
    dsimp only
    rw [hRead]
    rfl

private def prescribedPayoff (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (t : JointTimes h)
    (G : JointTest h D.N) (i j : ℕ) (aug : Bool) (r : Level) (U : CompactTree (TreeName h)) : ℝ :=
  let H := extendTest (D := D) G
  let V := if aug then augmentedMixedTest D H t.2 (augName h false) (augName h true) else H
  let I : Labels := if aug then {i} else {i,j}
  let a := movingName h false
  let b := movingName h true
  let M := projectedNames (inclusion h) (earlierNames h) i
  if shortClass t (U.sharedLevel (mark i false) (mark i true)) = .prescribed then
    clockGateProduct (hardClockGate (if aug then r else t.2)) (mixedSplitGates i j) U *
      (mixedRowCharge D ht V a b i j I U - mixedProjectedCharge D ht H t.2 a b i j M U)
  else 0

private theorem prescribed_index {h : ℕ} (t : JointTimes h) (q : Level)
    (hq : shortClass t q = .prescribed) : ∃ k, t.1 k = q := by
  by_cases hEq : q = t.2
  · simp [shortClass, hEq] at hq
  · by_cases hm : q ∈ List.ofFn t.1
    · exact List.mem_ofFn.mp hm
    · by_cases hl : q < t.2 <;> simp [shortClass, hEq, hm, hl] at hq

private theorem domain_interior {D : Trial} {h : ℕ} (t : JointTimes h)
    (ht : t ∈ jointDomain D h (· ≤ ·)) : t.2 < 1 :=
  (ht.2 t.2 (by simp)).1.2

private theorem norm_payoff_le (D : Trial) (ht : 0 < D.ρ) (hN : 2 ≤ D.N)
    {h : ℕ} (t : JointTimes h) (hp : t.2 < 1) (htimes : ∀ k, t.1 k < t.2)
    (G : JointTest h D.N) (hG : shortTieIgnores D G) (i j : ℕ) (hij : i ≠ j)
    (aug : Bool) (r : Level) (hr : aug = true → t.2 < r) (U : CompactTree (TreeName h))
    (ho : Deletion.Ordered 0 U)
    (htr : U.trimKeep keepObserved = (initialTree t aug r).trimKeep keepObserved)
    (hWin : U.windowForks {t.2} = (initialTree t aug r).windowForks {t.2})
    (hL : U.labels = (↑(marks (O := TestName h) i ++ marks (O := TestName h) j) : Multiset (TreeName h)) +
       (initialTree t aug r).labels) :
    ‖prescribedPayoff D ht t G i j aug r U‖ ≤
      6 * √(shortEnergy D t G) * (∑ k, √(physicalThermalSquare D (t.1 k))) := by
  let q := U.sharedLevel (mark i false) (mark i true)
  let z := if aug then r else t.2
  let gate := clockGateProduct (hardClockGate z) (mixedSplitGates i j) U
  by_cases hc : shortClass t q = .prescribed
  · simp only [prescribedPayoff, ← show q = U.sharedLevel (mark i false) (mark i true) from rfl,
      ite_eq_left hc]
    by_cases hg : gate = 0
    · change ‖gate * _‖ ≤ _
      rw [hg, zero_mul, norm_zero]
      positivity
    have hGn : clockGateFactor (hardClockGate z) (mark i false,mark i true,false) U *
        (clockGateFactor (hardClockGate z) (mark j false,mark j true,true) U * 1) ≠ 0 := hg
    have hjGate := (hardClockGate_nonzero z (mark j false) (mark j true) U
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGn).2).1).2
    have hj (he : aug = false) : U.sharedLevel (mark j false) (mark j true) = t.2 := by
      simpa [z, he] using hjGate
    obtain ⟨k,hk⟩ := prescribed_index t q hc
    have hqp : q < t.2 := hk ▸ htimes k
    have hn : U.labels.Nodup := hL.symm ▸ inserted_nodup t aug r i j hij
    have hU : U.forward 0 := Sites.forward 0 U ho
    have hiMem (b : Bool) : mark i b ∈ U.labels := by
      rw [hL, Multiset.mem_add, Multiset.mem_coe]
      exact .inl (List.mem_append_left _ (by cases b <;> simp [marks]))
    have hjMem (b : Bool) : mark j b ∈ U.labels := by
      rw [hL, Multiset.mem_add, Multiset.mem_coe]
      exact .inl (List.mem_append_right _ (by cases b <;> simp [marks]))
    obtain ⟨F,hS,hP,hStem,hChildren⟩ := recover_fork t.2 U keepObserved
      (hWin.trans (initial_window_eq t htimes aug r hr)) (pastStem t) (initialChildren aug r)
      (comb_excludes _ _ (earlier_clock_ne t htimes)) (htr.trans (initial_keep t aug r))
    have hFilter := F.children.trimKeep_labels keepObserved
    rw [hChildren] at hFilter
    have hChild (x : TreeName h) (hx : x ∈ forestLabels (initialChildren aug r)) :
        x ∈ forestLabels F.children := (Multiset.mem_filter.mp (hFilter ▸ hx)).1
    have ha : Sum.inl (movingName h false) ∈ forestLabels F.children := by
      apply hChild
      rw [current_labels, Multiset.mem_coe]
      simp [currentNames]
    have hPair : residualName (h := h) aug j false ∈ forestLabels F.children ∧
        residualName (h := h) aug j true ∈ forestLabels F.children ∧
        separatedAtFork (residualName aug j false) (residualName aug j true) F.children := by
      cases he : aug
      · simpa only [he, residualName, Bool.false_eq_true, ite_false] using
          active_pair F hp hn hS hP (hjMem false) (hjMem true) (hj he)
      · rw [he] at hChildren
        have hm (b : Bool) : Sum.inl (augName h b) ∈ forestLabels (initialChildren aug r) := by
          rw [he, current_labels, Multiset.mem_coe]
          cases b <;> simp [currentNames]
        simp only [residualName, ↓reduceIte]
        refine ⟨hChild _ (hm false), hChild _ (hm true), ?_⟩
        apply (separated_trim (X := TreeName h) (Sum.inl (augName h false)) (Sum.inl (augName h true))
          keepObserved (by trivial) (by trivial) F.children).mp
        rw [hChildren]
        simp [initialChildren, separatedAtFork, scalarPairTree, twig, labels, forestLabels, augName,
          movingName, jointInclusion]
    have hPrice := charge_price D ht hN t G hG hp i j hij aug U hU hn F hStem ha hiMem rfl hqp
      hPair.1 hPair.2.1 hPair.2.2 hj
    rw [mixedRowCharge, mixedProjectedCharge, ← mul_sub, norm_mul, norm_mul, Real.norm_eq_abs
      (_ - _)]
    have hgB := norm_clockGateProduct_le_one (hardClockGate_range z) (mixedSplitGates i j) U
    have hsB := projectedScalarFactor_bound D (movingName h false) (movingName h true) i j U
    have hsum : √(physicalThermalSquare D q) ≤ ∑ k, √(physicalThermalSquare D (t.1 k)) := by
      rw [← hk]
      exact Finset.single_le_sum (fun m _ => Real.sqrt_nonneg (physicalThermalSquare D (t.1 m))) (Finset.mem_univ k)
    calc
      _ ≤ 1 * (6 * (√(shortEnergy D t G) * √(physicalThermalSquare D q))) :=
        mul_le_mul hgB (mul_le_mul hsB hPrice (abs_nonneg _) (by norm_num))
          (by positivity) (by norm_num)
      _ = 6 * √(shortEnergy D t G) * √(physicalThermalSquare D q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  · simp only [prescribedPayoff, ← show q = U.sharedLevel (mark i false) (mark i true) from rfl,
      ite_eq_right hc, norm_zero]
    positivity

private theorem ofFree_bound_one (D : Trial) :
    (CompactWeights.ofFree D.s (freeMeasure D)).Bounded 1 1 := by
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hm : D.s + (freeMeasure D).real univ = 1 := Sites.freeMass D
  have h := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  rw [Real.norm_of_nonneg D.floorRange.1.le, hm] at h
  exact ⟨h.b_nonneg, zero_le_one, h.left, h.right, h.free.trans (by linarith [D.floorRange.1])⟩

private theorem run_envelope_bound (C M : ℝ) (hC : 0 ≤ C) (k m : ℕ)
    (hm : (m:ℝ) + 2*(k:ℝ) ≤ M) :
    compactRunEnvelope 3 C k m ≤ (3*M^2)^k*C := by
  induction k generalizing m with
  | zero => simp [compactRunEnvelope]
  | succ k ih =>
    have hm' : ((m+2:ℕ):ℝ) + 2*(k:ℝ) ≤ M := by push_cast at hm ⊢; linarith
    have hle : (m:ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) (k+1)]
    rw [compactRunEnvelope, pow_succ' (3*M^2) k]
    calc
      _ ≤ (3*M^2) * ((3*M^2)^k*C) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2) (by norm_num))
        (ih _ hm') (compactRunEnvelope_nonneg (by norm_num) hC _ _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm

private theorem uniform_envelope (h m : ℕ) (hm : m ≤ 3*h+6) (S A : ℝ)
    (hS : 0 ≤ S) (hA : 0 ≤ A) :
    compactRunEnvelope 3 (6*S*A) 4 m ≤ (2:ℝ)^(64*(h+1)^2)*S*A := by
  have hPow (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm' : (m:ℝ) + 2*((4:ℕ):ℝ) ≤ (2:ℝ)^(h+4) := by
    have hmc : (m:ℝ) ≤ 3*(h:ℝ)+6 := by exact_mod_cast hm
    rw [pow_add]
    norm_num
    linarith [hPow h, Nat.cast_nonneg (α := ℝ) h]
  have he : (((2:ℝ)^(h+4))^2)^4 = (2:ℝ)^(8*(h+4)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  have hexp : 8*(h+4)+9 ≤ 64*(h+1)^2 := by
    have h₁ : 8*(h+4)+9 ≤ 64*(h+1) := by omega
    have h₂ : h+1 ≤ (h+1)^2 := by nlinarith
    exact h₁.trans (Nat.mul_le_mul_left _ h₂)
  calc
    _ ≤ (3*((2:ℝ)^(h+4))^2)^4 * (6*S*A) :=
      run_envelope_bound _ _ (by positivity) 4 m hm'
    _ = (486*(2:ℝ)^(8*(h+4)))*S*A := by rw [mul_pow, he]; norm_num; ring
    _ ≤ (2:ℝ)^(8*(h+4)+9)*S*A := by
      rw [pow_add]
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS) hA
      exact (mul_le_mul_of_nonneg_right (show (486:ℝ) ≤ 2^9 by norm_num)
        (pow_nonneg (by norm_num) _)).trans_eq (mul_comm _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hexp) hS) hA

private theorem replacement_price {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) {h : ℕ} (t : JointTimes h) (ht : t ∈ jointDomain x.D h (· ≤ ·))
    (htimes : ∀ k, t.1 k < t.2) (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G)
    (i j : ℕ) (hij : i ≠ j) (aug : Bool) (r : Level) (hr : t.2 ≤ r) (hr' : aug = true → t.2 < r) :
    |shortReplacement f t G i j aug .prescribed (if aug then r else t.2)| ≤
      (2:ℝ)^(64*(h+1)^2) * √(shortEnergy x.D t G) * (∑ k, √(physicalThermalSquare x.D (t.1 k))) := by
  let D := x.D
  let T := initialTree t aug r
  let l : List (TreeName h) := marks i ++ marks j
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let S := √(shortEnergy D t G)
  let A := ∑ k, √(physicalThermalSquare D (t.1 k))
  have hν := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  have hN : 2 ≤ D.N := by
    have hm := f.hm
    change 2 ≤ x.D.N
    rw [f.size]
    omega
  have hl : ∀ a ∈ l, ¬keepObserved a := by
    intro a ha
    simp only [l, marks, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> exact id
  have he : shortReplacement f t G i j aug .prescribed (if aug then r else t.2) =
      T.run w 0 l (prescribedPayoff D f.ht.1 t G i j aug r) := by
    rw [show T = initialTree t aug r from rfl, initial_eq]
    rfl
  rw [he, ← Real.norm_eq_abs]
  have hb := run_price w (ofFree_bound_one D) t.2 (hν t.2) l T (initial_order t ht aug r hr)
    keepObserved hl (prescribedPayoff D f.ht.1 t G i j aug r) (6*S*A)
    (by dsimp only [S, A]; positivity)
    (norm_payoff_le D f.ht.1 hN t (domain_interior t ht) htimes G hG i j hij aug r hr')
  exact hb.trans (uniform_envelope h T.size (initial_size t aug r) S A (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))

public theorem ShortOldArm : SKSharp.ShortOldArmStatement := by
  intro hLimit β hβ
  refine ⟨64, ?_⟩
  intro s n x f hβD h t ht htimes G hG L hL hPath i hi j hj hij aug
  change |shortResidual f t G i j aug .prescribed| ≤
    (2:ℝ)^(64*(h+1)^2) * √(shortEnergy x.D t G) * (∑ k, √(physicalThermalSquare x.D (t.1 k)))
  cases aug
  · simpa only [shortResidual, Bool.false_eq_true, ite_false] using
      (replacement_price f t ht htimes G hG i j hij false t.2 le_rfl (fun h => nomatch h))
  · have hp := domain_interior t ht
    let _ : (𝓝[>] t.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,hp⟩
    apply le_of_tendsto ((hLimit f h t ht htimes G hG i hi j hj hij .prescribed).abs)
    filter_upwards [Ioo_mem_nhdsGT hp] with r hr
    exact replacement_price f t ht htimes G hG i j hij true r hr.1.le (fun _ => hr.1)

end
end SKSharp.Short.Proofs
