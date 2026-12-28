module
public import HeatChartFactor
public import HeatNativeSidePair

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Path SKSharp.Thermal

variable {X : Type} (D : Trial)

abbrev SidePairRead (S : Spine X) (x y : X) (H : PairSpin D → ℝ) (s : SideOutcome D.N S) : ℝ :=
  H (S.readSide s x,S.readSide s y)

private theorem sideRight_x {n : ℕ} (q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork q .nil .hole (two x y))) :
    (Spine.fork q .nil .hole (two x y)).readSide s x = s.2.1.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy]
  · exact Or.inr (Or.inl (Or.inl ⟨mem_cons_self ..,rfl⟩))

private theorem sideRight_y {n : ℕ} (q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork q .nil .hole (two x y))) :
    (Spine.fork q .nil .hole (two x y)).readSide s y = s.2.1.2.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy.symm]
  · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩)))

private theorem sideLeft_x {n : ℕ} (q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork q (two x y) .hole .nil)) :
    (Spine.fork q (two x y) .hole .nil).readSide s x = s.1.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy]
  · exact Or.inl (Or.inl ⟨mem_cons_self ..,rfl⟩)

private theorem sideLeft_y {n : ℕ} (q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork q (two x y) .hole .nil)) :
    (Spine.fork q (two x y) .hole .nil).readSide s y = s.1.2.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy.symm]
  · exact Or.inl (Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩))

private theorem sideLater_x {n : ℕ} (p q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork p (.cons (.fork q (two x y)) .nil) .hole .nil)) :
    (Spine.fork p (.cons (.fork q (two x y)) .nil) .hole .nil).readSide s x = s.1.1.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy]
  · exact Or.inl (Or.inl (Or.inl ⟨mem_cons_self ..,rfl⟩))

private theorem sideLater_y {n : ℕ} (p q : ClockLevel) {x y : X} (hxy : x≠y)
    (s : SideOutcome n (.fork p (.cons (.fork q (two x y)) .nil) .hole .nil)) :
    (Spine.fork p (.cons (.fork q (two x y)) .nil) .hole .nil).readSide s y = s.1.1.2.1 := by
  apply readName_of_occurs
  · simp [sideShape,shapeLabels,forestShapeLabels,forestShapeOf,shapeOf,two,CompactTree.twig,hxy.symm]
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩)))

abbrev nativeTwoForest (hρ : 0<D.ρ) (q : Level) {x y : X} :
    Kernel (AnisotropicObservationState D.N) (ForestOutcome (Configuration D.N) (forestShapeOf (two x y)).1) :=
  forestKernel (trialCompleted D hρ) D.profile.val q (forestShapeOf (two x y)).1 (forestShapeOf (two x y)).2

theorem nativeTwoForest_read (hρ : 0<D.ρ) (q : Level) (x y : X) (H : PairSpin D → ℝ) (z : AnisotropicObservationState D.N) :
    (∫ b, H (b.1,b.2.1) ∂nativeTwoForest D hρ q (x := x) (y := y) z) =
      nativePairRead D hρ q H z := by
  let K := nativeTerminal D hρ q
  let U : Kernel (AnisotropicObservationState D.N) Unit := Kernel.const _ (Measure.dirac ())
  change (∫ b, H (b.1,b.2.1) ∂(K ×ₖ (K ×ₖ U)) z) = _
  simp only [Kernel.prod_apply,nativePairRead]
  rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [integral_prod _ Integrable.of_finite]
  simp [K]

set_option backward.isDefEq.respectTransparency false in
theorem sideRight_pairRead (hρ : 0<D.ρ) (q : Level) {x y : X} (hxy : x≠y)
    (H : PairSpin D → ℝ) (z : AnisotropicDisorderBrownianSample D.N) :
    let S : Spine X := .fork q .nil .hole (two x y)
    (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) =
      nativePairRead D hρ q H (anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q z) := by
  let S := Spine.fork q .nil .hole (two x y)
  let K := nativeTwoForest D hρ q (x := x) (y := y)
  let ζ := anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q
  let U : Kernel (AnisotropicDisorderBrownianSample D.N) Unit := Kernel.const _ (Measure.dirac ())
  let J := K.comap ζ (measurable_anisotropicNativeObservation _ _ _)
  let _ : MeasurableSingletonClass (ForestOutcome (Configuration D.N) (forestShapeOf (two x y)).1) :=
    forestOutcomeSingleton (forestShapeOf (two x y)).1
  let _ : IsMarkovKernel K := forestKernel_markov _ _ _ _ _
  have hRead : (fun b : SideOutcome D.N S => SidePairRead D S x y H b) =
      (fun b => H (b.2.1.1,b.2.1.2.1)) := by
    funext b
    exact congrArg₂ (fun v w => H (v,w)) (sideRight_x q hxy b) (sideRight_y q hxy b)
  change (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) = _
  rw [hRead]
  change (∫ b, H (b.2.1.1,b.2.1.2.1) ∂(U ×ₖ (J ×ₖ U)) z) = _
  rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply,Kernel.comap_apply,
    integral_prod _ Integrable.of_finite,integral_dirac,integral_prod _ Integrable.of_finite]
  simp only [integral_dirac]
  exact nativeTwoForest_read D hρ q x y H (ζ z)

set_option backward.isDefEq.respectTransparency false in
theorem sideLeft_pairRead (hρ : 0<D.ρ) (q : Level) {x y : X} (hxy : x≠y)
    (H : PairSpin D → ℝ) (z : AnisotropicDisorderBrownianSample D.N) :
    let S : Spine X := .fork q (two x y) .hole .nil
    (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) =
      nativePairRead D hρ q H (anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q z) := by
  let S := Spine.fork q (two x y) .hole .nil
  let K := nativeTwoForest D hρ q (x := x) (y := y)
  let ζ := anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q
  let U : Kernel (AnisotropicDisorderBrownianSample D.N) Unit := Kernel.const _ (Measure.dirac ())
  let J := K.comap ζ (measurable_anisotropicNativeObservation _ _ _)
  let _ : MeasurableSingletonClass (ForestOutcome (Configuration D.N) (forestShapeOf (two x y)).1) :=
    forestOutcomeSingleton (forestShapeOf (two x y)).1
  let _ : IsMarkovKernel K := forestKernel_markov _ _ _ _ _
  have hRead : (fun b : SideOutcome D.N S => SidePairRead D S x y H b) = (fun b => H (b.1.1,b.1.2.1)) := by
    funext b
    exact congrArg₂ (fun v w => H (v,w)) (sideLeft_x q hxy b) (sideLeft_y q hxy b)
  change (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) = _
  rw [hRead]
  change (∫ b, H (b.1.1,b.1.2.1) ∂(J ×ₖ (U ×ₖ U)) z) = _
  rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.const_apply,Kernel.comap_apply,
    integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  exact nativeTwoForest_read D hρ q x y H (ζ z)

set_option backward.isDefEq.respectTransparency false in
theorem sideLater_pairRead (hρ : 0<D.ρ) (p q : Level) {x y : X} (hxy : x≠y)
    (H : PairSpin D → ℝ) (z : AnisotropicDisorderBrownianSample D.N) :
    let S : Spine X := .fork p (.cons (.fork q (two x y)) .nil) .hole .nil
    (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) =
      nativePairFuture D hρ p q H (anisotropicNativeObservation (trialCompleted D hρ) D.profile.val p z) := by
  let S : Spine X := .fork p (.cons (.fork q (two x y)) .nil) .hole .nil
  let K := nativeTwoForest D hρ q (x := x) (y := y)
  let ζ := anisotropicNativeObservation (trialCompleted D hρ) D.profile.val p
  let U : Kernel (AnisotropicObservationState D.N) Unit := Kernel.const _ (Measure.dirac ())
  let V : Kernel (AnisotropicDisorderBrownianSample D.N) Unit := Kernel.const _ (Measure.dirac ())
  let J := (((K ∘ₖ nativeAdvance D hρ p q) ×ₖ U)).comap ζ (measurable_anisotropicNativeObservation _ _ _)
  let _ : MeasurableSingletonClass (ForestOutcome (Configuration D.N) (forestShapeOf (two x y)).1) :=
    forestOutcomeSingleton (forestShapeOf (two x y)).1
  let _ : IsMarkovKernel K := forestKernel_markov _ _ _ _ _
  have hRead : (fun b : SideOutcome D.N S => SidePairRead D S x y H b) = (fun b => H (b.1.1.1,b.1.1.2.1)) := by
    funext b
    exact congrArg₂ (fun v w => H (v,w)) (sideLater_x p q hxy b) (sideLater_y p q hxy b)
  change (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z) = _
  rw [hRead]
  change (∫ b, H (b.1.1.1,b.1.1.2.1) ∂(J ×ₖ (V ×ₖ V)) z) = _
  rw [Kernel.prod_apply,Kernel.comap_apply,Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [Kernel.integral_comp Integrable.of_finite]
  unfold nativePairFuture
  exact integral_congr_ae (.of_forall fun w => nativeTwoForest_read D hρ q x y H w)

def projectedSidePair (p q : Level) (H : PairSpin D → ℝ) (ω : Point D) : ℝ :=
  if p<q then (law D)[pathPairRead D q H | past D p] ω else pathPairRead D q H ω

theorem chartSidePair_projection (hN : 2≤D.N) (hρ : 0<D.ρ) (p q : Level) {x y : X} (hxy : x≠y)
    (H : PairSpin D → ℝ) :
    let S := side x y p q
    ∀ᵐ z ∂trialNativeLaw D hρ,
      (∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z.1) =
        projectedSidePair D p q H (standardSKMarkedCompression z) := by
  let J (S : Spine X) (z : AnisotropicDisorderBrownianSample D.N) :=
    ∫ b, SidePairRead D S x y H b ∂S.sideKernel (trialCompleted D hρ) D.profile.val z
  change ∀ᵐ z ∂trialNativeLaw D hρ, J (side x y p q) z.1 = projectedSidePair D p q H (standardSKMarkedCompression z)
  rcases lt_trichotomy q p with h|h|h
  · unfold side projectedSidePair
    simp only [ite_eq_left h,ite_eq_right h.not_gt]
    filter_upwards [nativePairRead_path_ae D hρ q H] with z hz
    exact (sideRight_pairRead D hρ q hxy H z.1).trans hz
  · subst q
    unfold side projectedSidePair
    simp only [lt_irrefl,ite_false]
    filter_upwards [nativePairRead_path_ae D hρ p H] with z hz
    exact (sideLeft_pairRead D hρ p hxy H z.1).trans hz
  · unfold side projectedSidePair
    simp only [ite_eq_right h.not_gt,ite_eq_left h]
    filter_upwards [nativePairFuture_projection D hN hρ h.le H] with z hz
    exact (sideLater_pairRead D hρ p q hxy H z.1).trans hz

end
end SKSharp.Heat.Spine
