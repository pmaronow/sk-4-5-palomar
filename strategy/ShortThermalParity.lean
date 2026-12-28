module
public import KFlowLipschitz
public import KTransition
public import FRSB.WienerReflection
public import FRSB.ConstantMassParity

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped NNReal

namespace SKSharp.Scalar
noncomputable section

theorem scalarPhysicalRestartEndpoint_reflect (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    (x : ℝ) (W : C(Paper.Overlap, ℝ)) :
    parisiPhysicalRestartEndpoint β μ a b hab (-x,-W) =
      -parisiPhysicalRestartEndpoint β μ a b hab (x,W) := by
  let d := (b:ℝ)-a
  let X := scalarRestartFlow β μ a a.property.1 x W
  let Y := scalarRestartFlow β μ a a.property.1 (-x) (-W)
  let G := parisiRestartGradient β μ a
  let Q := parisiRestartMeasure μ a a.property.1
  have hd0 : 0 ≤ d := sub_nonneg.mpr hab
  have hd1 : d ≤ 1 := by unfold d; linarith only [a.property.1,b.property.2]
  have hN (s : ℝ) : parisiNoiseExtension zero_le_one (-W) s =
      -parisiNoiseExtension zero_le_one W s := by
    simp [parisiNoiseExtension]
  have hG (s z : ℝ) (hs : s ∈ Icc (0 : ℝ) d) : G s (-z) = -G s z :=
    parisiGradient_odd β hβ μ _ _ ⟨add_nonneg a.property.1 hs.1,
      by have hb := b.property.2; unfold d at hs; linarith [hs.2]⟩
  let noise := parisiNoiseExtension zero_le_one (-W)
  have hEq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) d) :
      -X s = -x+β*noise s+∫ r in (0:ℝ)..s, β^2*parisiCDF Q r*G r (-X r) := by
    have hX := scalarRestartFlow_equation β μ a a.property.1 x W s ⟨hs.1,hs.2.trans hd1⟩
    have hI :
        (∫ r in (0:ℝ)..s, β^2*parisiCDF Q r*G r (-X r)) =
          -(∫ r in (0:ℝ)..s, β^2*parisiCDF Q r*G r (X r)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hs.1] at hr
      change β^2*parisiCDF Q r*G r (-X r) = -(β^2*parisiCDF Q r*G r (X r))
      rw [hG r (X r) ⟨hr.1,hr.2.trans hs.2⟩, mul_neg]
    rw [hI, show noise s = -parisiNoiseExtension zero_le_one W s from hN s]
    change X s = x+β*parisiNoiseExtension zero_le_one W s+
      (∫ r in (0:ℝ)..s, β^2*parisiCDF Q r*G r (X r)) at hX
    rw [hX]
    ring
  have h := parisiStateReal_unique β (-x) Q G (continuous_parisiRestartGradient β μ a)
    (norm_parisiRestartGradient_le_one β μ a) (lipschitzWith_parisiRestartGradient β μ a)
    d hd0 noise (continuous_parisiNoiseExtension zero_le_one (-W)) (fun s => -X s)
    ((continuous_scalarRestartFlow β μ a a.property.1 x W).neg) hEq
  have h' := parisiStateReal_unique β (-x) Q G (continuous_parisiRestartGradient β μ a)
    (norm_parisiRestartGradient_le_one β μ a) (lipschitzWith_parisiRestartGradient β μ a)
    d hd0 noise (continuous_parisiNoiseExtension zero_le_one (-W)) Y
    (continuous_scalarRestartFlow β μ a a.property.1 (-x) (-W)) (by
      intro s hs
      exact scalarRestartFlow_equation β μ a a.property.1 (-x) (-W) s ⟨hs.1,hs.2.trans hd1⟩)
  rw [scalarPhysicalRestartEndpoint_eq_flow, scalarPhysicalRestartEndpoint_eq_flow]
  exact (h' ⟨hd0,le_rfl⟩).trans (h ⟨hd0,le_rfl⟩).symm

theorem scalarTransition_reflection (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    {F : ℝ → ℝ} (hF : Measurable F) (x : ℝ) :
    scalarTransitionExpectation β μ a b hab F (-x) =
      scalarTransitionExpectation β μ a b hab (fun z => F (-z)) x := by
  let E (W : C(Paper.Overlap,ℝ)) := F (parisiPhysicalRestartEndpoint β μ a b hab (-x,W))
  have hE : Measurable E := hF.comp
    ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id))
  calc
    _ = ∫ W, E W ∂canonicalWienerMeasure := rfl
    _ = ∫ W, E W ∂canonicalWienerMeasure.map (fun W : C(Paper.Overlap,ℝ) => -W) := by
      rw [canonicalWienerMeasure_reflection]
    _ = ∫ W, E (-W) ∂canonicalWienerMeasure :=
      integral_map continuous_neg.measurable.aemeasurable hE.aestronglyMeasurable
    _ = _ := by
      unfold scalarTransitionExpectation
      apply integral_congr_ae
      filter_upwards with W
      unfold E
      rw [scalarPhysicalRestartEndpoint_reflect β hβ μ a b hab]

theorem scalarTransition_odd (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    {F : ℝ → ℝ} (hm : Measurable F) (hF : Function.Odd F) :
    Function.Odd (scalarTransitionExpectation β μ a b hab F) := by
  intro x
  rw [scalarTransition_reflection β hβ μ a b hab hm]
  unfold scalarTransitionExpectation
  have he (z : ℝ) : F (-z) = -F z := hF z
  simp_rw [he]
  rw [integral_neg]

theorem scalarTransition_even (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    {F : ℝ → ℝ} (hm : Measurable F) (hF : Function.Even F) :
    Function.Even (scalarTransitionExpectation β μ a b hab F) := by
  intro x
  rw [scalarTransition_reflection β hβ μ a b hab hm, show (fun z => F (-z)) = F from funext hF]

theorem scalarTransition_lipschitz (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {C : ℝ}
    (hb : ∀ y, ‖F y‖ ≤ C) :
    LipschitzWith (L*(Real.exp (β^2)).toNNReal)
      (scalarTransitionExpectation β μ a b hab F) := by
  have ht : (b:ℝ)-a ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hab,by linarith only [b.property.2,a.property.1]⟩
  let G (x : ℝ) (W : C(Paper.Overlap,ℝ)) := F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))
  have hI (x : ℝ) : Integrable (G x) canonicalWienerMeasure :=
    Integrable.of_bound (hF.continuous.measurable.comp
      ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable C
      (.of_forall fun W => hb (parisiPhysicalRestartEndpoint β μ a b hab (x,W)))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (∫ W, G x W ∂canonicalWienerMeasure) (∫ W, G y W ∂canonicalWienerMeasure) ≤ _
  rw [dist_eq_norm, ← integral_sub (hI x) (hI y)]
  have hBound (W : C(Paper.Overlap,ℝ)) : ‖G x W - G y W‖ ≤
      ((L*(Real.exp (β^2)).toNNReal : ℝ≥0) : ℝ) * dist x y := by
    have hG := hF.comp (scalarRestartFlow_initial_lip β hβ μ a a.property.1 W ht)
    rw [show G x W = F (scalarRestartFlow β μ a a.property.1 x W ((b:ℝ)-a)) from
      congrArg F (scalarPhysicalRestartEndpoint_eq_flow β μ a b hab x W),
      show G y W = F (scalarRestartFlow β μ a a.property.1 y W ((b:ℝ)-a)) from
        congrArg F (scalarPhysicalRestartEndpoint_eq_flow β μ a b hab y W), ← dist_eq_norm]
    exact hG.dist_le_mul x y
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall hBound)

end
end SKSharp.Scalar
