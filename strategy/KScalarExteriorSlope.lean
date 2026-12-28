module
public import KScalarAnchoredExterior
public import KSpineShapePlug

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Heat SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem anchoredExteriorCovariance_bdd {β B₀ : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B₀^2)
    (hR : JetCaps β R) (hR₀ : ∀ n,0≤R n) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) (q : ℝ) :
    ‖anchoredExteriorCovariance β μ A B t inside S q‖≤exteriorPayoffCap B₀ R+jetPrice R gradientSquare := by
  unfold anchoredExteriorCovariance
  apply (norm_sub_le _ _).trans
  refine add_le_add (scalarSpineLift_bound β μ _ _ _ (fun v => exteriorJointPayoff_bound hB hR hR₀ μ t inside q v) _) ?_
  rw [norm_mul]
  have hK := scalarSpineLift_bound β μ B 0 S (exteriorMassPayoff_bound β μ t inside) 0
  have hΓ := hR.conditional μ gradientSquare 0 (kernelLevel q) 0
  rw [scalarRoot_gradientSquare β hβ μ] at hΓ
  exact (mul_le_of_le_one_right (norm_nonneg _) hK).trans hΓ

theorem anchoredExteriorSlope_bdd {β B₀ : ℝ} {R : ℕ → ℝ} (hB : β^2≤B₀^2)
    (hR : JetCaps β R) (hR₀ : ∀ n,0≤R n) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) (q : ℝ) :
    ‖anchoredExteriorSlope β μ A B t inside S q‖≤exteriorRateCap B₀ R+B₀^2*jetPrice R hessianSquare := by
  unfold anchoredExteriorSlope
  refine (norm_sub_le _ _).trans (add_le_add
    (scalarSpineLift_bound β μ _ _ _ (fun v => exteriorJointRate_bound hB hR hR₀ μ t inside q v) _) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (scalarSpineLift_bound β μ B 0 S (exteriorMassPayoff_bound β μ t inside) 0)).trans
    (squareEndRate_bound hB hR μ 0 (kernelLevel q) 0)

set_option maxHeartbeats 1400000 in
theorem anchoredExteriorSlope_lip {β B₀ : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B₀^2)
    (hR : JetCaps β R) (hR₀ : ∀ n,0≤R n) (μ : Paper.ParisiMeasure)
    (A B : X → Bool) (t : ClockLevel) (inside : Bool) (S : Spine X) (q u : ClockLevel) (htq : t≤q) (hqu : q≤u) :
    ‖anchoredExteriorSlope β μ A B t inside S u-anchoredExteriorSlope β μ A B t inside S q‖≤
      exteriorCovarianceRate B₀ R*((u:ℝ)-q) := by
  let G (v : ClockLevel) := exteriorJointRate β μ t inside v
  let H := scalarSpineLift β μ B 0 S (exteriorMassPayoff β μ t inside) 0
  let C := B₀^4*(jetPrice R (polynomialSpatialDerivative (momentDrift0 hessianSquare))*Real.exp (B₀^2)+
    jetPrice R (polynomialSpatialDerivative (momentDrift1 hessianSquare))*Real.exp (B₀^2))
  let D := B₀^2*jetRate B₀ R hessianSquare
  have hC : 0≤C := by
    dsimp only [C]
    positivity [jetPrice_nonneg (polynomialSpatialDerivative (momentDrift0 hessianSquare)) hR₀,
      jetPrice_nonneg (polynomialSpatialDerivative (momentDrift1 hessianSquare)) hR₀]
  have hD : 0≤D := mul_nonneg (sq_nonneg _) (jetRate_nonneg hessianSquare B₀ hR₀)
  have hδ : 0≤(u:ℝ)-q := sub_nonneg.mpr hqu
  have hRate (v : ℝ) : ‖G u v-G q v‖≤(C+D)*((u:ℝ)-q) := by
    have h₁ := squareEndRate_end_lip hβ hB hR μ t q u htq hqu v
    have h₂ := squareFieldEndRate_end_lip hβ hB hR μ t q u htq hqu v
    cases inside
    · simpa only [G,exteriorJointRate,Bool.false_eq_true,ite_false,kernelLevel_coe] using
        h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hδ)
    · have he : G u v-G q v=
          (squareFieldEndRate β μ t u v-squareFieldEndRate β μ t q v)+
            signedContinuationMass β μ t v*(squareEndRate β μ t u v-squareEndRate β μ t q v) := by
        simp only [G,exteriorJointRate,ite_true,kernelLevel_coe]
        ring
      rw [he]
      have hb : ‖signedContinuationMass β μ t v*(squareEndRate β μ t u v-squareEndRate β μ t q v)‖ ≤
          D*((u:ℝ)-q) := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (signedContinuationMass_bound β μ t v)).trans h₁
      exact ((norm_add_le _ _).trans (add_le_add h₂ hb)).trans_eq (by ring)
  have hG (v : ClockLevel) : Continuous (G v) := by
    have ha : Continuous (fun y : ℝ => ((v:ℝ),y)) := continuous_const.prodMk continuous_id
    simpa only [G,Function.comp_def,Function.uncurry] using (continuous_exteriorJointRate β hβ μ t inside).comp ha
  have hGb (v : ClockLevel) (y : ℝ) : ‖G v y‖≤exteriorRateCap B₀ R :=
    exteriorJointRate_bound hB hR hR₀ μ t inside v y
  have hLift := scalarSpineLift_sub_bound β μ (fun z => A z || B z) 0 S (hG u) (hG q)
    (hGb u) (hGb q) hRate 0
  have hH : ‖H‖≤1 := scalarSpineLift_bound β μ B 0 S (exteriorMassPayoff_bound β μ t inside) 0
  have hRoot : ‖(squareEndRate β μ 0 u 0-squareEndRate β μ 0 q 0)*H‖≤D*((u:ℝ)-q) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hH).trans
      (squareEndRate_end_lip hβ hB hR μ 0 q u q.property.1 hqu 0)
  have he : anchoredExteriorSlope β μ A B t inside S u-anchoredExteriorSlope β μ A B t inside S q =
      (scalarSpineLift β μ (fun z => A z || B z) 0 S (G u) 0-
        scalarSpineLift β μ (fun z => A z || B z) 0 S (G q) 0)-
          (squareEndRate β μ 0 u 0-squareEndRate β μ 0 q 0)*H := by
    simp only [anchoredExteriorSlope,kernelLevel_coe,G,H]
    unfold exteriorJointRate
    simp only [kernelLevel_coe]
    ring
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add hLift hRoot)).trans_eq
    (by dsimp only [exteriorCovarianceRate,C,D]; ring)

end
end SKSharp.Scalar
