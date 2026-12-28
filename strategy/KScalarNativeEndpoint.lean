module
public import KScalarNativeTree
public import HeatNativeScalar

@[expose] public section

open MeasureTheory QuantitativeFollowup QuantitativePaper Paper SKUpper
open SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarRestartSpinModel_coupling_zero (β : ℝ) (hβ : 0 < β)
    (e : AnisotropicCouplingIndex 1) : (scalarRestartSpinModel β hβ).coupling e = 0 := by
  change (followupCavitySpinModel 0 β 1 hβ (by norm_num) 0 (by simp)).coupling e = 0
  have e₀ : e.val.1 = e.val.2 := Subsingleton.elim _ _
  simp [followupCavitySpinModel,e₀]

theorem nativeScalar_model_eq (β : ℝ) (hβ : 0 < β) (D : AnisotropicSpinModel 1)
    (hv : ∀ i, D.variance i = β^2) (hc : ∀ e, D.coupling e = 0) :
    D = scalarRestartSpinModel β hβ := by
  have hV : D.variance = (scalarRestartSpinModel β hβ).variance := by
    funext i
    exact (hv i).trans (scalarRestartSpinModel_variance β hβ i).symm
  have hC : D.coupling = (scalarRestartSpinModel β hβ).coupling := by
    funext e
    exact (hc e).trans (scalarRestartSpinModel_coupling_zero β hβ e).symm
  generalize scalarRestartSpinModel β hβ = E at hV hC ⊢
  cases D
  cases E
  cases hV
  cases hC
  rfl

theorem scheduleNativeScalar_eq {n k : ℕ} (P : SKRow.Schedule n k) (hc : 0 < P.scalarRate) :
    P.nativeScalar hc = scalarRestartSpinModel (Real.sqrt P.scalarRate) (Real.sqrt_pos.2 hc) :=
  nativeScalar_model_eq _ _ _ (fun _ => (Real.sq_sqrt hc.le).symm) (fun _ => rfl)

theorem nativeScalarEndpoint_spinProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (φ : ClockLevel → ClockLevel) (hφ : Monotone φ) (h0 : φ 0 = 0)
    (t : CompactShape X) (q : clocks t) :
    endpointValue (scalarRestartSpinModel β hβ) μ s φ (fun t _ σ => nativeSpinProduct t σ) (realize t q) =
      scalarRootValue β μ (realize t (mapClocks φ t (clip 0 t q))) := by
  rw [endpointValue_realize]
  apply nativeScalarSpinLaw_spinProduct β hβ μ s
  have ho := mapClocks_ordered hφ t 0 _ (clip_ordered 0 t q)
  rwa [h0] at ho

end
end SKSharp.Scalar
