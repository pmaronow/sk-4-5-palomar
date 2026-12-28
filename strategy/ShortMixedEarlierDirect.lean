module
public import EnergyExteriorPrediction
public import PathPartner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical NNReal InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial}

theorem partnerMoment_delayed (hN : 2≤D.N) (ht : 0<D.ρ) {z s p : Level}
    (hzs : z ≤ s) (hsp : s < p) (k : ℕ) (hk : 2 ≤ k) :
    MomentBound (branchLaw D z) (2*k) (partner D p) (riskRadius D s p k) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let _ : IsProbabilityMeasure (branchLaw D z) := by unfold branchLaw; infer_instance
  have hm := Energy.partner_measurable D p hN ht
  have hb : MemLp (partner D p) ⊤ (branchLaw D z) := by
    exact MemLp.of_bound hm.aestronglyMeasurable 2 (.of_forall fun w =>
      (Real.norm_eq_abs _).trans_le (Energy.partner_abs_le D p w))
  refine ⟨hb,riskRadius_nonneg,?_⟩
  let F := fun y : Branch D => |partner D p y|^(2*k)
  have hi : Integrable F (branchLaw D z) := (Power.boundedPow hb.abs _).integrable le_top
  rw [Measure.integral_compProd hi]
  change (∫ ω, read D z F ω ∂law D) ≤ _
  have hV (σ) : Measurable[past D s] (fun _ : Point D => unitSpin D σ) := measurable_const
  have hv (σ) : ∀ _ : Point D, ‖unitSpin D σ‖≤1 := fun _ => (unitSpin_norm D σ).le
  have hj (σ) : Integrable (fun ω => weight D z σ ω*F (ω,σ)) (law D) :=
    (Delay.bounded_mul (weight_bound D z σ)
      (Power.boundedPow (projBounded hN ht (hV σ) (hv σ) p).abs _)).integrable le_top
  simp_rw [read_sum]
  rw [integral_finsetSum _ (fun σ _=>hj σ)]
  refine (Finset.sum_le_sum fun σ _ => projWeighted hN ht hsp (hV σ) (hv σ) hk
    ((weight_known hN ht z σ).mono (pastMono D hzs)) (weight_bound D z σ) (weight_nonneg D z σ)).trans ?_
  rw [← Finset.sum_mul,← integral_finsetSum _ (fun σ _ => (weight_bound D z σ).integrable le_top)]
  simp [weight_sum]

theorem retainedExterior_prediction_delayed (hN : 2≤D.N) (ht : 0<D.ρ) {z s p : Level}
    (hzs : z ≤ s) (hsp : s < p) :
    (∫ y,(partner D p y)^2 ∂branchLaw D z) ≤ 8640/elapsedClock D s p := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let _ : IsProbabilityMeasure (branchLaw D z) := by unfold branchLaw; infer_instance
  have h := (partnerMoment_delayed hN ht hzs hsp 2 le_rfl).lower (show 2≤2*2 by norm_num)
  have hClock : 0≤8640/elapsedClock D s p := div_nonneg (by norm_num) (positive ht hsp).le
  simpa only [sq_abs,riskRadius,Nat.cast_ofNat,show 4320*(2:ℝ)=8640 by norm_num,Real.sq_sqrt hClock] using h.bound

end
end SKSharp.Path
