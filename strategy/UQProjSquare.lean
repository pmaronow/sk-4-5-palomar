module
public import EnergyBranchClock
public import EnergyTailClock
public import ShortThermalPath

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

theorem native_branch_prediction_sq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q b : Level} (hqb : q < b) :
    ∀ᵐ ω ∂physicalLaw D, ∀ w : Field D.N,
      (∫ z, ⟪w,Path.branchResidual D b z⟫_ℝ^2 ∂momentBranchKernel D q b ω) ≤
        (4320/elapsedClock D q b)*‖w‖^2 := by
  filter_upwards [Energy.branchPrediction_clock_uniform D hN hρ hqb] with ω hω w
  by_cases hw₀ : w = 0
  · simp [hw₀]
  let v := sweepUnit D w
  have hv := Path.unitNorm D w
  have he : w = ‖w‖ • v := by
    change w = ‖w‖ • (‖w‖⁻¹ • w)
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀),one_smul]
  have hEq (z : MomentBranch D) :
      ⟪w,Path.branchResidual D b z⟫_ℝ^2 =
        ‖w‖^2*Energy.branchProjectedSq D b v z := by
    unfold Energy.branchProjectedSq
    conv_lhs => rw [he]
    rw [real_inner_smul_left,mul_pow]
  simp_rw [hEq,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hω v hv) (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem independent_exterior_cutoff_price (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q b : Level} {u v H : ℝ} (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (W : Sample D → Field D.N)
    (hW : Integrable (fun ω => ‖W ω‖^2) (physicalLaw D))
    (hEnergy : (∫ ω, ‖W ω‖^2 ∂physicalLaw D) ≤ H) :
    (∫ ω, ∫ z, ⟪W ω,Path.branchResidual D b z⟫_ℝ^2 ∂momentBranchKernel D q b ω ∂physicalLaw D)
      ≤ (4320*H)/(clockMass D.N D.β D.ρ*v^2*u) := by
  let C := 4320/elapsedClock D q b
  let M := clockMass D.N D.β D.ρ
  have hM := Energy.clockMass_pos D hρ
  have hC : 0 ≤ C := div_nonneg (by norm_num) (Path.positive hρ hqb).le
  have hClock : M*v^2*u ≤ elapsedClock D q b :=
    (mul_le_mul_of_nonneg_left hSince (mul_nonneg hM.le (sq_nonneg _))).trans
      (Energy.elapsedClock_lower D hρ hv.le q b hqb.le hCDF)
  have hH : 0 ≤ H := (integral_nonneg fun _ => sq_nonneg _).trans hEnergy
  calc
    _ ≤ ∫ ω, C*‖W ω‖^2 ∂physicalLaw D := by
      apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (hW.const_mul C)
      exact (native_branch_prediction_sq D hN hρ hqb).mono fun ω h => h (W ω)
    _ = C * ∫ ω, ‖W ω‖^2 ∂physicalLaw D := integral_const_mul C _
    _ ≤ C*H := mul_le_mul_of_nonneg_left hEnergy hC
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4320)
          (by positivity : 0 < M*v^2*u) hClock) hH).trans_eq ?_
      unfold M
      ring

end
end SKSharp.UpperFlank
