module
public import FlankFrame
public import PathBL

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

theorem Y_center (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    (∫ ω, Y D q ω ∂law D) = 0 := by
  let S := fun ω => ‖x D q ω‖^2
  let ξ := Thermal.longitudinalResidual D q
  have he (ω) : Y D q ω = (S ω - expectedSelfOverlap D q) + 2 * ξ ω := by
    rw [Y_eq,spinScore_centered,centeredSelf,selfOverlap_eq_normSq]
    rfl
  have hx : Integrable S (law D) := Integrable.of_bound
    ((xMeas hN ht q).norm.pow_const 2).aestronglyMeasurable 1 (.of_forall fun ω =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (pow_le_one₀ (norm_nonneg _) (meanNorm D q ω)))
  have hr : Integrable ξ (law D) := (Thermal.directionMemLp hN ht q q 1).integrable le_rfl
  have hs : (∫ ω, S ω ∂law D) = expectedSelfOverlap D q := Thermal.meanSize_eq_native D q
  have hz : (∫ ω, ξ ω ∂law D) = 0 := Thermal.longitudinalResidual_meanZero hN ht q
  simp_rw [he]
  have hy : Integrable (fun ω => S ω - expectedSelfOverlap D q) (law D) :=
    hx.sub (integrable_const _)
  rw [integral_add hy (hr.const_mul _),
    integral_sub hx (integrable_const _),integral_const_mul,hs,hz]
  simp

theorem average_eq (D : Trial) (π : ProbabilityMeasure Level) :
    average D π = fun ω => ∫ q, Y D q ω ∂(π : Measure Level) := by
  funext ω
  simp_rw [Y_eq]
  rfl

theorem average_zero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (π : ProbabilityMeasure Level) :
    (∫ ω, average D π ω ∂law D) = 0 := by
  have h : Integrable (Function.uncurry (Y D)) ((π : Measure Level).prod (law D)) :=
    (joint_bound (χ := (π : Measure Level)) measurable_id (Y_meas D) (Y_bound D)).integrable le_top
  rw [average_eq,← integral_integral_swap h]
  simp [Y_center hN ht]

theorem average_power {f : Level → ℝ} {K : ℝ} (d : Density (π : Measure Level) id
    (freeMeasure D) f K) : average D π = powerAverage D f 1 0 := by
  rw [average_eq]
  funext ω
  simp only [powerAverage,zero_add,pow_one,div_one]
  exact d.move _ (score_meas_fixed D ω)

theorem average_bound {f : Level → ℝ} {K E : ℝ} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (d : Density (π : Measure Level) id (freeMeasure D) f K)
    (he : MomentBound (law D) (n+1) (powerEnergy D f 1 0) E) :
    MomentBound (law D) (2*(n+1)) (average D π) (deviation E n) := by
  have hb (q) : |f q| ≤ K := (abs_of_nonneg (d.bounds q).1).trans_le (d.bounds q).2
  have hi := joint_bound (χ := (π : Measure Level)) measurable_id (Y_meas D) (Y_bound D)
  have h := powerMoment D f 1 0 ht d.measurable d.nonneg hb n
  dsimp only at h
  rw [← average_power d,average_zero hN ht] at h
  simp only [sub_zero] at h
  have hn := he.nonneg
  refine ⟨by rw [average_eq]; exact Delay.average_bounded hi,Real.sqrt_nonneg _,?_⟩
  have hle : (∫ ω, powerEnergy D f 1 0 ω^(n+1) ∂law D) ≤ E^(n+1) := by
    refine le_trans ?_ he.bound
    refine integral_mono ((Power.boundedPow he.bounded _).integrable le_top)
      ((Power.boundedPow he.bounded.abs _).integrable le_top) (fun ω => ?_)
    exact (le_abs_self _).trans_eq (abs_pow _ _)
  simp only [pow_mul,sq_abs,deviation,Real.sq_sqrt (by positivity :
    0 ≤ (1 + ((n:ℝ)+1)^2) * E),mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left hle (by positivity))

end
end SKSharp.Flank
