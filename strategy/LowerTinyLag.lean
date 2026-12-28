module
public import EnergyTrace
public import LowerPathBasics

@[expose] public section

open MeasureTheory ProbabilityTheory SKUpper QuantitativePaper Set

namespace SKSharp.Path
noncomputable section

theorem displacementMoment_traceRate (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a b : Level} (hab : a ≤ b) (k : ℕ) :
    (∫ ω, (‖x D b ω-x D a ω‖^2)^(k+1) ∂law D) ≤
      4^k*(clockMass D.N D.β D.ρ*((b:ℝ)-a)) := by
  have hPhysical : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let X := fun ω => ‖x D b ω-x D a ω‖^2
  have hX (ω : Point D) : X ω ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (meanNorm D b _) (meanNorm D a _))) 2).trans_eq (by norm_num)
  have hX0 (ω : Point D) : 0 ≤ X ω := sq_nonneg _
  have hXi : Integrable X (law D) :=
    Integrable.of_bound (((xMeas hN hρ b).sub (xMeas hN hρ a)).norm.pow_const 2).aestronglyMeasurable
      4 (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hX0 ω)] using hX ω)
  have hP := Energy.conditional_traceBracket D hN hρ hab
  change (law D)[X | past D a] =ᵐ[law D] (law D)[Energy.traceIntegral D a b | past D a] at hP
  have he : (∫ ω, X ω ∂law D) = ∫ ω, Energy.traceIntegral D a b ω ∂law D := by
    calc
      _ = ∫ ω, (law D)[X | past D a] ω ∂law D := (integral_condExp (pastLe hN hρ a)).symm
      _ = ∫ ω, (law D)[Energy.traceIntegral D a b | past D a] ω ∂law D := integral_congr_ae hP
      _ = _ := integral_condExp (pastLe hN hρ a)
  have hE : ∫ ω, Energy.traceIntegral D a b ω ∂law D ≤ clockMass D.N D.β D.ρ * ((b:ℝ)-a) := by
    have hnative : ∀ᵐ ω ∂law D, ∀ q : Level,
        Energy.traceRate D q ω ≤ clockMass D.N D.β D.ρ :=
      ((native.spin.2.1 D hN hρ).2.2.2).mono fun _ hl q => (hl q).2.2.2
    have hI := integral_mono_ae (Energy.traceIntegral_int D (show (a:ℝ) ≤ b from hab))
      (integrable_const (μ := law D) (clockMass D.N D.β D.ρ*((b:ℝ)-a))) (by
        filter_upwards [hnative] with ω hω
        calc
          _ ≤ ∫ z in (a:ℝ)..(b:ℝ), clockMass D.N D.β D.ρ := by
            apply intervalIntegral.integral_mono_on (show (a:ℝ) ≤ b from hab)
              (((Energy.traceRate_cont D ω).comp continuous_projIcc).intervalIntegrable _ _)
              intervalIntegrable_const
            exact fun z _ => hω (projIcc 0 1 zero_le_one z)
          _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm])
    exact hI.trans_eq (by simp)
  calc
    _ ≤ ∫ ω, 4^k*X ω ∂law D := by
      apply integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hX0 ω) _) (hXi.const_mul _)
      exact .of_forall fun ω => by
        change X ω^(k+1) ≤ 4^k*X ω
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hX0 ω) (hX ω) k) (hX0 ω)
    _ ≤ _ := by
      rw [integral_const_mul,he]
      exact mul_le_mul_of_nonneg_left hE (by positivity)

end
end SKSharp.Path
