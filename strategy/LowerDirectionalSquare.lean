module
public import LowerNormalizedCovariance
public import LowerCovarianceBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

def directionalSquare (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  ⟪v,residual D q ω⟫_ℝ^2

def conditionalDirectionalSquare (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  ‖v‖^2*normalizedCovariance D q v ω

theorem directionalSquare_eq_mul (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    directionalSquare D q v ω = ‖v‖^2*Exit.proj v (residual D q ω) := by
  by_cases hv : v = 0
  · simp [hv,directionalSquare,Exit.proj]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  unfold directionalSquare Exit.proj
  rw [div_pow,sq_abs,div_eq_mul_inv,← mul_assoc,mul_comm (‖v‖^2),mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]

theorem condExp_directionalSquare {D : Trial} {q : Level} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {V : Point D → Field D.N} (hV : Measurable[past D q] V) {B : ℝ}
    (hB : ∀ ω, ‖V ω‖ ≤ B) :
    (law D)[(fun ω => directionalSquare D q (V ω) ω)|past D q] =ᵐ[law D]
      fun ω => conditionalDirectionalSquare D q (V ω) ω := by
  let Z := fun ω => Exit.proj (V ω) (residual D q ω)
  let W := fun ω => ‖V ω‖^2
  have hZ : Integrable Z (law D) := by simpa only [Z,pow_one] using projIntegrable hN hρ hV q 1
  have hW : StronglyMeasurable[past D q] W := by
    let _ : MeasurableSpace (Point D) := past D q
    exact (hV.norm.pow_const (2:ℕ)).stronglyMeasurable
  have hWV : Integrable (W*Z) (law D) := by
    refine Integrable.of_bound (((hW.mono (pastLe hN hρ q)).aestronglyMeasurable).mul
      hZ.aestronglyMeasurable) (B^2*4) (.of_forall fun ω => ?_)
    have h0 : 0 ≤ Z ω := (exit_proj_bounds D q (V ω) ω).1
    have h4 : Z ω ≤ 4 := (exit_proj_bounds D q (V ω) ω).2
    change ‖‖V ω‖^2*Z ω‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB ω) 2) h4 h0 (sq_nonneg _)
  have hce := condExp_exit_proj hN hρ hV
  have h := condExp_mul_of_stronglyMeasurable_left (m := past D q) (μ := law D) hW hWV hZ
  simp_rw [directionalSquare_eq_mul]
  filter_upwards [h,hce] with ω hw hz
  change (law D)[W*Z|past D q] ω = W ω*(law D)[Z|past D q] ω at hw
  exact hw.trans (congrArg (fun r => W ω*r) hz)

theorem conditionalDirectionalSquare_covariance {D : Trial} {q : Level} (hN : 2 ≤ D.N)
    (hρ : 0 < D.ρ) {V : Point D → Field D.N} (hV : Measurable[past D q] V)
    (hVb : ∀ ω, ‖V ω‖ ≤ 1) :
    (fun ω => conditionalDirectionalSquare D q (V ω) ω) =ᵐ[law D]
      fun ω => covarianceForm D q (V ω) ω :=
  (condExp_directionalSquare hN hρ hV hVb).symm.trans (condExp_projected_square hN hρ hV hVb)

end
end SKSharp.Path
