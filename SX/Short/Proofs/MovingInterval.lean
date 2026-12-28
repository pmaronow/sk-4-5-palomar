module
public import SX.Short.Statements.MovingPrices
public import UShortFractionPrice

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set

private theorem scaled_mono {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (m : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hA : 1 ≤ x.A) : u.scaled a m ≤ u.scaled b m := by
  have hA0 : 0 ≤ x.A := by linarith
  have hr : 0 ≤ x.r := by
    unfold SKSharp.ShortCase.r SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hH : 0 ≤ x.H := by
    show 0 ≤ x.r * x.A ^ (1/250:ℝ)
    exact mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hW : 0 ≤ x.W := by
    show 0 ≤ x.r * x.A ^ (89/100:ℝ)
    exact mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hS : 0 ≤ u.S := by
    unfold ShortRun.S
    split_ifs
    · exact mul_nonneg hH hW
    · exact hH
    · exact hW
  have hΘ : 0 ≤ u.Θ := by
    unfold ShortRun.Θ
    split_ifs
    · exact hH
    · exact zero_le_one
  unfold ShortRun.scaled
  split_ifs with hm
  · have hP : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
      unfold SKSharp.UpperFlank.shortPolynomial
      positivity
    have hc : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j * u.Θ * x.r ^ 3 * x.A ^ (-(1/50:ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hP hΘ) (pow_nonneg hr 3)) (Real.rpow_nonneg hA0 _)
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have key : ∀ d : ℝ, 0 ≤ d → (a:ℝ) * d / u.S ≤ (b:ℝ) * d / u.S := by
      intro d hd
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab' hd) (inv_nonneg.mpr hS)
    simpa only [mul_assoc] using key _ hc
  · unfold ShortRun.Dm
    have hE : 0 ≤ SKSharp.UpperFlank.shortEnvelope x.A u.j := by
      unfold SKSharp.UpperFlank.shortEnvelope
      exact mul_nonneg (pow_nonneg hA0 _) (by unfold SKSharp.UpperFlank.shortPolynomial; positivity)
    have hpow : (2:ℝ) ^ (a * (m+1)^2) ≤ (2:ℝ) ^ (b * (m+1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hab (le_refl _))
    have h1 := mul_le_mul_of_nonneg_right hpow hE
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr 2)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h2 (by norm_num)

public theorem MovingInterval : SKSharp.MovingIntervalStatement := by
  unfold SKSharp.MovingIntervalStatement SKSharp.MotionStep
  intro Z _ s j
  filter_upwards [eventually_ge_atTop j] with k hjk
  filter_upwards with n
  intro x _ u hu f w _ hF
  have hA1 : 1 ≤ x.A := x.one
  have : IsFiniteMeasure u.χ := hu.listFinite
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hF' : SKSharp.Motion.regular u f w j ∧ SKSharp.Motion.fraction u f w j := hF
  obtain ⟨hreg, hfrac⟩ := hF'
  have hreg' : Integrable (Function.uncurry (SKSharp.Motion.diff u f w))
      (u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) ∧
      (∀ θ, Integrable (fun z => SKSharp.Motion.diff u f w z θ) u.χ) ∧
      ∀ᵐ z ∂u.χ, u.moving f w z = ∫ θ in Ioc (0:ℝ) 1, SKSharp.Motion.diff u f w z θ := hreg
  obtain ⟨hint, -, hae⟩ := hreg'
  have hfrac' : ∀ θ, Integrable (fun z => SKSharp.Motion.diff u f w z θ) u.χ ∧
      SKSharp.UpperFlank.listAbs u.χ (fun z => SKSharp.Motion.diff u f w z θ) ≤
        u.scaled j w.length := hfrac
  have hint' : Integrable (fun z => ∫ θ in Ioc (0:ℝ) 1, SKSharp.Motion.diff u f w z θ) u.χ :=
    hint.integral_prod_left
  have hae' : u.moving f w =ᵐ[u.χ] fun z => ∫ θ in Ioc (0:ℝ) 1, SKSharp.Motion.diff u f w z θ :=
    hae
  have hmov : Integrable (u.moving f w) u.χ := hint'.congr hae'.symm
  have hbound : ∫ z, |∫ θ in Ioc (0:ℝ) 1, SKSharp.Motion.diff u f w z θ| ∂u.χ ≤
      u.scaled j w.length := by
    refine SKSharp.UpperFlank.integrated_fraction_price u.χ (volume.restrict (Ioc (0:ℝ) 1))
      hint ?_
    exact Filter.Eventually.of_forall fun θ => (hfrac' θ).2
  have hL : SKSharp.UpperFlank.listAbs u.χ (u.moving f w) =
      ∫ z, |∫ θ in Ioc (0:ℝ) 1, SKSharp.Motion.diff u f w z θ| ∂u.χ := by
    unfold SKSharp.UpperFlank.listAbs
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    rw [hz]
  simp only [ShortRun.MovingPrice, ShortRun.Cost]
  refine ⟨hmov, ?_⟩
  rw [hL]
  exact le_trans hbound (scaled_mono u w.length hjk hA1)

end SKSharp.Short.Proofs
