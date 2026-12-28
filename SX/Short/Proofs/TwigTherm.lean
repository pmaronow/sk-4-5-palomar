module
public import SX.Short.Statements.TwigCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

private theorem twigThermHardStart (N : ℕ) : hardStart N = SKSharp.radius N ^ 2 := rfl

private theorem twigThermPowerBounds {n : ℕ} (hn : 0 < n) (B : ℕ) {A : ℝ}
    (hA : 1 ≤ A) (hAb : A ≤ SKSharp.BudgetScale.ell n ^ B) :
    A ^ (501 / 500 : ℝ) ≤ SKSharp.BudgetScale.ell n ^ (2 * B) ∧
    A ^ (501 / 250 : ℝ) ≤ SKSharp.BudgetScale.ell n ^ (3 * B) := by
  have hℓ := SKSharp.BudgetScale.ell_ge_one hn
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (501 / 500 : ℝ) ≤ A ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h2 : A ^ (2 : ℝ) = A ^ 2 := by norm_num [Real.rpow_natCast]
  have h3 : A ^ 2 ≤ (SKSharp.BudgetScale.ell n ^ B) ^ 2 :=
    pow_le_pow_left₀ hA0.le hAb 2
  have he2 : (SKSharp.BudgetScale.ell n ^ B) ^ 2 =
      SKSharp.BudgetScale.ell n ^ (2 * B) := by
    rw [← pow_mul]
    congr 1
    omega
  have h4 : A ^ (501 / 250 : ℝ) ≤ A ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h5 : A ^ (3 : ℝ) = A ^ 3 := by norm_num [Real.rpow_natCast]
  have h6 : A ^ 3 ≤ (SKSharp.BudgetScale.ell n ^ B) ^ 3 :=
    pow_le_pow_left₀ hA0.le hAb 3
  have he3 : (SKSharp.BudgetScale.ell n ^ B) ^ 3 =
      SKSharp.BudgetScale.ell n ^ (3 * B) := by
    rw [← pow_mul]
    congr 1
    omega
  constructor
  · calc
      A ^ (501 / 500 : ℝ) ≤ A ^ (2 : ℝ) := h1
      _ = A ^ 2 := h2
      _ ≤ (SKSharp.BudgetScale.ell n ^ B) ^ 2 := h3
      _ = SKSharp.BudgetScale.ell n ^ (2 * B) := he2
  · calc
      A ^ (501 / 250 : ℝ) ≤ A ^ (3 : ℝ) := h4
      _ = A ^ 3 := h5
      _ ≤ (SKSharp.BudgetScale.ell n ^ B) ^ 3 := h6
      _ = SKSharp.BudgetScale.ell n ^ (3 * B) := he3

private theorem twigThermScales (Wtail Wwidth Ccdf Q : ℝ)
    (hWtail : 0 < Wtail) (hWwidth : 1 ≤ Wwidth) (hCcdf : 1 ≤ Ccdf) (hQ : 1 ≤ Q)
    (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ SKSharp.BudgetScale.ell n ^ B →
      SKSharp.radius n ^ (1 / 4000 : ℝ) ≤ A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf) ∧
      Wwidth * Q * (SKSharp.BudgetScale.root n) ^ 40 ≤
        A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf ^ 2) ∧
      Wtail * Q * (SKSharp.BudgetScale.root n) ^ 40 ≤
        (A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf)) ^ 2 := by
  let C₁ := max 1 (4 * Ccdf)
  let C₂ := max 1 (4 * Ccdf ^ 2 * Wwidth * Q)
  let C₃ := max 1 (16 * Ccdf ^ 2 * Wtail * Q)
  have hC₁ : 1 ≤ C₁ := le_max_left _ _
  have hC₂ : 1 ≤ C₂ := le_max_left _ _
  have hC₃ : 1 ≤ C₃ := le_max_left _ _
  filter_upwards [
    SKSharp.UpperFlank.polylog_negligible hC₁ (by norm_num : (0 : ℝ) < 1 / 4000) (2 * B),
    SKSharp.UpperFlank.polylog_negligible hC₂ (by norm_num : (0 : ℝ) < 2 / 5) (2 * B),
    SKSharp.UpperFlank.polylog_negligible hC₃ (by norm_num : (0 : ℝ) < 2 / 5) (3 * B),
    eventually_gt_atTop (0 : ℕ)] with n hPoly₁ hPoly₂ hPoly₃ hn A hA hAb
  have hr := SKSharp.radius_pos hn
  have hr₁ := SKSharp.radius_le hn
  have hPowers := twigThermPowerBounds hn B hA hAb
  have hroot40 : (SKSharp.BudgetScale.root n) ^ 40 =
      SKSharp.radius n ^ (2 / 5 : ℝ) := by
    rw [SKSharp.BudgetScale.root, ← Real.rpow_mul_natCast hr.le]
    norm_num
  have hrpow₁ : 0 ≤ SKSharp.radius n ^ (1 / 4000 : ℝ) :=
    Real.rpow_nonneg hr.le _
  have hrpow₂ : 0 ≤ SKSharp.radius n ^ (2 / 5 : ℝ) :=
    Real.rpow_nonneg hr.le _
  have hcancel₁ : SKSharp.radius n ^ (-(1 / 4000 : ℝ)) *
      SKSharp.radius n ^ (1 / 4000 : ℝ) = 1 := by
    rw [← Real.rpow_add hr, show (-(1 / 4000 : ℝ)) + 1 / 4000 = 0 by ring,
      Real.rpow_zero]
  have hcancel₂ : SKSharp.radius n ^ (-(2 / 5 : ℝ)) *
      SKSharp.radius n ^ (2 / 5 : ℝ) = 1 := by
    rw [← Real.rpow_add hr, show (-(2 / 5 : ℝ)) + 2 / 5 = 0 by ring,
      Real.rpow_zero]
  have hPoly₁' : C₁ * SKSharp.BudgetScale.ell n ^ (2 * B) *
      SKSharp.radius n ^ (1 / 4000 : ℝ) ≤ 1 := by
    calc
      _ ≤ SKSharp.radius n ^ (-(1 / 4000 : ℝ)) *
          SKSharp.radius n ^ (1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right hPoly₁ hrpow₁
      _ = 1 := hcancel₁
  have hPoly₂' : C₂ * SKSharp.BudgetScale.ell n ^ (2 * B) *
      SKSharp.radius n ^ (2 / 5 : ℝ) ≤ 1 := by
    calc
      _ ≤ SKSharp.radius n ^ (-(2 / 5 : ℝ)) *
          SKSharp.radius n ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hPoly₂ hrpow₂
      _ = 1 := hcancel₂
  have hPoly₃' : C₃ * SKSharp.BudgetScale.ell n ^ (3 * B) *
      SKSharp.radius n ^ (2 / 5 : ℝ) ≤ 1 := by
    calc
      _ ≤ SKSharp.radius n ^ (-(2 / 5 : ℝ)) *
          SKSharp.radius n ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hPoly₃ hrpow₂
      _ = 1 := hcancel₂
  have hA₀ : 0 < A := by linarith
  have hAe : 0 < A ^ (501 / 500 : ℝ) := Real.rpow_pos_of_pos hA₀ _
  have h4C : 0 < 4 * Ccdf := by positivity
  have h4C2 : 0 < 4 * Ccdf ^ 2 := by positivity
  have h4C₀ : 0 ≤ 4 * Ccdf := h4C.le
  have h4C2₀ : 0 ≤ 4 * Ccdf ^ 2 := h4C2.le
  have hAprod₁ : 4 * Ccdf * A ^ (501 / 500 : ℝ) ≤
      C₁ * SKSharp.BudgetScale.ell n ^ (2 * B) := by
    exact (mul_le_mul (show 4 * Ccdf ≤ C₁ from le_max_right _ _)
      hPowers.1 (by positivity) (by positivity))
  have hAprod₂ : 4 * Ccdf ^ 2 * Wwidth * Q * A ^ (501 / 500 : ℝ) ≤
      C₂ * SKSharp.BudgetScale.ell n ^ (2 * B) := by
    have hconst : 4 * Ccdf ^ 2 * Wwidth * Q ≤ C₂ := le_max_right _ _
    have hconst0 : 0 ≤ 4 * Ccdf ^ 2 * Wwidth * Q := by positivity
    exact (mul_le_mul hconst hPowers.1 (by positivity) (by positivity))
  have hAprod₃ : 16 * Ccdf ^ 2 * Wtail * Q * A ^ (501 / 250 : ℝ) ≤
      C₃ * SKSharp.BudgetScale.ell n ^ (3 * B) := by
    have hconst : 16 * Ccdf ^ 2 * Wtail * Q ≤ C₃ := le_max_right _ _
    have hconst0 : 0 ≤ 16 * Ccdf ^ 2 * Wtail * Q := by positivity
    exact (mul_le_mul hconst hPowers.2 (by positivity) (by positivity))
  have hcutProd : 4 * Ccdf * SKSharp.radius n ^ (1 / 4000 : ℝ) *
      A ^ (501 / 500 : ℝ) ≤ 1 := by
    calc
      _ = (4 * Ccdf * A ^ (501 / 500 : ℝ)) *
          SKSharp.radius n ^ (1 / 4000 : ℝ) := by ring
      _ ≤ C₁ * SKSharp.BudgetScale.ell n ^ (2 * B) *
          SKSharp.radius n ^ (1 / 4000 : ℝ) :=
        mul_le_mul_of_nonneg_right hAprod₁ hrpow₁
      _ ≤ 1 := hPoly₁'
  have hcmpProd : 4 * Ccdf ^ 2 * Wwidth * Q *
      SKSharp.radius n ^ (2 / 5 : ℝ) * A ^ (501 / 500 : ℝ) ≤ 1 := by
    calc
      _ = (4 * Ccdf ^ 2 * Wwidth * Q * A ^ (501 / 500 : ℝ)) *
          SKSharp.radius n ^ (2 / 5 : ℝ) := by ring
      _ ≤ C₂ * SKSharp.BudgetScale.ell n ^ (2 * B) *
          SKSharp.radius n ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hAprod₂ hrpow₂
      _ ≤ 1 := hPoly₂'
  have htailProd : 16 * Ccdf ^ 2 * Wtail * Q *
      A ^ (501 / 250 : ℝ) * SKSharp.radius n ^ (2 / 5 : ℝ) ≤ 1 := by
    calc
      _ ≤ C₃ * SKSharp.BudgetScale.ell n ^ (3 * B) *
          SKSharp.radius n ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hAprod₃ hrpow₂
      _ ≤ 1 := hPoly₃'
  have hInv₁ : 4 * Ccdf * SKSharp.radius n ^ (1 / 4000 : ℝ) ≤
      (A ^ (501 / 500 : ℝ))⁻¹ := by
    apply (mul_le_mul_iff_right₀ hAe).mp
    calc
      A ^ (501 / 500 : ℝ) *
          (4 * Ccdf * SKSharp.radius n ^ (1 / 4000 : ℝ)) =
          4 * Ccdf * SKSharp.radius n ^ (1 / 4000 : ℝ) *
            A ^ (501 / 500 : ℝ) := by ring
      _ ≤ 1 := hcutProd
      _ = A ^ (501 / 500 : ℝ) * (A ^ (501 / 500 : ℝ))⁻¹ :=
        (mul_inv_cancel₀ hAe.ne').symm
  have hInv₂ : 4 * Ccdf ^ 2 * Wwidth * Q *
      SKSharp.radius n ^ (2 / 5 : ℝ) ≤ (A ^ (501 / 500 : ℝ))⁻¹ := by
    apply (mul_le_mul_iff_right₀ hAe).mp
    calc
      A ^ (501 / 500 : ℝ) *
          (4 * Ccdf ^ 2 * Wwidth * Q * SKSharp.radius n ^ (2 / 5 : ℝ)) =
          4 * Ccdf ^ 2 * Wwidth * Q * SKSharp.radius n ^ (2 / 5 : ℝ) *
            A ^ (501 / 500 : ℝ) := by ring
      _ ≤ 1 := hcmpProd
      _ = A ^ (501 / 500 : ℝ) * (A ^ (501 / 500 : ℝ))⁻¹ :=
        (mul_inv_cancel₀ hAe.ne').symm
  have hDen : 0 < (4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2 := by positivity
  have hInv₃ : Wtail * Q * SKSharp.radius n ^ (2 / 5 : ℝ) ≤
      ((4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hDen).mp
    calc
      (4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2 *
          (Wtail * Q * SKSharp.radius n ^ (2 / 5 : ℝ)) =
          16 * Ccdf ^ 2 * Wtail * Q *
            A ^ (501 / 250 : ℝ) * SKSharp.radius n ^ (2 / 5 : ℝ) := by
              have hp : (A ^ (501 / 500 : ℝ)) ^ 2 = A ^ (501 / 250 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hA₀.le]
                norm_num
              rw [mul_pow, hp]
              ring
      _ ≤ 1 := htailProd
      _ = (4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2 *
          ((4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2)⁻¹ :=
        (mul_inv_cancel₀ hDen.ne').symm
  have hRpowNeg : A ^ (-(501 / 500 : ℝ)) =
      (A ^ (501 / 500 : ℝ))⁻¹ := Real.rpow_neg hA₀.le _
  have hBaseSq : (A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf)) ^ 2 =
      ((4 * Ccdf * A ^ (501 / 500 : ℝ)) ^ 2)⁻¹ := by
    rw [hRpowNeg]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hRpowNeg]
    exact (le_div_iff₀ h4C).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hInv₁)
  · rw [hRpowNeg]
    rw [hroot40]
    exact (le_div_iff₀ h4C2).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hInv₂)
  · rw [hroot40, hBaseSq]
    exact hInv₃

private theorem twigThermLogBound {A v C : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hv : 0 < v) (hfloor : A ^ (-(501 / 500 : ℝ)) ≤ v) :
    1 + Real.log (1 / (v / (4 * C))) ≤
      (4 + Real.log (4 * C)) * (1 + Real.log A) := by
  have hA₀ : 0 < A := by linarith
  have h4C : 0 < 4 * C := by positivity
  have hPow : 0 < A ^ (-(501 / 500 : ℝ)) := Real.rpow_pos_of_pos hA₀ _
  have hLogFloor : Real.log (A ^ (-(501 / 500 : ℝ))) ≤ Real.log v :=
    Real.log_le_log hPow hfloor
  rw [Real.log_rpow hA₀] at hLogFloor
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogC : 0 ≤ Real.log (4 * C) := Real.log_nonneg (by linarith)
  have hratio : 1 / (v / (4 * C)) = (4 * C) / v := by field_simp
  rw [hratio, Real.log_div h4C.ne' hv.ne']
  have hlog : -Real.log v ≤ (501 / 500 : ℝ) * Real.log A := by
    nlinarith only [hLogFloor]
  have he : (501 / 500 : ℝ) * Real.log A ≤ 2 * Real.log A :=
    mul_le_mul_of_nonneg_right (by norm_num : (501 / 500 : ℝ) ≤ 2) hlogA
  nlinarith [mul_nonneg hlogC hlogA]

private theorem twigThermLowerLevel {D : Trial} {top A v Δ C : ℝ} {q : Level}
    (hC : 1 ≤ C) (hv : 0 < v) (hΔ : Δ ≤ v / (4 * C ^ 2))
    (hRoot : SKUpper.RootWidthComparison D Δ C)
    (hq : q ∈ SKSharp.UpperFlank.closedBand D top A v) :
    v / (2 * C) ≤ (q : ℝ) := by
  have hCDF := (hRoot.1 q q.property).1
  have hcv : v ≤ cdf D q := hq.1.1
  have hCpos : 0 < C := by linarith
  have hCDelta : C * Δ ≤ v / 2 := by
    calc
      C * Δ ≤ C * (v / (4 * C ^ 2)) :=
        mul_le_mul_of_nonneg_left hΔ hCpos.le
      _ = v / (4 * C) := by field_simp
      _ ≤ v / 2 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hC)]
  have hmain : v ≤ C * ((q : ℝ) + Δ) := hcv.trans hCDF
  have hq' : v / 2 ≤ C * (q : ℝ) := by nlinarith only [hmain, hCDelta]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hq']

public theorem TwigTherm : SKSharp.Twig.ThermStatement := by
  intro f
  obtain ⟨Wtail, K, hWtail, hK, hTail⟩ :=
    SKSharp.Thermal.actualUpperThermalTail (β := f.β) f.β₁
  obtain ⟨Wwidth, Ccdf, hWwidth, hCcdf, hEnvelope⟩ :=
    SKSharp.trialCenterCDFEnvelope (β := f.β) f.β₁
  let C₀ := 4 * Ccdf * K * (4 + Real.log (4 * Ccdf))
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    have hlog : 0 ≤ Real.log (4 * Ccdf) := Real.log_nonneg (by linarith)
    positivity
  have hOften : SKSharp.Twig.Often f (fun b => SKSharp.Twig.Therm b C) := by
    unfold SKSharp.Twig.Often
    filter_upwards [hTail, twigThermScales Wtail Wwidth Ccdf f.Q hWtail hWwidth hCcdf f.hQ f.B,
      eventually_ge_atTop (2 : ℕ)] with n hTailN hScales hn
    intro b hb
    unfold SKSharp.Twig.Therm SKSharp.Twig.Pay
    intro η hη
    let D := b.D
    have hNodeN : D.N = n := by
      change b.O.N = n
      rw [b.node.1, hb]
    have hN : 2 ≤ D.N := by rw [hNodeN]; exact hn
    have hρpos : 0 < D.ρ := b.pen.1
    have hDρ : D.ρ = b.ρ := b.node.2.2.1
    have hDβ : D.β = f.β := b.node.2.1
    have hρstart : hardStart n ≤ b.ρ := by simpa [hb] using b.hρ
    have hρupper : b.ρ ≤ SKSharp.LowerTruncation.parameter n ^ 32 := by
      have hRel : b.ρ / hardStart n ≤ SKSharp.radius n ^ (-(7 / 20 : ℝ)) := by
        rw [← hDρ, ← hNodeN]
        exact b.upper
      have hr := SKSharp.radius_pos (show 0 < n by omega)
      have hr₁ := SKSharp.radius_le (show 0 < n by omega)
      have hHS : 0 < hardStart n := by rw [twigThermHardStart]; positivity
      calc
        b.ρ ≤ SKSharp.radius n ^ (-(7 / 20 : ℝ)) * hardStart n :=
          (div_le_iff₀ hHS).mp hRel
        _ = SKSharp.radius n ^ 2 * SKSharp.radius n ^ (-(7 / 20 : ℝ)) := by
          rw [twigThermHardStart]
          ring
        _ = SKSharp.radius n ^ (33 / 20 : ℝ) := by
          rw [← Real.rpow_natCast (SKSharp.radius n), ← Real.rpow_add hr]
          norm_num
        _ ≤ SKSharp.radius n ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
        _ = SKSharp.LowerTruncation.parameter n ^ 32 := by
          rw [SKSharp.LowerTruncation.parameter_sqrt, Real.sqrt_eq_rpow]
    have hΔPW : 0 ≤ pressureWidth D := by
      unfold pressureWidth
      have hdef : 0 ≤ defect D :=
        QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
          (oldTime D) (oldTimeBound D)
      exact Real.rpow_nonneg (add_nonneg
        (div_nonneg (pow_nonneg (SKSharp.radius_pos D.positiveSize).le _) hρpos.le) hdef) _
    have hPW : pressureWidth D ≤ f.Q * (SKSharp.BudgetScale.root n) ^ 40 := by
      have h := b.widthCtrl
      rw [hb] at h
      dsimp [D] at h ⊢
      exact (le_mul_of_one_le_left hΔPW f.hCw).trans h
    have hA : 1 ≤ b.A := by
      change 1 ≤ D.ρ / hardStart D.N
      rw [hDρ, hNodeN]
      have hHS : 0 < hardStart n := by
        rw [twigThermHardStart]
        positivity [SKSharp.radius_pos (show 0 < n by omega)]
      exact (one_le_div hHS).2 hρstart
    have hpoly : b.A ≤ SKSharp.BudgetScale.ell n ^ f.B := by
      change D.ρ / hardStart D.N ≤ SKSharp.BudgetScale.ell n ^ f.B
      simpa [hb] using b.poly
    have hNode : AtTimeSumNode n f.β b.ρ b.O := by simpa [hb] using b.node
    have hEnvelopeN := hEnvelope n hn b.ρ hρstart b.half b.O hNode b.ordinary b.μ b.pen
    have hRoot : SKUpper.RootWidthComparison D
        (Wwidth * pressureWidth D) Ccdf := by
      have hh := hEnvelopeN.2
      simpa only [D] using hh
    have hΔsmall : Wwidth * pressureWidth D ≤ b.v / (4 * Ccdf ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hPW (le_trans zero_le_one hWwidth)
      have hs := hScales b.A hA hpoly
      have hfloorV : b.A ^ (-(501 / 500 : ℝ)) ≤ b.v := by
        simpa [SKSharp.Twig.Band.v] using b.floor
      calc
        Wwidth * pressureWidth D ≤ Wwidth * (f.Q * (SKSharp.BudgetScale.root n) ^ 40) := h
        _ = Wwidth * f.Q * (SKSharp.BudgetScale.root n) ^ 40 := by ring
        _ ≤ b.v / (4 * Ccdf ^ 2) :=
          hs.2.1.trans (div_le_div_of_nonneg_right hfloorV (by positivity))
    have hTailScale := hScales b.A hA hpoly
    let v₀ := b.v / (4 * Ccdf)
    have hv : 0 < b.v := SKUpper.Geometry.bandValue_pos D b.h
    have hv₀ : 0 < v₀ := by dsimp [v₀]; positivity
    have hv₀low : SKSharp.radius n ^ (1 / 4000 : ℝ) ≤ v₀ := by
      dsimp [v₀]
      exact (hTailScale.1).trans
        (div_le_div_of_nonneg_right (by simpa [SKSharp.Twig.Band.v] using b.floor) (by positivity))
    have h2v₀ : 2 * v₀ ≤ 1 := by
      dsimp [v₀]
      have hden : 1 ≤ 2 * Ccdf := by linarith
      have hvcap : b.v ≤ 1 := by simpa [SKSharp.Twig.Band.v] using b.cap
      calc
        2 * (b.v / (4 * Ccdf)) = b.v / (2 * Ccdf) := by field_simp; norm_num
        _ ≤ b.v := div_le_self hv.le hden
        _ ≤ 1 := hvcap
    have hWtailBound : Wtail * pressureWidth D ≤ v₀ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hPW hWtail.le
      have hs := hTailScale.2.2
      have hvbase : b.A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf) ≤ v₀ := by
        dsimp [v₀]
        exact div_le_div_of_nonneg_right b.floor (by positivity)
      have hbase0 : 0 ≤ b.A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf) := by positivity
      calc
        Wtail * pressureWidth D ≤ Wtail * (f.Q * (SKSharp.BudgetScale.root n) ^ 40) := h
        _ = Wtail * f.Q * (SKSharp.BudgetScale.root n) ^ 40 := by ring
        _ ≤ (b.A ^ (-(501 / 500 : ℝ)) / (4 * Ccdf)) ^ 2 := hs
        _ ≤ v₀ ^ 2 := pow_le_pow_left₀ hbase0 hvbase 2
    have hρupperD : D.ρ ≤ SKSharp.LowerTruncation.parameter n ^ 32 := by
      rw [hDρ]
      exact hρupper
    have htail := hTailN b.ρ hρstart hρupper b.O hNode b.ordinary b.μ b.pen v₀ hv₀low h2v₀
      hWtailBound
    have hRootDelta : Wwidth * pressureWidth D ≤ b.v / (4 * Ccdf ^ 2) := hΔsmall
    have hOStart : hardStart b.O.N ≤ b.O.ρ := by
      calc
        hardStart b.O.N = hardStart n := by rw [hNode.1]
        _ ≤ b.ρ := hρstart
        _ = b.O.ρ := hNode.2.2.1.symm
    have hDhalf : D.ρ ≤ 1 / 2 := hDρ.trans_le b.half
    have hClock := SKSharp.trialCenterClock b.O D hOStart hN hDhalf b.pen
    have hCDFcont : Continuous (fun q : Level => cdf D q) := by
      rw [show (fun q : Level => cdf D q) =
        SKUpper.scalarFullCDF D ∘ SKUpper.varianceMap D from
        funext fun q => (hClock.2.1 q).1.symm]
      exact hClock.2.2.2.2.2.1.comp
        (SKSharp.UpperFlank.varianceMap_continuous hClock.1)
    have hEtaBase : b.η ≤ SKSharp.UpperFlank.baseBand b.O D f.top b.A b.h := by
      change SKSharp.UpperFlank.earlyLongOriginal b.O D f.top b.h f.K.far b.U ≤ _
      unfold SKSharp.UpperFlank.earlyLongOriginal
      exact Measure.restrict_le_self.trans
        (SKSharp.UpperFlank.coarseRetainedBand_le.trans Measure.restrict_le_self)
    have hEtaCDF : b.η ≤ (freeMeasure D).restrict (cdfBand D b.h) :=
      hEtaBase.trans (SKSharp.UpperFlank.baseBand_le b.O D f.top b.A b.h).2
    have hEtaFree : b.η ≤ freeMeasure D := hEtaCDF.trans Measure.restrict_le_self
    have hClosedAE : ∀ᵐ q ∂b.η, q ∈ SKSharp.UpperFlank.closedBand D f.top b.A b.v :=
      (SKSharp.UpperFlank.baseBand_ae b.O D f.top b.A b.h hCDFcont).filter_mono
        (ae_mono hEtaBase)
    have hLowAE : ∀ᵐ q ∂b.η, q ∈ SKSharp.Thermal.cutoffBand (2 * v₀) := by
      filter_upwards [hClosedAE] with q hq
      have hqLow := twigThermLowerLevel hCcdf hv hΔsmall hRoot hq
      have hthreshold : 2 * v₀ = b.v / (2 * Ccdf) := by dsimp [v₀]; ring
      change 2 * v₀ ≤ (q : ℝ)
      rw [hthreshold]
      exact hqLow
    have hTailDom : b.η ≤ (freeMeasure D).restrict
        (SKSharp.Thermal.cutoffBand (2 * v₀)) := by
      have hRestrict := Measure.restrict_eq_self_of_ae_mem hLowAE
      calc
        b.η = b.η.restrict (SKSharp.Thermal.cutoffBand (2 * v₀)) := hRestrict.symm
        _ ≤ (freeMeasure D).restrict (SKSharp.Thermal.cutoffBand (2 * v₀)) :=
          Measure.restrict_mono le_rfl hEtaFree
    have _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
    have hIntFree := SKSharp.Energy.physicalThermalSquare_integrable D hN hρpos (freeMeasure D)
    have hIntTail := hIntFree.restrict (s := SKSharp.Thermal.cutoffBand (2 * v₀))
    have hIntEta := hIntFree.mono_measure (hη.trans hEtaFree)
    have hIntBound : (∫ q, physicalThermalSquare D q ∂η) ≤
        (∫ q in SKSharp.Thermal.cutoffBand (2 * v₀),
          physicalThermalSquare D q ∂freeMeasure D) := by
      exact integral_mono_measure (hη.trans hTailDom)
        (.of_forall fun q => (SKSharp.Energy.physicalThermalSquare_mem D q).1) hIntTail
    have hTailBound : (∫ q in SKSharp.Thermal.cutoffBand (2 * v₀),
        physicalThermalSquare D q ∂freeMeasure D) ≤
        K * (1 + Real.log (1 / v₀)) /
          (clockMass D.N D.β D.ρ * v₀) := by
      exact htail
    have hLog := twigThermLogBound hA hCcdf hv b.floor
    have hL : 0 ≤ 1 + Real.log b.A := by
      linarith [Real.log_nonneg hA]
    have hDen : 0 < clockMass D.N D.β D.ρ * b.v :=
      mul_pos (mul_pos (Nat.cast_pos.mpr D.positiveSize)
        (mul_pos (sq_pos_of_pos D.positiveBeta) hρpos)) hv
    have hPayBound : K * (1 + Real.log (1 / v₀)) /
        (clockMass D.N D.β D.ρ * v₀) ≤ C * (1 + Real.log b.A) /
          (clockMass D.N D.β D.ρ * b.v) := by
      have hlog' := mul_le_mul_of_nonneg_left hLog hK.le
      have hconst : 4 * Ccdf * K * (4 + Real.log (4 * Ccdf)) ≤ C := by
        unfold C C₀
        exact le_max_right _ _
      have hNumer : 4 * Ccdf * K * (1 + Real.log (1 / v₀)) ≤
          C * (1 + Real.log b.A) := by
        calc
          _ ≤ 4 * Ccdf * K * ((4 + Real.log (4 * Ccdf)) * (1 + Real.log b.A)) :=
            mul_le_mul_of_nonneg_left hLog (by positivity)
          _ ≤ C * (1 + Real.log b.A) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hconst hL
      have hEq : K * (1 + Real.log (1 / v₀)) /
          (clockMass D.N D.β D.ρ * v₀) =
          (4 * Ccdf * K * (1 + Real.log (1 / v₀))) /
            (clockMass D.N D.β D.ρ * b.v) := by
        dsimp [v₀]
        field_simp
      rw [hEq]
      exact div_le_div_of_nonneg_right hNumer hDen.le
    have hList : SKSharp.UpperFlank.listAbs η (physicalThermalSquare D) =
        ∫ q, physicalThermalSquare D q ∂η := by
      unfold SKSharp.UpperFlank.listAbs
      apply integral_congr_ae
      exact Eventually.of_forall fun q => abs_of_nonneg
        (SKSharp.Energy.physicalThermalSquare_mem D q).1
    refine ⟨hIntEta, ?_⟩
    rw [hList]
    change (∫ q, physicalThermalSquare D q ∂η) ≤
      C * (1 + Real.log b.A) / (b.M * b.v)
    exact (hIntBound.trans (hTailBound.trans hPayBound))
  exact ⟨C, hC, hOften⟩

end SKSharp.Short.Proofs
