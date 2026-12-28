module
public import SX.Short.Statements.GrowthThermal

namespace SKSharp.Short.Proofs

set_option maxHeartbeats 400000

open SKSharp SKSharp.Energy SKSharp.UpperFlank SKSharp.Heat SKSharp.Thermal

private lemma cut_eq (s : UpperWeightedScales) (A : ℝ) :
    s.cutoff A = (s.cutoffFactor * A ^ 2)⁻¹ := rfl

private lemma div_cut (s : UpperWeightedScales) (A x : ℝ) :
    x / s.cutoff A = x * (s.cutoffFactor * A ^ 2) := by
  rw [cut_eq, div_eq_mul_inv, inv_inv]

private lemma div_cut_sq (s : UpperWeightedScales) (A x g : ℝ) :
    x / (g * s.cutoff A ^ 2) = x * (g⁻¹ * (s.cutoffFactor * A ^ 2) ^ 2) := by
  rw [cut_eq, div_eq_mul_inv, inv_pow, mul_inv, inv_inv]

private lemma scoreTail_form (s : UpperWeightedScales) (B : ℝ) :
    s.scoreTail B = s.score * s.cutoffFactor * B ^ 2 := by
  unfold UpperWeightedScales.scoreTail
  rw [div_cut]
  ring

private lemma tail_form (s : UpperWeightedScales) (B : ℝ) :
    s.tail B = s.longitudinal * s.cutoffFactor ^ 2 * B ^ 4 := by
  unfold UpperWeightedScales.tail
  rw [cut_eq, inv_pow, div_inv_eq_mul]
  ring

private lemma EC_form (s : UpperWeightedScales) (A B T : ℝ) :
    weightedThermalEConstant s.β (s.cutoff A) s.cdfLower s.cdfUpper B T =
      4 * s.β ^ 2 * (17280 * B / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor) * A ^ 2
        + scalarFieldSquareConstant s.β * T := by
  unfold weightedThermalEConstant
  rw [div_cut]
  ring

private lemma sqrt_le_of_sq {x M : ℝ} (hM : 0 ≤ M) (hx : x ≤ M ^ 2) : √x ≤ M :=
  (Real.sqrt_le_sqrt hx).trans (le_of_eq (Real.sqrt_sq hM))

private lemma sqrt_quartic {Q A c x : ℝ} (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hc : 0 ≤ c)
    (hx : x ≤ c * Q ^ 2 * A ^ 4) : √x ≤ (c + 1) * Q * A ^ 2 := by
  have hc1 : c ≤ (c + 1) ^ 2 := by nlinarith
  have hnn : 0 ≤ (c + 1) * Q * A ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg A)
  refine sqrt_le_of_sq hnn (le_trans hx ?_)
  have hQ2 : (0:ℝ) ≤ Q ^ 2 := sq_nonneg Q
  have hA4 : (0:ℝ) ≤ A ^ 4 := by positivity
  calc c * Q ^ 2 * A ^ 4 ≤ (c + 1) ^ 2 * Q ^ 2 * A ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hQ2) hA4
    _ = ((c + 1) * Q * A ^ 2) ^ 2 := by ring

private lemma rpow_le_six {A : ℝ} (hA : 1 ≤ A) : A ^ (11 / 2 : ℝ) ≤ A ^ 6 := by
  have h := Real.rpow_le_rpow_of_exponent_le hA (show (11 / 2 : ℝ) ≤ ((6 : ℕ) : ℝ) by norm_num)
  rwa [Real.rpow_natCast] at h

private lemma two_le_rpow {A : ℝ} (hA : 1 ≤ A) : A ^ 2 ≤ A ^ (5 / 2 : ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_le hA (show ((2 : ℕ) : ℝ) ≤ (5 / 2 : ℝ) by norm_num)
  rwa [Real.rpow_natCast] at h

private lemma rpow_five_half_sq {A : ℝ} (hA : 0 ≤ A) : (A ^ (5 / 2 : ℝ)) ^ 2 = A ^ 5 := by
  have e : (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast (A ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hA, e, Real.rpow_natCast]

private lemma fine_le {A : ℝ} (hA : 1 ≤ A) : fineDensity A 1 ≤ 4 * A ^ 2 := by
  unfold fineDensity
  rw [Real.sqrt_one, mul_one]
  have h := Real.rpow_le_rpow_of_exponent_le hA (show (51 / 50 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)
  rw [Real.rpow_natCast] at h
  linarith

private lemma kw_nonneg (s : UpperWeightedScales) (hs : s.Positive) :
    0 ≤ 4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)
      + scalarFieldSquareConstant s.β := by
  have hcf : 0 ≤ s.cutoffFactor := zero_le_one.trans hs.cutoffFactor
  have h1 : (0:ℝ) ≤ 2 * s.cdfUpper * s.cutoffFactor :=
    mul_nonneg (mul_nonneg (by norm_num) hs.cdfUpper) hcf
  have h2 : (0:ℝ) ≤ 4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have h3 : (0:ℝ) ≤ scalarFieldSquareConstant s.β := by
    unfold scalarFieldSquareConstant; positivity
  exact add_nonneg (mul_nonneg h2 h1) h3

private lemma WE_bound (s : UpperWeightedScales) (hs : s.Positive) {A Q B T : ℝ}
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hB0 : 0 ≤ B) (hBQ : B ≤ Q) (hT0 : 0 ≤ T)
    (hTQ : T ≤ Q * A ^ 6) :
    0 ≤ weightedThermalEConstant s.β (s.cutoff A) s.cdfLower s.cdfUpper B T ∧
    weightedThermalEConstant s.β (s.cutoff A) s.cdfLower s.cdfUpper B T ≤
      (4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)
        + scalarFieldSquareConstant s.β) * Q * A ^ 6 := by
  have hcf : 0 ≤ s.cutoffFactor := zero_le_one.trans hs.cutoffFactor
  have h1 : (0:ℝ) ≤ 2 * s.cdfUpper * s.cutoffFactor :=
    mul_nonneg (mul_nonneg (by norm_num) hs.cdfUpper) hcf
  have h2 : (0:ℝ) ≤ 4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) :=
    mul_nonneg (by positivity) (by positivity)
  have hc0 : 0 ≤ 4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor) :=
    mul_nonneg h2 h1
  have hsf : 0 ≤ scalarFieldSquareConstant s.β := by
    unfold scalarFieldSquareConstant; positivity
  have hcoef : 0 ≤ 4 * s.β ^ 2 * (17280 * B / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hB0) (sq_nonneg _))) h1
  have hcoefB : 4 * s.β ^ 2 * (17280 * B / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)
      ≤ (4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)) * Q := by
    have e : 4 * s.β ^ 2 * (17280 * B / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)
        = (4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)) * B := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hBQ hc0
  have hA2 : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA (by norm_num)
  have hcQ : 0 ≤ (4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2) * (2 * s.cdfUpper * s.cutoffFactor)) * Q :=
    mul_nonneg hc0 (by linarith)
  rw [EC_form s A B T]
  refine ⟨add_nonneg (mul_nonneg hcoef (sq_nonneg A)) (mul_nonneg hsf hT0), ?_⟩
  refine le_trans (add_le_add (le_trans (mul_le_mul_of_nonneg_right hcoefB (sq_nonneg A))
    (mul_le_mul_of_nonneg_left hA2 hcQ)) (mul_le_mul_of_nonneg_left hTQ hsf)) (le_of_eq (by ring))

private lemma WL_bound (s : UpperWeightedScales) (hs : s.Positive) :
    ∃ wl : ℝ, 0 ≤ wl ∧ ∀ A Q C : ℝ, 1 ≤ A → 1 ≤ Q → 0 ≤ C → C ≤ Q →
      0 ≤ weightedThermalLConstant s.β C (s.β ^ 2) s.variation (fineDensity A 1) (s.tail A)
          (s.scoreTail A) 1 ∧
      weightedThermalLConstant s.β C (s.β ^ 2) s.variation (fineDensity A 1) (s.tail A)
          (s.scoreTail A) 1 ≤ wl * Q * A ^ 2 := by
  have hcf : 0 ≤ s.cutoffFactor := zero_le_one.trans hs.cutoffFactor
  have hσ : 0 ≤ s.score * s.cutoffFactor := mul_nonneg hs.score.le hcf
  have hLC : 0 ≤ s.longitudinal * s.cutoffFactor ^ 2 :=
    mul_nonneg hs.longitudinal.le (sq_nonneg _)
  have hτ : 0 ≤ 1 + 4 * signedTripleConstant s.β := by
    unfold signedTripleConstant scalarFieldSquareConstant; positivity
  have hK : 0 ≤ s.variation := hs.variation.le
  have hβ2 : 0 ≤ s.β ^ 2 := sq_nonneg _
  refine ⟨24 * s.variation ^ 2 * (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1) + 1
      + s.variation / 2 * ((48 * (s.score * s.cutoffFactor) + 256 * s.β ^ 2) + 1)
      + (1 + 4 * signedTripleConstant s.β) * ((2 * (s.longitudinal * s.cutoffFactor ^ 2)
          + 4 * s.β ^ 2) + 1), ?_, ?_⟩
  · have t1 : 0 ≤ 24 * s.variation ^ 2 * (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1) :=
      mul_nonneg (by positivity) (by linarith)
    have t2 : 0 ≤ s.variation / 2 * ((48 * (s.score * s.cutoffFactor) + 256 * s.β ^ 2) + 1) :=
      mul_nonneg (div_nonneg hK (by norm_num)) (by linarith)
    have t3 : 0 ≤ (1 + 4 * signedTripleConstant s.β)
        * ((2 * (s.longitudinal * s.cutoffFactor ^ 2) + 4 * s.β ^ 2) + 1) :=
      mul_nonneg hτ (by linarith)
    linarith
  intro A Q C hA hQ hC0 hCQ
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hA2 : A ^ 2 ≤ A ^ 4 := pow_le_pow_right₀ hA (by norm_num)
  have hA4 : 0 ≤ A ^ 4 := by positivity
  have hA4' : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hQ2 : Q ≤ Q ^ 2 := by nlinarith
  have hq2 : (1:ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ
  have hQ2A : 1 ≤ Q ^ 2 * A ^ 4 := by nlinarith
  have hQA4 : 1 ≤ Q * A ^ 4 := by nlinarith
  have hσA : 0 ≤ s.score * s.cutoffFactor * A ^ 2 := mul_nonneg hσ (sq_nonneg A)
  have hR := fine_le hA
  have hpay : SKSharp.Moving.payment C (s.β ^ 2) (fineDensity A 1) (s.score * s.cutoffFactor * A ^ 2) 1
      ≤ (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1) * Q * A ^ 4 := by
    unfold SKSharp.Moving.payment
    have h1 : (C + fineDensity A 1) * (s.score * s.cutoffFactor * A ^ 2) ≤
        (Q + 4 * A ^ 2) * (s.score * s.cutoffFactor * A ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hσA
    have h2 : (Q + 4 * A ^ 2) * (s.score * s.cutoffFactor * A ^ 2) ≤
        5 * (s.score * s.cutoffFactor) * Q * A ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hA2 (mul_nonneg hQ0 hσ),
        mul_le_mul_of_nonneg_left hQ0 hA4]
    nlinarith [mul_le_mul_of_nonneg_left hQA4 hβ2]
  have hx1 : s.variation ^ 2 * (24 * SKSharp.Moving.payment C (s.β ^ 2) (fineDensity A 1)
      (s.score * s.cutoffFactor * A ^ 2) 1)
      ≤ (24 * s.variation ^ 2 * (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1))
        * Q ^ 2 * A ^ 4 := by
    have hpay24 := mul_le_mul_of_nonneg_left hpay (by norm_num : (0:ℝ) ≤ 24)
    have hstep := mul_le_mul_of_nonneg_left hpay24 (sq_nonneg s.variation)
    have hM : 0 ≤ 24 * s.variation ^ 2 * (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1)
        * A ^ 4 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hA4
    nlinarith [hstep, mul_le_mul_of_nonneg_left hQ2 hM]
  have hx2 : (C + 1) * (24 * (s.score * s.cutoffFactor * A ^ 2)) + 16 ^ 2 * s.β ^ 2
      ≤ (48 * (s.score * s.cutoffFactor) + 256 * s.β ^ 2) * Q ^ 2 * A ^ 4 := by
    have hA24 : 0 ≤ 24 * (s.score * s.cutoffFactor * A ^ 2) :=
      mul_nonneg (by norm_num) hσA
    have h2a : (C + 1) * (24 * (s.score * s.cutoffFactor * A ^ 2))
        ≤ (2 * Q) * (24 * (s.score * s.cutoffFactor * A ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hA24
    have h2b : Q * (s.score * s.cutoffFactor) * A ^ 2 ≤ Q * (s.score * s.cutoffFactor) * A ^ 4 :=
      mul_le_mul_of_nonneg_left hA2 (mul_nonneg hQ0 hσ)
    have h2c : Q * (s.score * s.cutoffFactor) * A ^ 4
        ≤ Q ^ 2 * (s.score * s.cutoffFactor) * A ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ2 hσ) hA4
    have h2d : 16 ^ 2 * s.β ^ 2 * 1 ≤ 16 ^ 2 * s.β ^ 2 * (Q ^ 2 * A ^ 4) :=
      mul_le_mul_of_nonneg_left hQ2A (mul_nonneg (by norm_num) hβ2)
    nlinarith [h2a, h2b, h2c, h2d]
  have hx3 : (C + 1) * (s.longitudinal * s.cutoffFactor ^ 2 * A ^ 4) + 4 * s.β ^ 2
      ≤ (2 * (s.longitudinal * s.cutoffFactor ^ 2) + 4 * s.β ^ 2) * Q ^ 2 * A ^ 4 := by
    have h3a : (C + 1) * ((s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4)
        ≤ (2 * Q) * ((s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hLC hA4)
    have h3b : (2 * Q) * ((s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4)
        ≤ (2 * Q ^ 2) * ((s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hLC hA4)
    have h3c : 4 * s.β ^ 2 * 1 ≤ 4 * s.β ^ 2 * (Q ^ 2 * A ^ 4) :=
      mul_le_mul_of_nonneg_left hQ2A (mul_nonneg (by norm_num) hβ2)
    nlinarith [h3a, h3b, h3c]
  have hc1 : 0 ≤ 24 * s.variation ^ 2 * (500 * (s.score * s.cutoffFactor) + 1800 * s.β ^ 2 + 1) :=
    mul_nonneg (by positivity) (by linarith)
  have hc2 : 0 ≤ 48 * (s.score * s.cutoffFactor) + 256 * s.β ^ 2 := by linarith
  have hc3 : 0 ≤ 2 * (s.longitudinal * s.cutoffFactor ^ 2) + 4 * s.β ^ 2 := by linarith
  have b1 := sqrt_quartic hA hQ hc1 hx1
  have b2 := sqrt_quartic hA hQ hc2 hx2
  have b3 := sqrt_quartic hA hQ hc3 hx3
  unfold weightedThermalLConstant
  rw [scoreTail_form s A, tail_form s A]
  refine ⟨?_, ?_⟩
  · exact add_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (div_nonneg hK (by norm_num)) (Real.sqrt_nonneg _)))
      (mul_nonneg hτ (Real.sqrt_nonneg _))
  · refine le_trans (add_le_add (add_le_add b1
      (mul_le_mul_of_nonneg_left b2 (div_nonneg hK (by norm_num)))) (mul_le_mul_of_nonneg_left b3 hτ))
      (le_of_eq (by ring))

private lemma total_eq (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) :
    s.total d k A = 2 * ((s.error d k A + s.β ^ 2 * weightedThermalEConstant s.β (s.cutoff A)
        s.cdfLower s.cdfUpper (√(s.side k)) (s.trace d A)) * (s.gap⁻¹ * s.cutoffFactor ^ 2 * A ^ 4)
      + ((s.slope d k A + s.β ^ 2 * weightedThermalLConstant s.β
        (SKSharp.Sides.price d s.budgetOrder) (s.β ^ 2) s.variation (fineDensity A 1) (s.tail A)
        (s.scoreTail A) 1) * (s.gap⁻¹ * s.cutoffFactor ^ 2 * A ^ 4)) ^ 2) + 1 := by
  unfold UpperWeightedScales.total weightedThermalConstant
  simp only [div_cut_sq]
  ring

private lemma alg_final (X Y g x1 y1 A Q : ℝ) (hg : 0 ≤ g) (hx1 : 0 ≤ x1)
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hX0 : 0 ≤ X) (hXb : X ≤ x1 * Q * A ^ 6)
    (hY0 : 0 ≤ Y) (hYb : Y ≤ y1 * Q * A ^ (5 / 2 : ℝ)) :
    0 ≤ 2 * (X * (g * A ^ 4) + (Y * (g * A ^ 4)) ^ 2) + 1 ∧
      2 * (X * (g * A ^ 4) + (Y * (g * A ^ 4)) ^ 2) + 1 ≤
        (2 * x1 * g + 2 * y1 ^ 2 * g ^ 2 + 1) * Q ^ 2 * A ^ 13 := by
  have hA0 : 0 ≤ A := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hgA : 0 ≤ g * A ^ 4 := mul_nonneg hg (pow_nonneg hA0 4)
  have hY2 : Y * Y ≤ (y1 * Q * A ^ (5 / 2 : ℝ)) * (y1 * Q * A ^ (5 / 2 : ℝ)) :=
    mul_self_le_mul_self hY0 hYb
  have h5 : (A ^ (5 / 2 : ℝ)) ^ 2 = A ^ 5 := rpow_five_half_sq hA0
  have hXg : X * (g * A ^ 4) ≤ x1 * Q * A ^ 6 * (g * A ^ 4) :=
    mul_le_mul_of_nonneg_right hXb hgA
  have hYg : (Y * (g * A ^ 4)) ^ 2 ≤
      ((y1 * Q * A ^ (5 / 2 : ℝ)) * (y1 * Q * A ^ (5 / 2 : ℝ))) * (g * A ^ 4) ^ 2 := by
    have e : (Y * (g * A ^ 4)) ^ 2 = (Y * Y) * (g * A ^ 4) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hY2 (sq_nonneg _)
  have eX : x1 * Q * A ^ 6 * (g * A ^ 4) = (x1 * g) * (Q * A ^ 10) := by ring
  have eY : ((y1 * Q * A ^ (5 / 2 : ℝ)) * (y1 * Q * A ^ (5 / 2 : ℝ))) * (g * A ^ 4) ^ 2
      = (y1 ^ 2 * g ^ 2) * (Q ^ 2 * A ^ 13) := by
    have e1 : (y1 * Q * A ^ (5 / 2 : ℝ)) * (y1 * Q * A ^ (5 / 2 : ℝ))
        = (y1 ^ 2 * Q ^ 2) * (A ^ (5 / 2 : ℝ)) ^ 2 := by ring
    rw [e1, h5]
    ring
  have hP1 : Q * A ^ 10 ≤ Q ^ 2 * A ^ 13 := by
    have hQ2 : Q ≤ Q ^ 2 := by nlinarith
    have hA10 : A ^ 10 ≤ A ^ 13 := pow_le_pow_right₀ hA (by norm_num)
    calc Q * A ^ 10 ≤ Q ^ 2 * A ^ 10 := mul_le_mul_of_nonneg_right hQ2 (pow_nonneg hA0 _)
      _ ≤ Q ^ 2 * A ^ 13 := mul_le_mul_of_nonneg_left hA10 (sq_nonneg Q)
  have hP2 : 1 ≤ Q ^ 2 * A ^ 13 := by
    have h1 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    have h2 : 1 ≤ A ^ 13 := one_le_pow₀ hA
    nlinarith
  have hxg : 0 ≤ x1 * g := mul_nonneg hx1 hg
  have h3 : (x1 * g) * (Q * A ^ 10) ≤ (x1 * g) * (Q ^ 2 * A ^ 13) :=
    mul_le_mul_of_nonneg_left hP1 hxg
  have eR : (2 * x1 * g + 2 * y1 ^ 2 * g ^ 2 + 1) * Q ^ 2 * A ^ 13
      = 2 * ((x1 * g) * (Q ^ 2 * A ^ 13)) + 2 * ((y1 ^ 2 * g ^ 2) * (Q ^ 2 * A ^ 13))
        + Q ^ 2 * A ^ 13 := by ring
  constructor
  · nlinarith [mul_nonneg hX0 hgA, sq_nonneg (Y * (g * A ^ 4))]
  · rw [eR]
    nlinarith [hXg, hYg, eX, eY, h3, hP2]

private lemma core_all (s : UpperWeightedScales) (hs : s.Positive) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (d k : ℕ) (Q A : ℝ), 1 ≤ A → 1 ≤ Q →
      s.side k ≤ Q → SKSharp.Sides.price d s.budgetOrder ≤ Q →
      SKSharp.Sides.price d s.traceOrder ≤ Q →
      0 ≤ s.error d k A → s.error d k A ≤ Q * A ^ 6 →
      0 ≤ s.slope d k A → s.slope d k A ≤ Q * A ^ (5 / 2 : ℝ) →
      0 ≤ s.total d k A ∧ s.total d k A ≤ G * Q ^ 2 * A ^ 13 := by
  obtain ⟨wl, hwl0, hWL⟩ := WL_bound s hs
  obtain ⟨Kw, hKw⟩ : ∃ K : ℝ, K = 4 * s.β ^ 2 * (17280 / s.cdfLower ^ 2)
      * (2 * s.cdfUpper * s.cutoffFactor) + scalarFieldSquareConstant s.β := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x : ℝ, x = 1 + s.β ^ 2 * Kw := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y : ℝ, y = 1 + s.β ^ 2 * wl := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = s.gap⁻¹ * s.cutoffFactor ^ 2 := ⟨_, rfl⟩
  have hKw0 : 0 ≤ Kw := by rw [hKw]; exact kw_nonneg s hs
  have hx10 : 0 ≤ x1 := by
    rw [hx1]; exact add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hKw0)
  have hy10 : 0 ≤ y1 := by
    rw [hy1]; exact add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hwl0)
  have hg0 : 0 ≤ g := by
    rw [hg]; exact mul_nonneg (inv_nonneg.2 hs.gap.le) (sq_nonneg _)
  refine ⟨2 * x1 * g + 2 * y1 ^ 2 * g ^ 2 + 1, ?_, ?_⟩
  · nlinarith [mul_nonneg hx10 hg0, mul_nonneg (sq_nonneg y1) (sq_nonneg g)]
  intro d k Q A hA hQ hside hBud hTr hE0 hE hL0 hL
  have hQ0 : 0 ≤ Q := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hQ2 : Q ≤ Q ^ 2 := by nlinarith
  have hB0 : 0 ≤ √(s.side k) := Real.sqrt_nonneg _
  have hBQ : √(s.side k) ≤ Q := sqrt_le_of_sq hQ0 (le_trans hside hQ2)
  have hT0 : 0 ≤ s.trace d A :=
    mul_nonneg (SKSharp.Sides.price_pos _ _).le (pow_nonneg hA0 _)
  have hTQ : s.trace d A ≤ Q * A ^ 6 := mul_le_mul_of_nonneg_right hTr (pow_nonneg hA0 _)
  obtain ⟨hWE0, hWE⟩ := WE_bound s hs hA hQ hB0 hBQ hT0 hTQ
  rw [← hKw] at hWE
  obtain ⟨hWL0, hWLb⟩ := hWL A Q (SKSharp.Sides.price d s.budgetOrder) hA hQ
    (SKSharp.Sides.price_pos _ _).le hBud
  obtain ⟨WEv, hWEv⟩ : ∃ v : ℝ, v = weightedThermalEConstant s.β (s.cutoff A) s.cdfLower
      s.cdfUpper (√(s.side k)) (s.trace d A) := ⟨_, rfl⟩
  obtain ⟨WLv, hWLv⟩ : ∃ v : ℝ, v = weightedThermalLConstant s.β
      (SKSharp.Sides.price d s.budgetOrder) (s.β ^ 2) s.variation (fineDensity A 1) (s.tail A)
      (s.scoreTail A) 1 := ⟨_, rfl⟩
  rw [← hWEv] at hWE0 hWE
  rw [← hWLv] at hWL0 hWLb
  have hXb : s.error d k A + s.β ^ 2 * WEv ≤ x1 * Q * A ^ 6 := by
    rw [hx1]
    refine le_trans (add_le_add hE (mul_le_mul_of_nonneg_left hWE (sq_nonneg s.β)))
      (le_of_eq (by ring))
  have hYb : s.slope d k A + s.β ^ 2 * WLv ≤ y1 * Q * A ^ (5 / 2 : ℝ) := by
    rw [hy1]
    refine le_trans (add_le_add hL (mul_le_mul_of_nonneg_left
      (le_trans hWLb (mul_le_mul_of_nonneg_left (two_le_rpow hA) (mul_nonneg hwl0 hQ0)))
      (sq_nonneg s.β))) (le_of_eq (by ring))
  have hX0 : 0 ≤ s.error d k A + s.β ^ 2 * WEv := add_nonneg hE0 (mul_nonneg (sq_nonneg _) hWE0)
  have hY0 : 0 ≤ s.slope d k A + s.β ^ 2 * WLv := add_nonneg hL0 (mul_nonneg (sq_nonneg _) hWL0)
  have hTot : s.total d k A = 2 * ((s.error d k A + s.β ^ 2 * WEv) * (g * A ^ 4)
      + ((s.slope d k A + s.β ^ 2 * WLv) * (g * A ^ 4)) ^ 2) + 1 := by
    rw [total_eq, ← hWEv, ← hWLv, ← hg]
  rw [hTot]
  exact alg_final _ _ g x1 y1 A Q hg0 hx10 hA hQ hX0 hXb hY0 hYb

public theorem GrowthTotalRates : SKSharp.GrowthTotalRatesStatement := by
  unfold SKSharp.GrowthTotalRatesStatement
  intro s hs J hSide hErr hSlope
  unfold SKSharp.GrowthDegree at hSide hErr hSlope ⊢
  obtain ⟨Ks, hKs⟩ := hSide
  obtain ⟨Ke, hKe⟩ := hErr
  obtain ⟨Kl, hKl⟩ := hSlope
  obtain ⟨G, hG0, hcore⟩ := core_all s hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt G (by norm_num : (1:ℝ) < 2)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max (max Ks Ke) (max Kl (max s.traceOrder s.budgetOrder)) :=
    ⟨_, rfl⟩
  have hKsN : Ks ≤ N := by
    rw [hN]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKeN : Ke ≤ N := by
    rw [hN]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKlN : Kl ≤ N := by
    rw [hN]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hTN : s.traceOrder ≤ N := by
    rw [hN]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hBN : s.budgetOrder ≤ N := by
    rw [hN]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hmono : ∀ a b e : ℕ, a ≤ b → SKSharp.Sides.price e a ≤ SKSharp.Sides.price e b := by
    intro a b e hab
    unfold SKSharp.Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hab)
  have hmul : ∀ a b e : ℕ,
      SKSharp.Sides.price e a * SKSharp.Sides.price e b = SKSharp.Sides.price e (a + b) := by
    intro a b e
    unfold SKSharp.Sides.price
    rw [← pow_add]
    congr 1
    ring
  have hone : ∀ e : ℕ, (1:ℝ) ≤ SKSharp.Sides.price e N := by
    intro e
    unfold SKSharp.Sides.price
    exact one_le_pow₀ (by norm_num)
  refine ⟨n + (N + N), ?_⟩
  intro d k hk A hA
  have hA0 : 0 ≤ A := by linarith
  have hQ1 := hone d
  have hsideK : s.side k ≤ SKSharp.Sides.price d Ks := by
    simpa using (hKs d k hk 1 le_rfl).2
  have hsideQ : s.side k ≤ SKSharp.Sides.price d N := le_trans hsideK (hmono Ks N d hKsN)
  have hEd := hKe d k hk A hA
  have hLd := hKl d k hk A hA
  have hEQ : s.error d k A ≤ SKSharp.Sides.price d N * A ^ 6 :=
    calc s.error d k A ≤ SKSharp.Sides.price d Ke * A ^ (11 / 2 : ℝ) := hEd.2
      _ ≤ SKSharp.Sides.price d N * A ^ (11 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hmono Ke N d hKeN) (Real.rpow_nonneg hA0 _)
      _ ≤ SKSharp.Sides.price d N * A ^ 6 :=
          mul_le_mul_of_nonneg_left (rpow_le_six hA) (by linarith)
  have hLQ : s.slope d k A ≤ SKSharp.Sides.price d N * A ^ (5 / 2 : ℝ) :=
    le_trans hLd.2 (mul_le_mul_of_nonneg_right (hmono Kl N d hKlN) (Real.rpow_nonneg hA0 _))
  obtain ⟨hT0, hTb⟩ := hcore d k (SKSharp.Sides.price d N) A hA hQ1 hsideQ
    (hmono _ N d hBN) (hmono _ N d hTN) hEd.1 hEQ hLd.1 hLQ
  have hpow : (2:ℝ) ^ n ≤ SKSharp.Sides.price d n := by
    have hnle : n ≤ n * (d + 1) ^ 2 := by
      have h1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
      calc n = n * 1 := (mul_one n).symm
        _ ≤ n * (d + 1) ^ 2 := Nat.mul_le_mul_left n h1
    unfold SKSharp.Sides.price
    exact pow_le_pow_right₀ (by norm_num) hnle
  have hGP : G ≤ SKSharp.Sides.price d n := le_trans hn.le hpow
  have hsqN : (SKSharp.Sides.price d N) ^ 2 = SKSharp.Sides.price d (N + N) := by
    rw [sq]; exact hmul N N d
  have hGQ : G * (SKSharp.Sides.price d N) ^ 2 ≤ SKSharp.Sides.price d (n + (N + N)) :=
    calc G * (SKSharp.Sides.price d N) ^ 2
        ≤ SKSharp.Sides.price d n * (SKSharp.Sides.price d N) ^ 2 :=
          mul_le_mul_of_nonneg_right hGP (sq_nonneg _)
      _ = SKSharp.Sides.price d n * SKSharp.Sides.price d (N + N) := by rw [hsqN]
      _ = SKSharp.Sides.price d (n + (N + N)) := hmul n (N + N) d
  have h13 : A ^ (13 : ℝ) = A ^ 13 := by exact_mod_cast Real.rpow_natCast A 13
  rw [h13]
  refine ⟨hT0, le_trans hTb ?_⟩
  exact mul_le_mul_of_nonneg_right hGQ (pow_nonneg hA0 13)

end SKSharp.Short.Proofs
