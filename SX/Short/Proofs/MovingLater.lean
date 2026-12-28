module
public import SX.Short.Statements.MovingPrices

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem tail_absorb {K₁ G E A q r : ℝ} (hK₁ : 0 ≤ K₁) (hG : 1 ≤ G) (hq : 1 ≤ q)
    (hA : 1 ≤ A) (hr0 : 0 < r) (hr1 : r ≤ 1) (hEG : 4 * (K₁ + 2) * G ≤ E) :
    K₁ * G * q * A ^ 4 * r ^ 2 + 2 * r ^ (23/10 : ℝ) ≤ E * (A ^ 2000 * q ^ 200) * r ^ 2 / 4 := by
  have hX1 : 1 ≤ A ^ 2000 * q ^ 200 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) (one_le_pow₀ hq)
  have hX0 : 0 ≤ A ^ 2000 * q ^ 200 := zero_le_one.trans hX1
  have hGX : 1 ≤ G * (A ^ 2000 * q ^ 200) := one_le_mul_of_one_le_of_one_le hG hX1
  have hK : 0 ≤ K₁ * G := mul_nonneg hK₁ (zero_le_one.trans hG)
  have hqA : q * A ^ 4 ≤ A ^ 2000 * q ^ 200 := by
    have h1 : q ≤ q ^ 200 := le_self_pow₀ hq (by norm_num)
    have h2 : A ^ 4 ≤ A ^ 2000 := pow_le_pow_right₀ hA (by norm_num)
    have h3 : q * A ^ 4 ≤ q ^ 200 * A ^ 2000 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [mul_comm (q ^ 200) (A ^ 2000)]
  have h1 : K₁ * G * q * A ^ 4 ≤ K₁ * G * (A ^ 2000 * q ^ 200) := by
    calc K₁ * G * q * A ^ 4 = K₁ * G * (q * A ^ 4) := by ring
      _ ≤ K₁ * G * (A ^ 2000 * q ^ 200) := mul_le_mul_of_nonneg_left hqA hK
  have hEX : 4 * (K₁ + 2) * G * (A ^ 2000 * q ^ 200) ≤ E * (A ^ 2000 * q ^ 200) :=
    mul_le_mul_of_nonneg_right hEG hX0
  have key : K₁ * G * q * A ^ 4 + 2 ≤ E * (A ^ 2000 * q ^ 200) / 4 := by
    linarith [h1, hEX, hGX]
  have hr23 : r ^ (23/10 : ℝ) ≤ r ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num : (2:ℝ) ≤ 23/10)).trans_eq
      (Real.rpow_two r)
  have hfin := mul_le_mul_of_nonneg_right key (sq_nonneg r)
  linarith [hfin, hr23]

private theorem budget_absorb {Cc T p ℓ N G q r A : ℝ} (hCc : 0 ≤ Cc) (hT : 0 ≤ T)
    (hℓ : 0 ≤ ℓ) (hp : 1 ≤ p) (hN : 0 ≤ N) (hq : 0 ≤ q) (hpN : p * N ≤ G) :
    (16 * p * 0 + 16 * Cc * T * Real.sqrt p + 32 * Cc * p * ℓ) * q * N * r ^ 2 * A ^ 4 ≤
      (16 * Cc * T + 32 * Cc * ℓ) * G * q * A ^ 4 * r ^ 2 := by
  have hsq : Real.sqrt p ≤ p := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h16 : 0 ≤ 16 * Cc * T := mul_nonneg (mul_nonneg (by norm_num) hCc) hT
  have hK : 0 ≤ 16 * Cc * T + 32 * Cc * ℓ :=
    add_nonneg h16 (mul_nonneg (mul_nonneg (by norm_num) hCc) hℓ)
  have hbr : 16 * Cc * T * Real.sqrt p + 32 * Cc * p * ℓ ≤ (16 * Cc * T + 32 * Cc * ℓ) * p := by
    have h := mul_le_mul_of_nonneg_left hsq h16
    nlinarith [h]
  have hQ : 0 ≤ q * N * r ^ 2 * A ^ 4 :=
    mul_nonneg (mul_nonneg (mul_nonneg hq hN) (sq_nonneg r)) (by positivity)
  calc (16 * p * 0 + 16 * Cc * T * Real.sqrt p + 32 * Cc * p * ℓ) * q * N * r ^ 2 * A ^ 4
      = (16 * Cc * T * Real.sqrt p + 32 * Cc * p * ℓ) * (q * N * r ^ 2 * A ^ 4) := by ring
    _ ≤ ((16 * Cc * T + 32 * Cc * ℓ) * p) * (q * N * r ^ 2 * A ^ 4) :=
        mul_le_mul_of_nonneg_right hbr hQ
    _ = (16 * Cc * T + 32 * Cc * ℓ) * (p * N) * (q * r ^ 2 * A ^ 4) := by ring
    _ ≤ (16 * Cc * T + 32 * Cc * ℓ) * G * (q * r ^ 2 * A ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpN hK)
          (mul_nonneg (mul_nonneg hq (sq_nonneg r)) (by positivity))
    _ = (16 * Cc * T + 32 * Cc * ℓ) * G * q * A ^ 4 * r ^ 2 := by ring

private theorem price_mul_le (j M : ℕ) :
    (2:ℝ) ^ (j * M) * (M:ℝ) ≤ (2:ℝ) ^ ((j + 1) * M) := by
  have h1 : (M:ℝ) ≤ (2:ℝ) ^ M := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (2:ℝ) ^ ((j + 1) * M) = (2:ℝ) ^ (j * M) * (2:ℝ) ^ M := by
    rw [← pow_add]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

public theorem MovingLater : SKSharp.MovingLaterStatement := by
  unfold SKSharp.MovingLaterStatement SKSharp.MotionStep
  intro Z _ s j

  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 16 * SKSharp.Motion.C s *
      SKSharp.UpperFlank.triangleDepthConstant + 32 * SKSharp.Motion.C s * (j:ℝ) :=
    ⟨_, rfl⟩
  have hCc : 0 ≤ SKSharp.Motion.C s := by
    unfold SKSharp.Motion.C
    positivity
  have hT0 : 0 ≤ SKSharp.UpperFlank.triangleDepthConstant := by
    unfold SKSharp.UpperFlank.triangleDepthConstant
    positivity
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCc) hT0)
      (mul_nonneg (mul_nonneg (by norm_num) hCc) (Nat.cast_nonneg j))
  obtain ⟨M0, hm⟩ := pow_unbounded_of_one_lt (4 * (K₁ + 2)) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (j + 1 + M0)] with k hk
  refine Filter.Eventually.of_forall (fun n x hkA u _ f w hw hF => ?_)
  obtain ⟨hg, ht⟩ := hF
  have hg' : SKSharp.Motion.Geometry u w j := hg
  unfold SKSharp.Motion.triangle at ht
  unfold SKSharp.Motion.later SKSharp.Motion.paid
  intro hpos θ
  have hN : 1 ≤ x.D.N := by
    rw [f.size]
    omega
  have hr0 : 0 < x.r := SKSharp.radius_pos (by omega)
  have hr1 : x.r ≤ 1 := SKSharp.radius_le (by omega)
  have hA1 : 1 ≤ x.A := x.one
  have hv : 0 < x.v := SKUpper.Geometry.bandValue_pos x.D x.i
  have hβ : 1 ≤ s.β := s.beta.le
  have hC₀ : 0 ≤ SKSharp.Sides.price w.length j := (SKSharp.Sides.price_pos _ _).le
  have hS := SKSharp.UpperFlank.short_normalized_derivative_schedule (β := s.β) (r := x.r)
    (A := x.A) (v := x.v) (C := SKSharp.Motion.C s) (R := 0)
    (C₀ := SKSharp.Sides.price w.length j) (D := (j:ℝ))
    (c := SKSharp.Sides.price w.length j) (K := 1) (X := u.χ.real Set.univ)
    (Y := (SKSharp.Motion.band x).real Set.univ) (D₀ := SKSharp.Motion.D₀ x j)
    hβ hr0 hr1 hA1 hv hCc (le_refl 0) hC₀ zero_le_one (by norm_num) measureReal_nonneg
    hg'.mass hg'.bandMass (by unfold SKSharp.Motion.D₀; positivity) (Nat.cast_nonneg j) le_rfl
    u.j w.length hg'.rsmall
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (2:ℝ) ^ ((j + 1) * (w.length + 1) ^ 2) := ⟨_, rfl⟩
  have hbound : SKSharp.Motion.budget u w j / SKSharp.Motion.scale u w ≤
      K₁ * G * ((u.j:ℝ) + 1) * x.A ^ 4 * x.r ^ 2 := by
    refine (le_of_eq ?_).trans (hS.trans ?_)
    · simp only [SKSharp.Motion.budget, SKSharp.Motion.C₀, SKSharp.Motion.scale,
        SKSharp.Motion.rate, SKSharp.Motion.span, hpos.ne', ↓reduceIte, mul_one, div_one]
    · have hp1 : 1 ≤ SKSharp.Sides.price w.length j := by
        unfold SKSharp.Sides.price
        exact one_le_pow₀ (by norm_num)
      have hpN : SKSharp.Sides.price w.length j * ((w.length:ℝ) + 1) ^ 2 ≤ G := by
        have h := price_mul_le j ((w.length + 1) ^ 2)
        unfold SKSharp.Sides.price
        rw [hG]
        push_cast at h ⊢
        exact h
      rw [hK₁]
      exact budget_absorb hCc hT0 (Nat.cast_nonneg j) hp1 (by positivity)
        (by positivity) hpN
  have hG1 : 1 ≤ G := by
    rw [hG]
    exact one_le_pow₀ (by norm_num)
  have hexp : (j + 1) * (w.length + 1) ^ 2 + M0 ≤ k * (w.length + 1) ^ 2 := by
    have hM : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h1 := Nat.mul_le_mul hk (le_refl ((w.length + 1) ^ 2))
    nlinarith [h1, hM]
  have hEG : 4 * (K₁ + 2) * G ≤ (2:ℝ) ^ (k * (w.length + 1) ^ 2) := by
    rw [hG]
    have hpow : (2:ℝ) ^ ((j + 1) * (w.length + 1) ^ 2) * (2:ℝ) ^ M0 ≤
        (2:ℝ) ^ (k * (w.length + 1) ^ 2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp
    calc 4 * (K₁ + 2) * (2:ℝ) ^ ((j + 1) * (w.length + 1) ^ 2)
        ≤ (2:ℝ) ^ M0 * (2:ℝ) ^ ((j + 1) * (w.length + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hm.le (by positivity)
      _ = (2:ℝ) ^ ((j + 1) * (w.length + 1) ^ 2) * (2:ℝ) ^ M0 := mul_comm _ _
      _ ≤ (2:ℝ) ^ (k * (w.length + 1) ^ 2) := hpow
  have hq1 : 1 ≤ (u.j:ℝ) + 1 := by
    have := (Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)
    linarith
  have htail := tail_absorb hK₁0 hG1 hq1 hA1 hr0 hr1 hEG
  have hsc : u.scaled k w.length = (2:ℝ) ^ (k * (w.length + 1) ^ 2) *
      (x.A ^ 2000 * ((u.j:ℝ) + 1) ^ 200) * x.r ^ 2 / 4 := by
    unfold SKSharp.ShortRun.scaled SKSharp.ShortRun.Dm SKSharp.UpperFlank.shortEnvelope
      SKSharp.UpperFlank.shortPolynomial
    simp only [hpos.ne', ↓reduceIte]
  obtain ⟨h1, h2⟩ := ht θ
  refine ⟨h1, h2.trans ?_⟩
  rw [hsc]
  linarith [hbound, htail]

end SKSharp.Short.Proofs
