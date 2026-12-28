module
public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

private theorem poly_small (C K a : ℝ) (hC : 0 ≤ C) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ K * x ^ (-a) ≤ 1 := by
  have he : (0:ℝ) < a / 2 := by linarith
  have hb := (isLittleO_log_rpow_rpow_atTop K he).bound (c := 1 / (C + 1)) (by positivity)
  filter_upwards [hb, eventually_ge_atTop (3:ℝ)] with x hx hx3
  have hx0 : (0:ℝ) < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl1 : 0 ≤ Real.log x ^ K := Real.rpow_nonneg hL K
  have hp : 0 ≤ x ^ (a / 2) := Real.rpow_nonneg hx0.le _
  simp only [Real.norm_of_nonneg hl1, Real.norm_of_nonneg hp] at hx
  have hc : C * (1 / (C + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  have h1 : C * Real.log x ^ K ≤ x ^ (a / 2) := by
    calc C * Real.log x ^ K ≤ C * (1 / (C + 1) * x ^ (a / 2)) := mul_le_mul_of_nonneg_left hx hC
      _ = C * (1 / (C + 1)) * x ^ (a / 2) := by ring
      _ ≤ 1 * x ^ (a / 2) := mul_le_mul_of_nonneg_right hc hp
      _ = x ^ (a / 2) := one_mul _
  have h2 : x ^ (a / 2) * x ^ (-a) = x ^ (-(a / 2)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h3 : x ^ (-(a / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h4 : 0 ≤ x ^ (-a) := Real.rpow_nonneg hx0.le _
  calc C * Real.log x ^ K * x ^ (-a) ≤ x ^ (a / 2) * x ^ (-a) := mul_le_mul_of_nonneg_right h1 h4
    _ = x ^ (-(a / 2)) := h2
    _ ≤ 1 := h3

private theorem poly_small_nat (C K a : ℝ) (hC : 0 ≤ C) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, C * Real.log (N:ℝ) ^ K * (N:ℝ) ^ (-a) ≤ 1 :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (poly_small C K a hC ha)

private theorem poly_pow_small (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * x ^ (-a) ≤ 1 := by
  have h := (tendsto_rpow_neg_atTop ha).const_mul C
  rw [mul_zero] at h
  exact ((tendsto_order.1 h).2 1 one_pos).mono fun x hx => hx.le

private theorem poly_pow_small_nat (C a : ℝ) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, C * (N:ℝ) ^ (-a) ≤ 1 :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (poly_pow_small C a ha)

private theorem le_of_mul_rpow_le_one {u x a : ℝ} (hx : 0 < x) (h : u * x ^ (-a) ≤ 1) :
    u ≤ x ^ a := by
  have hm : x ^ (-a) * x ^ a = 1 := by
    rw [← Real.rpow_add hx]; simp
  have hp : 0 ≤ x ^ a := Real.rpow_nonneg hx.le a
  calc u = u * x ^ (-a) * x ^ a := by rw [mul_assoc, hm, mul_one]
    _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right h hp
    _ = x ^ a := one_mul _

private theorem mul_rpow_le_of_small {u r a b : ℝ} (hr : 0 < r) (h : u * r ^ a ≤ 1) :
    u * r ^ b ≤ r ^ (b - a) := by
  have e : r ^ a * r ^ (b - a) = r ^ b := by
    rw [← Real.rpow_add hr]; congr 1; ring
  calc u * r ^ b = u * r ^ a * r ^ (b - a) := by rw [mul_assoc, e]
    _ ≤ 1 * r ^ (b - a) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le _)
    _ = r ^ (b - a) := one_mul _

private theorem r_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : r = x ^ (-(1/5:ℝ))) (a : ℝ) :
    r ^ a = x ^ (-(a / 5)) := by
  rw [hr, ← Real.rpow_mul hx]; congr 1; ring

private theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  norm_num at h
  linarith

private theorem logSize_le {x : ℝ} (hx : 3 ≤ x) : 1 + Real.log (2 + x) ≤ 3 * Real.log x := by
  have h1 := one_le_log_of_three_le hx
  have h2 : Real.log (2 + x) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have h3 : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) (by linarith)
  have h4 := Real.log_two_lt_d9
  norm_num at h4
  linarith

private theorem ell_eq (N : ℕ) (hN : (3:ℝ) ≤ N) :
    SKSharp.BudgetScale.ell N = 1 + (1/5) * Real.log N := by
  unfold SKSharp.BudgetScale.ell SKSharp.radius
  rw [Real.log_rpow (by linarith)]
  ring

private theorem ell_bounds (N : ℕ) (hN : (3:ℝ) ≤ N) :
    0 ≤ SKSharp.BudgetScale.ell N ∧ SKSharp.BudgetScale.ell N ≤ 3 * Real.log N := by
  rw [ell_eq N hN]
  have h1 := one_le_log_of_three_le hN
  have h0 : 0 ≤ Real.log (N:ℝ) := by linarith
  constructor <;> linarith

private theorem radius_eq (N : ℕ) : SKSharp.radius N = (N:ℝ) ^ (-(1/5:ℝ)) := rfl

private theorem hardStart_eq (N : ℕ) : SKUpper.hardStart N = (N:ℝ) ^ (-(2/5:ℝ)) := by
  unfold SKUpper.hardStart SKUpper.endpointWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private theorem param_pow32 (N : ℕ) :
    SKSharp.LowerTruncation.parameter N ^ 32 = (N:ℝ) ^ (-(1/10:ℝ)) := by
  unfold SKSharp.LowerTruncation.parameter SKSharp.radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private theorem param_sq (N : ℕ) :
    SKSharp.LowerTruncation.parameter N ^ 2 = (N:ℝ) ^ (-(1/160:ℝ)) := by
  unfold SKSharp.LowerTruncation.parameter SKSharp.radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private theorem iv_bounds (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ0 : 0 ≤ D.ρ) (hρ1 : D.ρ ≤ 1/2) :
    0 ≤ SKUpper.incidentVariance D ∧ SKUpper.incidentVariance D ≤ D.β ^ 2 := by
  have hN' : (2:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast hN
  have hu0 : 0 ≤ ((D.N:ℝ) - 1) / D.N := div_nonneg (by linarith) (by linarith)
  have hu1 : ((D.N:ℝ) - 1) / D.N ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have ht0 : 0 ≤ SKUpper.oldTime D := by unfold SKUpper.oldTime; linarith
  have ht1 : SKUpper.oldTime D ≤ 1 := by unfold SKUpper.oldTime; linarith
  have heq : SKUpper.incidentVariance D =
      D.β ^ 2 * SKUpper.oldTime D * (((D.N:ℝ) - 1) / D.N) := by
    unfold SKUpper.incidentVariance; ring
  rw [heq]
  constructor
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) ht0) hu0
  · calc D.β ^ 2 * SKUpper.oldTime D * (((D.N:ℝ) - 1) / D.N)
        ≤ D.β ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht1 (sq_nonneg _)) hu1 hu0 (by positivity)
      _ = D.β ^ 2 := by ring

private theorem speed_bounds (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ0 : 0 ≤ D.ρ) (hρ1 : D.ρ ≤ 1/2) :
    0 ≤ SKUpper.scalarSpeed D ∧ SKUpper.scalarSpeed D ≤ 2 * D.β ^ 2 := by
  obtain ⟨h0, h1⟩ := iv_bounds D hN hρ0 hρ1
  have hf0 : 0 ≤ D.β ^ 2 * D.ρ := mul_nonneg (sq_nonneg _) hρ0
  have hf1 : D.β ^ 2 * D.ρ ≤ D.β ^ 2 := by nlinarith [sq_nonneg D.β]
  have hs : SKUpper.scalarSpeed D = D.β ^ 2 * D.ρ + SKUpper.incidentVariance D := rfl
  rw [hs]
  constructor <;> linarith

private theorem unw_alg (β s sq q F ν1 : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ β ^ 2)
    (hsq : 0 ≤ sq) (hq : 0 ≤ q) (hF : 0 ≤ F) (hν0 : 0 ≤ ν1) (hν1 : ν1 ≤ 1) :
    2 * s ^ 4 * ((1 + ν1) ^ 2 * (sq + 2 * q) + 10 * (1 + ν1) * F) ≤
      2 * β ^ 8 * (4 * (sq + 2 * q) + 20 * F) := by
  have hs4 : s ^ 4 ≤ β ^ 8 := by
    calc s ^ 4 ≤ (β ^ 2) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
      _ = β ^ 8 := by ring
  have hsq2 : 0 ≤ sq + 2 * q := by linarith
  have hT0 : 0 ≤ (1 + ν1) ^ 2 * (sq + 2 * q) + 10 * (1 + ν1) * F := by
    have a1 := mul_nonneg (sq_nonneg (1 + ν1)) hsq2
    have a2 := mul_nonneg (show (0:ℝ) ≤ 10 * (1 + ν1) by linarith) hF
    linarith
  have hA : (1 + ν1) ^ 2 * (sq + 2 * q) ≤ 4 * (sq + 2 * q) := by
    refine mul_le_mul_of_nonneg_right ?_ hsq2
    nlinarith
  have hB : 10 * (1 + ν1) * F ≤ 20 * F := by nlinarith
  calc 2 * s ^ 4 * ((1 + ν1) ^ 2 * (sq + 2 * q) + 10 * (1 + ν1) * F)
      ≤ 2 * β ^ 8 * ((1 + ν1) ^ 2 * (sq + 2 * q) + 10 * (1 + ν1) * F) :=
        mul_le_mul_of_nonneg_right (by linarith) hT0
    _ ≤ 2 * β ^ 8 * (4 * (sq + 2 * q) + 20 * F) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem unw_general (D : SKUpper.Trial) (J : ℝ) (hN : 2 ≤ D.N)
    (hρ0 : 0 ≤ D.ρ) (hρ1 : D.ρ ≤ 1/2) :
    SKSharp.Heat.Spine.unweightedPaid D J ≤
      2 * D.β ^ 8 * (4 * (Real.sqrt J + 2 * (2 / (D.N:ℝ)) ^ 4) +
        20 * ∫ q, SKSharp.Heat.Spine.fourthReplica D q ∂(SKUpper.freeMeasure D)) := by
  obtain ⟨h0, h1⟩ := iv_bounds D hN hρ0 hρ1
  have hq : ∀ q, 0 ≤ SKSharp.Heat.Spine.fourthReplica D q := fun q => by
    unfold SKSharp.Heat.Spine.fourthReplica
    exact integral_nonneg fun z => by positivity
  have hF : 0 ≤ ∫ q, SKSharp.Heat.Spine.fourthReplica D q ∂(SKUpper.freeMeasure D) :=
    integral_nonneg hq
  have hν0 : 0 ≤ (SKUpper.freeMeasure D).real univ := measureReal_nonneg
  have hν1 : (SKUpper.freeMeasure D).real univ ≤ 1 :=
    SKSharp.Heat.Spine.freeReal_mass D le_rfl
  have hLB : SKSharp.Heat.Spine.localBirthBudget D 1 0 1 J =
      Real.sqrt J + 2 * (2 / (D.N:ℝ)) ^ 4 := by
    simp [SKSharp.Heat.Spine.localBirthBudget, SKSharp.Heat.Spine.weightRestError,
      SKSharp.Heat.Spine.chargeRestOffset, SKSharp.Heat.Spine.oldRestOffset]
    ring
  have hRM : SKSharp.Heat.Spine.restMultiplier D 0 = 2 * SKUpper.incidentVariance D ^ 4 := by
    unfold SKSharp.Heat.Spine.restMultiplier; norm_num
  unfold SKSharp.Heat.Spine.unweightedPaid
  dsimp only
  rw [hLB, hRM]
  exact unw_alg D.β _ _ _ _ _ h0 h1 (Real.sqrt_nonneg J) (by positivity) hF hν0 hν1

private theorem sqrt_term (num r A : ℝ) (hnum : 0 ≤ num) (hr : 0 ≤ r) (hA : 1 ≤ A) :
    Real.sqrt ((num * SKSharp.UpperFlank.width r A) ^ 8) ≤ num ^ 4 * r ^ 4 * A ^ 4 := by
  unfold SKSharp.UpperFlank.width
  have hA0 : 0 ≤ A := by linarith
  have hpow : A ^ (89/100:ℝ) ≤ A := by
    calc A ^ (89/100:ℝ) ≤ A ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = A := Real.rpow_one A
  have hy0 : 0 ≤ num * (r * A ^ (89/100:ℝ)) :=
    mul_nonneg hnum (mul_nonneg hr (Real.rpow_nonneg hA0 _))
  have hsq : (num * (r * A ^ (89/100:ℝ))) ^ 8 = ((num * (r * A ^ (89/100:ℝ))) ^ 4) ^ 2 := by
    ring
  rw [hsq, Real.sqrt_sq (pow_nonneg hy0 4)]
  calc (num * (r * A ^ (89/100:ℝ))) ^ 4 ≤ (num * (r * A)) ^ 4 := by
        apply pow_le_pow_left₀ hy0
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hr) hnum
    _ = num ^ 4 * r ^ 4 * A ^ 4 := by ring

private theorem unw_real (β c x r A CA Kb Cf Ce F sJ : ℝ)
    (hβ : 0 < β) (hc : 0 ≤ c) (hx : 3 ≤ x) (hr : r = x ^ (-(1/5:ℝ)))
    (hA1 : 1 ≤ A) (hAup : A ≤ CA * Real.log x ^ Kb)
    (hF : F ≤ Cf * (1 + Real.log (2 + x)) ^ Ce / (β ^ 2 * A / r ^ 3))
    (hCf : 0 ≤ Cf) (hCe : 0 ≤ Ce)
    (hsJ : sJ ≤ c * r ^ 4 * A ^ 4)
    (P1 : 24 * β ^ 10 * c * CA ^ 5 * Real.log x ^ (5 * Kb) * x ^ (-(401/2000:ℝ)) ≤ 1)
    (P2 : 768 * β ^ 10 * CA * Real.log x ^ Kb * x ^ (-(6801/2000:ℝ)) ≤ 1)
    (P3 : 120 * β ^ 8 * Cf * (3:ℝ) ^ Ce * Real.log x ^ Ce * x ^ (-(1/2000:ℝ)) ≤ 1) :
    2 * β ^ 8 * (4 * (sJ + 2 * (2 / x) ^ 4) + 20 * F) ≤
      r ^ (-(1/400:ℝ)) / (β ^ 2 * A / r ^ 3) := by
  have hx0 : (0:ℝ) < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hx0 _
  have hA0 : 0 < A := by linarith
  have hD : 0 < β ^ 2 * A := mul_pos (pow_pos hβ 2) hA0

  have e1 : x ^ (-(401/2000:ℝ)) = r ^ (401/400:ℝ) := by
    rw [r_rpow hx0.le hr]; norm_num
  have e2 : x ^ (-(6801/2000:ℝ)) = r ^ (6801/400:ℝ) := by
    rw [r_rpow hx0.le hr]; norm_num
  have e3 : x ^ (-(1/2000:ℝ)) = r ^ (1/400:ℝ) := by
    rw [r_rpow hx0.le hr]; norm_num
  rw [e1] at P1
  rw [e2] at P2
  rw [e3] at P3

  have hr20 : r ^ ((20:ℕ):ℝ) = x ^ (-(4:ℝ)) := by
    rw [hr, ← Real.rpow_mul hx0.le]; norm_num
  have hq : (2 / x) ^ 4 = 16 * r ^ (20:ℕ) := by
    rw [← Real.rpow_natCast r 20, hr20, Real.rpow_neg hx0.le,
      show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, div_pow]
    ring
  rw [hq]

  have hAL : A ^ 5 ≤ CA ^ 5 * (Real.log x ^ Kb) ^ 5 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hA0.le hAup 5
  have hLK : (Real.log x ^ Kb) ^ 5 = Real.log x ^ (5 * Kb) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; congr 1; push_cast; ring
  have S1 : 24 * β ^ 10 * c * A ^ 5 * r ≤ r ^ (-(1/400:ℝ)) := by
    have h24 : 0 ≤ 24 * β ^ 10 * c := mul_nonneg (by positivity) hc
    have hc1 : 24 * β ^ 10 * c * A ^ 5 ≤ 24 * β ^ 10 * c * CA ^ 5 * Real.log x ^ (5 * Kb) := by
      rw [← hLK]
      calc 24 * β ^ 10 * c * A ^ 5 ≤ 24 * β ^ 10 * c * (CA ^ 5 * (Real.log x ^ Kb) ^ 5) :=
            mul_le_mul_of_nonneg_left hAL h24
        _ = 24 * β ^ 10 * c * CA ^ 5 * (Real.log x ^ Kb) ^ 5 := by ring
    have h := mul_rpow_le_of_small (b := 1) hr0 P1
    rw [Real.rpow_one, show (1:ℝ) - 401/400 = -(1/400) by norm_num] at h
    calc 24 * β ^ 10 * c * A ^ 5 * r
        ≤ 24 * β ^ 10 * c * CA ^ 5 * Real.log x ^ (5 * Kb) * r :=
          mul_le_mul_of_nonneg_right hc1 hr0.le
      _ ≤ r ^ (-(1/400:ℝ)) := h
  have S2 : 768 * β ^ 10 * A * r ^ 17 ≤ r ^ (-(1/400:ℝ)) := by
    have hAr : A * r ^ 17 ≤ CA * Real.log x ^ Kb * r ^ 17 :=
      mul_le_mul_of_nonneg_right hAup (pow_nonneg hr0.le 17)
    have h := mul_rpow_le_of_small (b := 17) hr0 P2
    have e17 : r ^ (17:ℝ) = r ^ (17:ℕ) := by rw [← Real.rpow_natCast]; norm_num
    rw [e17, show (17:ℝ) - 6801/400 = -(1/400) by norm_num] at h
    calc 768 * β ^ 10 * A * r ^ 17 = 768 * β ^ 10 * (A * r ^ 17) := by ring
      _ ≤ 768 * β ^ 10 * (CA * Real.log x ^ Kb * r ^ 17) :=
          mul_le_mul_of_nonneg_left hAr (by positivity)
      _ = 768 * β ^ 10 * CA * Real.log x ^ Kb * r ^ 17 := by ring
      _ ≤ r ^ (-(1/400:ℝ)) := h
  have S3 : 120 * β ^ 8 * Cf * (3:ℝ) ^ Ce * Real.log x ^ Ce ≤ r ^ (-(1/400:ℝ)) := by
    have h := mul_rpow_le_of_small (b := 0) hr0 P3
    rw [Real.rpow_zero, mul_one, show (0:ℝ) - 1/400 = -(1/400) by norm_num] at h
    exact h

  have hF3 : F * (β ^ 2 * A) ≤ Cf * ((3:ℝ) ^ Ce * Real.log x ^ Ce) * r ^ 3 := by
    have hℓ0 : 0 ≤ 1 + Real.log (2 + x) := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 + x by linarith); linarith
    have hpow : (1 + Real.log (2 + x)) ^ Ce ≤ (3:ℝ) ^ Ce * Real.log x ^ Ce := by
      calc (1 + Real.log (2 + x)) ^ Ce ≤ (3 * Real.log x) ^ Ce :=
            Real.rpow_le_rpow hℓ0 (logSize_le hx) hCe
        _ = (3:ℝ) ^ Ce * Real.log x ^ Ce := Real.mul_rpow (by norm_num) hL0
    have hpos : 0 < β ^ 2 * A / r ^ 3 := div_pos hD (pow_pos hr0 3)
    have hF2 : F ≤ Cf * ((3:ℝ) ^ Ce * Real.log x ^ Ce) * r ^ 3 / (β ^ 2 * A) := by
      calc F ≤ Cf * (1 + Real.log (2 + x)) ^ Ce / (β ^ 2 * A / r ^ 3) := hF
        _ ≤ Cf * ((3:ℝ) ^ Ce * Real.log x ^ Ce) / (β ^ 2 * A / r ^ 3) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCf) hpos.le
        _ = Cf * ((3:ℝ) ^ Ce * Real.log x ^ Ce) * r ^ 3 / (β ^ 2 * A) := by
            rw [div_div_eq_mul_div]
    exact (le_div_iff₀ hD).1 hF2
  have hr3 : (0:ℝ) ≤ r ^ 3 / 3 := div_nonneg (pow_nonneg hr0.le 3) (by norm_num)
  have T1 : 8 * β ^ 10 * A * sJ ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hsJ (show (0:ℝ) ≤ 8 * β ^ 10 * A by
      exact mul_nonneg (by positivity) hA0.le)
    have h2 := mul_le_mul_of_nonneg_left S1 hr3
    calc 8 * β ^ 10 * A * sJ ≤ 8 * β ^ 10 * A * (c * r ^ 4 * A ^ 4) := h1
      _ = (r ^ 3 / 3) * (24 * β ^ 10 * c * A ^ 5 * r) := by ring
      _ ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := h2
  have T2 : 256 * β ^ 10 * A * r ^ 20 ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := by
    have h2 := mul_le_mul_of_nonneg_left S2 hr3
    calc 256 * β ^ 10 * A * r ^ 20 = (r ^ 3 / 3) * (768 * β ^ 10 * A * r ^ 17) := by ring
      _ ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := h2
  have T3 : 40 * β ^ 8 * (β ^ 2 * A * F) ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hF3 (show (0:ℝ) ≤ 40 * β ^ 8 by positivity)
    have h2 := mul_le_mul_of_nonneg_left S3 hr3
    calc 40 * β ^ 8 * (β ^ 2 * A * F) = 40 * β ^ 8 * (F * (β ^ 2 * A)) := by ring
      _ ≤ 40 * β ^ 8 * (Cf * ((3:ℝ) ^ Ce * Real.log x ^ Ce) * r ^ 3) := h1
      _ = (r ^ 3 / 3) * (120 * β ^ 8 * Cf * (3:ℝ) ^ Ce * Real.log x ^ Ce) := by ring
      _ ≤ (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) := h2
  rw [div_div_eq_mul_div, le_div_iff₀ hD]
  have hsum : (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) + (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) +
      (r ^ 3 / 3) * r ^ (-(1/400:ℝ)) = r ^ (-(1/400:ℝ)) * r ^ 3 := by ring
  have hexp : 2 * β ^ 8 * (4 * (sJ + 2 * (16 * r ^ 20)) + 20 * F) * (β ^ 2 * A) =
      8 * β ^ 10 * A * sJ + 256 * β ^ 10 * A * r ^ 20 + 40 * β ^ 8 * (β ^ 2 * A * F) := by
    ring
  linarith [T1, T2, T3, hsum, hexp]

private theorem key_eventually (p : SKSharp.GrowthSetup) (j k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : SKSharp.GrowthRow p N,
      SKSharp.growthBase R j → SKSharp.growthTruncation R k := by
  obtain ⟨H, hH, hmesh⟩ := SKSharp.Path.mesh_truncation p.hβ
  obtain ⟨W₀, K₀, B₀, C₃, C₄, hW₀, hK₀, hB₀, h₃, h₄, hTCM⟩ :=
    SKSharp.trialCenterMoments p.hβ
  have hpb : (0:ℝ) < p.β := by linarith [p.hβ]
  have hC4 : (0:ℝ) ≤ C₄ := h₄.le
  filter_upwards [hmesh 20, hTCM, eventually_ge_atTop 3,
    poly_small_nat (24 * p.β ^ 10 * (SKSharp.GrowthInput.num (p := p) 8) ^ 4 * ((3:ℝ) ^ p.B) ^ 5)
      (5 * (p.B:ℝ)) (401/2000) (by positivity) (by norm_num),
    poly_small_nat (768 * p.β ^ 10 * (3:ℝ) ^ p.B) (p.B:ℝ) (6801/2000) (by positivity) (by norm_num),
    poly_small_nat (120 * p.β ^ 8 * C₄ * (3:ℝ) ^ C₄) C₄ (1/2000)
      (mul_nonneg (mul_nonneg (by positivity) hC4) (Real.rpow_nonneg (by norm_num) _))
      (by norm_num),
    poly_small_nat ((3:ℝ) ^ p.B) (p.B:ℝ) (3/10) (by positivity) (by norm_num),
    poly_pow_small_nat (2 * p.β ^ 2 * H) (1/4000) (by norm_num),
    poly_pow_small_nat (4 * p.β ^ 2) (497/500) (by norm_num),
    poly_pow_small_nat (4 * (2 * p.β ^ 2) ^ 5) (1/5) (by norm_num)]
    with N hm ht hN3 P1 P2 P3 gA gM1 gM2 gP
  intro R hR
  obtain ⟨⟨hS, -⟩, -⟩ := hR
  obtain ⟨-, hDN, hDβ, hDρ, -, hr0, -, hA1, -, -, -, -, hMeq, -⟩ := hS
  have hN3' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
  have hN0 : (0:ℝ) < (N:ℝ) := by linarith
  have hN2 : 2 ≤ R.D.N := by rw [hDN]; omega
  have hcast : ((R.D.N : ℕ) : ℝ) = (N:ℝ) := by rw [hDN]
  have hrR : R.r = SKSharp.radius N := by
    show SKSharp.radius R.D.N = SKSharp.radius N
    rw [hDN]
  have hrN : R.r = (N:ℝ) ^ (-(1/5:ℝ)) := by rw [hrR, radius_eq]
  have hhs0 : 0 ≤ SKUpper.hardStart N := by rw [hardStart_eq]; positivity
  have hhs0' : 0 < SKUpper.hardStart N := by rw [hardStart_eq]; positivity
  have hAeq : R.A = R.D.ρ / SKUpper.hardStart N := by
    show R.D.ρ / SKUpper.hardStart R.D.N = _
    rw [hDN]
  have hρA : R.ρ = R.A * (N:ℝ) ^ (-(2/5:ℝ)) := by
    rw [← hardStart_eq, hAeq, ← hDρ, div_mul_cancel₀ _ hhs0'.ne']
  have hA_le : R.A ≤ (3:ℝ) ^ p.B * Real.log (N:ℝ) ^ (p.B:ℝ) := by
    have hb := ell_bounds N hN3'
    calc R.A ≤ (SKSharp.BudgetScale.ell N) ^ p.B := R.short
      _ ≤ (3 * Real.log (N:ℝ)) ^ p.B := pow_le_pow_left₀ hb.1 hb.2 _
      _ = (3:ℝ) ^ p.B * Real.log (N:ℝ) ^ (p.B:ℝ) := by rw [mul_pow, Real.rpow_natCast]
  have hu := le_of_mul_rpow_le_one hN0 gA
  have hρhigh : R.ρ ≤ SKSharp.LowerTruncation.parameter N ^ 32 := by
    rw [param_pow32, hρA]
    calc R.A * (N:ℝ) ^ (-(2/5:ℝ))
        ≤ (3:ℝ) ^ p.B * Real.log (N:ℝ) ^ (p.B:ℝ) * (N:ℝ) ^ (-(2/5:ℝ)) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ ≤ (N:ℝ) ^ (3/10:ℝ) * (N:ℝ) ^ (-(2/5:ℝ)) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
      _ = (N:ℝ) ^ (-(1/10:ℝ)) := by rw [← Real.rpow_add hN0]; norm_num
  have hT := hm R.ρ R.hρ hρhigh R.O R.node R.ordinary R.μ R.pen
  have hTC := ht R.ρ R.hρ R.half R.O R.node R.ordinary R.μ R.pen
  have hβ0 : 0 ≤ R.D.β := by rw [hDβ]; exact hpb.le
  have hρ0 : 0 ≤ R.D.ρ := by rw [hDρ]; linarith [R.hρ, hhs0]
  have hρ1 : R.D.ρ ≤ 1/2 := by rw [hDρ]; exact R.half
  dsimp only [SKSharp.growthTruncation]
  refine ⟨H * SKSharp.LowerTruncation.parameter N ^ 2, mul_nonneg hH.le (by positivity), ?_, ?_, ?_, ?_⟩
  ·
    unfold SKSharp.Heat.Sites.HasTail
    intro q hq
    rw [hrR]
    exact hT q hq
  ·
    unfold SKSharp.Heat.Sites.markThreshold
    obtain ⟨-, hiv1⟩ := iv_bounds R.D hN2 hρ0 hρ1
    rw [hDβ] at hiv1
    have hr3 : R.r ^ (3/100:ℝ) = (N:ℝ) ^ (-(3/500:ℝ)) := by
      rw [r_rpow hN0.le hrN]; norm_num
    have hz0 : 0 < (N:ℝ) ^ (-(3/500:ℝ)) := by positivity
    have e1 : (N:ℝ) ^ (-(1/160:ℝ)) = (N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(1/4000:ℝ)) := by
      rw [← Real.rpow_add hN0]; norm_num
    have e2 : 2 / (N:ℝ) = (N:ℝ) ^ (-(3/500:ℝ)) * (2 * (N:ℝ) ^ (-(497/500:ℝ))) := by
      have h1 : (N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(497/500:ℝ)) = (N:ℝ)⁻¹ := by
        rw [← Real.rpow_add hN0, show -(3/500:ℝ) + -(497/500) = -1 by norm_num,
          Real.rpow_neg_one]
      calc 2 / (N:ℝ) = 2 * (N:ℝ)⁻¹ := by ring
        _ = 2 * ((N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(497/500:ℝ))) := by rw [h1]
        _ = (N:ℝ) ^ (-(3/500:ℝ)) * (2 * (N:ℝ) ^ (-(497/500:ℝ))) := by ring
    have hbr : p.β ^ 2 * H * (N:ℝ) ^ (-(1/4000:ℝ)) + 2 * p.β ^ 2 * (N:ℝ) ^ (-(497/500:ℝ)) ≤ 1 := by
      nlinarith [gM1, gM2]
    rw [hcast, param_sq, hr3, e1, e2]
    have hbr' : 0 ≤ H * ((N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(1/4000:ℝ))) +
        (N:ℝ) ^ (-(3/500:ℝ)) * (2 * (N:ℝ) ^ (-(497/500:ℝ))) := by
      have h1 : 0 ≤ (N:ℝ) ^ (-(1/4000:ℝ)) := Real.rpow_nonneg hN0.le _
      have h2 : 0 ≤ (N:ℝ) ^ (-(497/500:ℝ)) := Real.rpow_nonneg hN0.le _
      have h3 : 0 ≤ H := hH.le
      have h4 : 0 ≤ (N:ℝ) ^ (-(3/500:ℝ)) := hz0.le
      positivity
    calc SKUpper.incidentVariance R.D * (H * ((N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(1/4000:ℝ))) +
          (N:ℝ) ^ (-(3/500:ℝ)) * (2 * (N:ℝ) ^ (-(497/500:ℝ))))
        ≤ p.β ^ 2 * (H * ((N:ℝ) ^ (-(3/500:ℝ)) * (N:ℝ) ^ (-(1/4000:ℝ))) +
          (N:ℝ) ^ (-(3/500:ℝ)) * (2 * (N:ℝ) ^ (-(497/500:ℝ)))) :=
          mul_le_mul_of_nonneg_right hiv1 hbr'
      _ = (N:ℝ) ^ (-(3/500:ℝ)) * (p.β ^ 2 * H * (N:ℝ) ^ (-(1/4000:ℝ)) +
          2 * p.β ^ 2 * (N:ℝ) ^ (-(497/500:ℝ))) := by ring
      _ ≤ (N:ℝ) ^ (-(3/500:ℝ)) * 1 := mul_le_mul_of_nonneg_left hbr hz0.le
      _ = (N:ℝ) ^ (-(3/500:ℝ)) := mul_one _
  ·
    unfold SKSharp.Heat.Sites.priceTail
    obtain ⟨hs0, hs1⟩ := speed_bounds R.D hN2 hρ0 hρ1
    rw [hDβ] at hs1
    have hν0 : 0 ≤ (SKUpper.freeMeasure R.D).real univ := measureReal_nonneg
    have hν1 : (SKUpper.freeMeasure R.D).real univ ≤ 1 :=
      SKSharp.Heat.Spine.freeReal_mass R.D le_rfl
    have hs5 : SKUpper.scalarSpeed R.D ^ 5 ≤ (2 * p.β ^ 2) ^ 5 := pow_le_pow_left₀ hs0 hs1 5
    have hq2 : (1 + (SKUpper.freeMeasure R.D).real univ) ^ 2 ≤ 4 := by nlinarith
    have hP : 4 * (2 * p.β ^ 2) ^ 5 * R.r ≤ 1 := by rw [hrN]; exact gP
    have h1 : SKUpper.scalarSpeed R.D ^ 5 * R.r ^ 20 ≤ (2 * p.β ^ 2) ^ 5 * R.r ^ 20 :=
      mul_le_mul_of_nonneg_right hs5 (pow_nonneg hr0.le 20)
    have h2 := mul_le_mul h1 hq2 (sq_nonneg _) (by positivity)
    calc (2 / 1 : ℝ) ^ 0 * SKUpper.scalarSpeed R.D ^ 5 * R.r ^ 20 *
          (1 + (SKUpper.freeMeasure R.D).real univ) ^ 2
        = SKUpper.scalarSpeed R.D ^ 5 * R.r ^ 20 * (1 + (SKUpper.freeMeasure R.D).real univ) ^ 2 := by
          norm_num
      _ ≤ (2 * p.β ^ 2) ^ 5 * R.r ^ 20 * 4 := h2
      _ = (4 * (2 * p.β ^ 2) ^ 5 * R.r) * R.r ^ 19 := by ring
      _ ≤ 1 * R.r ^ 19 := mul_le_mul_of_nonneg_right hP (pow_nonneg hr0.le 19)
      _ = R.r ^ 19 := one_mul _
  ·
    have hnum : 0 ≤ SKSharp.GrowthInput.num (p := p) 8 := by
      have hmc := (SKSharp.UpperFlank.momentConstant_pos p.top p.C).le
      unfold SKSharp.GrowthInput.num
      exact add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hmc) (by positivity))
    have hU := unw_general R.D
      ((SKSharp.GrowthInput.num (p := p) 8 * SKSharp.UpperFlank.width R.r R.A) ^ 8) hN2 hρ0 hρ1
    have hFeq : ∀ q, SKSharp.Heat.Spine.fourthReplica R.D q =
        SKUpper.momentPower R.D q SKUpper.MomentTest.overlap 4 := by
      intro q
      unfold SKSharp.Heat.Spine.fourthReplica SKUpper.momentPower
      congr 1
      funext z
      exact (Even.pow_abs (by decide) _).symm
    have hFint : ∫ q, SKSharp.Heat.Spine.fourthReplica R.D q ∂(SKUpper.freeMeasure R.D) =
        ∫ q, SKUpper.momentPower R.D q SKUpper.MomentTest.overlap 4 ∂(SKUpper.freeMeasure R.D) :=
      integral_congr_ae (Filter.Eventually.of_forall hFeq)
    have hFb : ∫ q, SKUpper.momentPower R.D q SKUpper.MomentTest.overlap 4
        ∂(SKUpper.freeMeasure R.D) ≤
        C₄ * (1 + Real.log (2 + (N:ℝ))) ^ C₄ / (p.β ^ 2 * R.A / R.r ^ 3) := by
      have h := (hTC.2.2 SKUpper.MomentTest.overlap).2
      rw [← hMeq]
      exact h
    rw [hFint] at hU
    rw [hDβ, hcast] at hU
    have hsJ := sqrt_term (SKSharp.GrowthInput.num (p := p) 8) R.r R.A
      hnum hr0.le hA1
    have hUR := unw_real p.β ((SKSharp.GrowthInput.num (p := p) 8) ^ 4) (N:ℝ) R.r R.A
      ((3:ℝ) ^ p.B) (p.B:ℝ) C₄ C₄
      (∫ q, SKUpper.momentPower R.D q SKUpper.MomentTest.overlap 4 ∂(SKUpper.freeMeasure R.D))
      (Real.sqrt ((SKSharp.GrowthInput.num (p := p) 8 * SKSharp.UpperFlank.width R.r R.A) ^ 8))
      hpb (by positivity) hN3' hrN hA1 hA_le hFb h₄.le h₄.le hsJ P1 P2 P3
    rw [hMeq]
    exact hU.trans hUR

public theorem GrowthTruncation : SKSharp.GrowthTruncationStatement := by
  unfold SKSharp.GrowthTruncationStatement SKSharp.GrowthNext
  intro p j
  exact Filter.Eventually.of_forall fun k => key_eventually p j k

end SKSharp.Short.Proofs
