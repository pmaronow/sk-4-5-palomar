module
public import SX.Short.Statements.OrderedZero

namespace SKSharp.Short.Proofs

private theorem zp_core (t r A H M S el D2 Iv K : ℝ)
    (ht1 : K + 3 ≤ t) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hA : 1 ≤ A) (hM : 0 < M) (hS : 0 < S)
    (hH : H = r * A ^ (1/250:ℝ)) (hD2 : D2 ≤ t * r ^ 2 * A ^ (-(2/3:ℝ)))
    (hIv : 0 ≤ Iv) (hth : H * el ^ 100 ≤ K * S) (hrA : r ^ 7 * A ^ (17/500:ℝ) ≤ 1) :
    t ^ 12 * (t ^ 5 * H ^ 2 * D2 + t ^ 5 * H * r ^ 10 +
        t ^ 10 * (H * ((t ^ 3 / Real.sqrt M) ^ 2 + t ^ 4 / M) + H ^ 2 * el ^ 100 / (M * S))
        + r ^ 4 * A ^ (-(3/100:ℝ)) + H / M) ≤
      t ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ)) + r * A ^ (49/50:ℝ) * H * Iv + H / M) := by
  have hA0 : 0 < A := by linarith
  have ht0 : 0 < t := by linarith
  have hRp : ∀ p : ℝ, 0 ≤ A ^ p := fun p => Real.rpow_nonneg hA0.le p
  have hH0 : 0 ≤ H := by rw [hH]; exact mul_nonneg hr (hRp _)
  have hg0 : 0 ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := mul_nonneg (by positivity) (hRp _)
  have hQ0 : 0 ≤ H / M := div_nonneg hH0 hM.le
  have hZK : H * el ^ 100 / S ≤ K := by rw [div_le_iff₀ hS]; linarith
  have hthQ : H ^ 2 * el ^ 100 / (M * S) = (H / M) * (H * el ^ 100 / S) := by ring
  have hJ : (t ^ 3 / Real.sqrt M) ^ 2 = t ^ 6 / M := by
    rw [div_pow, Real.sq_sqrt hM.le]; ring
  have hH2 : H ^ 2 = r ^ 2 * A ^ (1/125:ℝ) := by
    rw [hH, mul_pow, ← Real.rpow_natCast (A ^ (1/250:ℝ)) 2, ← Real.rpow_mul hA0.le]
    norm_num
  have hAe : A ^ (1/125:ℝ) * A ^ (-(2/3:ℝ)) ≤ A ^ (-(3/100:ℝ)) := by
    rw [← Real.rpow_add hA0]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hT1 : H ^ 2 * D2 ≤ t * (r ^ 4 * A ^ (-(3/100:ℝ))) := by
    have h1 : H ^ 2 * D2 ≤ H ^ 2 * (t * r ^ 2 * A ^ (-(2/3:ℝ))) :=
      mul_le_mul_of_nonneg_left hD2 (sq_nonneg H)
    have h2 : H ^ 2 * (t * r ^ 2 * A ^ (-(2/3:ℝ)))
        = (t * r ^ 2 * r ^ 2) * (A ^ (1/125:ℝ) * A ^ (-(2/3:ℝ))) := by
      rw [hH2]; ring
    have htr : 0 ≤ t * r ^ 2 * r ^ 2 :=
      mul_nonneg (mul_nonneg ht0.le (sq_nonneg r)) (sq_nonneg r)
    have h3 : (t * r ^ 2 * r ^ 2) * (A ^ (1/125:ℝ) * A ^ (-(2/3:ℝ)))
        ≤ (t * r ^ 2 * r ^ 2) * A ^ (-(3/100:ℝ)) :=
      mul_le_mul_of_nonneg_left hAe htr
    have h4 : (t * r ^ 2 * r ^ 2) * A ^ (-(3/100:ℝ)) = t * (r ^ 4 * A ^ (-(3/100:ℝ))) := by
      ring
    linarith
  have hsplit : A ^ (1/250:ℝ) = A ^ (-(3/100:ℝ)) * A ^ (17/500:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have hT2 : H * r ^ 10 ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := by
    have e : H * r ^ 10 = (r ^ 4 * A ^ (-(3/100:ℝ))) * (r ^ 7 * A ^ (17/500:ℝ)) := by
      rw [hH, hsplit]; ring
    rw [e]; exact mul_le_of_le_one_right hg0 hrA
  have hp : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b :=
    fun a b h => pow_le_pow_right₀ (by linarith) h
  have h22 : 3 ≤ t ^ 22 := by
    have h4 : 4 ≤ t ^ 2 := by nlinarith
    have := hp 2 22 (by norm_num)
    linarith
  have c1 : t ^ 18 + t ^ 17 + t ^ 12 ≤ t ^ 40 := by
    have a1 : t ^ 17 ≤ t ^ 18 := hp 17 18 (by norm_num)
    have a2 : t ^ 12 ≤ t ^ 18 := hp 12 18 (by norm_num)
    have a3 : t ^ 18 * 3 ≤ t ^ 18 * t ^ 22 := mul_le_mul_of_nonneg_left h22 (pow_nonneg ht0.le _)
    have a4 : t ^ 18 * t ^ 22 = t ^ 40 := by ring
    linarith
  have c2 : t ^ 22 * K + t ^ 28 + t ^ 26 + t ^ 12 ≤ t ^ 40 := by
    have e1 : t ^ 22 * K ≤ t ^ 28 * K := mul_le_mul_of_nonneg_right (hp 22 28 (by norm_num)) hK
    have e2 : t ^ 26 ≤ t ^ 28 := hp 26 28 (by norm_num)
    have e3 : t ^ 12 ≤ t ^ 28 := hp 12 28 (by norm_num)
    have ht12 : t ≤ t ^ 12 := by simpa using hp 1 12 (by norm_num)
    have e4 : K + 3 ≤ t ^ 12 := by linarith
    have e5 : (K + 3) * t ^ 28 ≤ t ^ 12 * t ^ 28 :=
      mul_le_mul_of_nonneg_right e4 (pow_nonneg ht0.le _)
    have e6 : t ^ 12 * t ^ 28 = t ^ 40 := by ring
    nlinarith
  have hgc : (t ^ 18 + t ^ 17 + t ^ 12) * (r ^ 4 * A ^ (-(3/100:ℝ)))
      ≤ t ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ))) :=
    mul_le_mul_of_nonneg_right c1 hg0
  have hqc : (t ^ 22 * K + t ^ 28 + t ^ 26 + t ^ 12) * (H / M) ≤ t ^ 40 * (H / M) :=
    mul_le_mul_of_nonneg_right c2 hQ0
  have hg3 : 0 ≤ t ^ 40 * (r * A ^ (49/50:ℝ) * H * Iv) :=
    mul_nonneg (pow_nonneg ht0.le _) (mul_nonneg (mul_nonneg (mul_nonneg hr (hRp _)) hH0) hIv)
  have b1 : t ^ 17 * (H ^ 2 * D2) ≤ t ^ 17 * (t * (r ^ 4 * A ^ (-(3/100:ℝ)))) :=
    mul_le_mul_of_nonneg_left hT1 (pow_nonneg ht0.le _)
  have b2 : t ^ 17 * (H * r ^ 10) ≤ t ^ 17 * (r ^ 4 * A ^ (-(3/100:ℝ))) :=
    mul_le_mul_of_nonneg_left hT2 (pow_nonneg ht0.le _)
  have b3 : t ^ 22 * ((H / M) * (H * el ^ 100 / S)) ≤ t ^ 22 * ((H / M) * K) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZK hQ0) (pow_nonneg ht0.le _)
  have e1 : t ^ 12 * (t ^ 5 * H ^ 2 * D2 + t ^ 5 * H * r ^ 10 +
        t ^ 10 * (H * ((t ^ 3 / Real.sqrt M) ^ 2 + t ^ 4 / M) + H ^ 2 * el ^ 100 / (M * S))
        + r ^ 4 * A ^ (-(3/100:ℝ)) + H / M) =
      t ^ 17 * (H ^ 2 * D2) + t ^ 17 * (H * r ^ 10) + t ^ 22 * ((H / M) * (H * el ^ 100 / S))
        + (t ^ 28 + t ^ 26) * (H / M) + t ^ 12 * (r ^ 4 * A ^ (-(3/100:ℝ)))
        + t ^ 12 * (H / M) := by
    rw [hJ, hthQ]; ring
  have hfin : t ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ)) + r * A ^ (49/50:ℝ) * H * Iv + H / M) =
      t ^ 40 * (r ^ 4 * A ^ (-(3/100:ℝ))) + t ^ 40 * (r * A ^ (49/50:ℝ) * H * Iv)
        + t ^ 40 * (H / M) := by
    ring
  rw [e1, hfin]
  linarith [b1, b2, b3, hgc, hqc, hg3]

private theorem zp_hard (N : ℕ) :
    SKUpper.hardStart N = (N:ℝ) ^ (-(2/5:ℝ)) := by
  unfold SKUpper.hardStart SKUpper.endpointWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

private theorem zp_scale (N : ℕ) (hN : 2 ≤ N) (ρ : ℝ)
    (hρ : SKUpper.hardStart N ≤ ρ) (ht : ρ ≤ 1/2) :
    0 < SKUpper.hardStart N ∧ 1 ≤ ρ / SKUpper.hardStart N ∧
      ρ / SKUpper.hardStart N ≤ (N:ℝ) ^ (2/5:ℝ) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos : 0 < SKUpper.hardStart N := by
    rw [zp_hard N]; exact Real.rpow_pos_of_pos hN0 _
  refine ⟨hpos, (one_le_div hpos).2 hρ, ?_⟩
  rw [div_le_iff₀ hpos, zp_hard N]
  have h1 : (N:ℝ) ^ (2/5:ℝ) * (N:ℝ) ^ (-(2/5:ℝ)) = 1 := by
    rw [← Real.rpow_add hN0]; norm_num
  linarith

private theorem zp_ell (N : ℕ) (hN : 2 ≤ N) :
    (1 + Real.log N / 5) ^ 100 ≤ (3128/3:ℝ) ^ 100 * (N:ℝ) ^ (24/625:ℝ) := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0:ℝ) ≤ N := by linarith
  have hu1 : (1:ℝ) ≤ (N:ℝ) ^ (3/15625:ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hlog : Real.log N ≤ (N:ℝ) ^ (3/15625:ℝ) / (3/15625:ℝ) :=
    Real.log_le_rpow_div hN0 (by norm_num)
  have hdiv : (N:ℝ) ^ (3/15625:ℝ) / (3/15625:ℝ) = (15625/3:ℝ) * (N:ℝ) ^ (3/15625:ℝ) := by
    ring
  have hle : 1 + Real.log N / 5 ≤ (3128/3:ℝ) * (N:ℝ) ^ (3/15625:ℝ) := by
    rw [hdiv] at hlog; linarith
  have hl0 : 0 ≤ 1 + Real.log N / 5 := by
    have := Real.log_nonneg hN1; linarith
  have hpow := pow_le_pow_left₀ hl0 hle 100
  have hu100 : ((N:ℝ) ^ (3/15625:ℝ)) ^ (100:ℕ) ≤ (N:ℝ) ^ (24/625:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  calc (1 + Real.log N / 5) ^ 100
      ≤ ((3128/3:ℝ) * (N:ℝ) ^ (3/15625:ℝ)) ^ 100 := hpow
    _ = (3128/3:ℝ) ^ 100 * ((N:ℝ) ^ (3/15625:ℝ)) ^ (100:ℕ) := by rw [mul_pow]
    _ ≤ (3128/3:ℝ) ^ 100 * (N:ℝ) ^ (24/625:ℝ) :=
        mul_le_mul_of_nonneg_left hu100 (by positivity)

private theorem zp_thermal (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA1 : 1 ≤ A)
    (hAle : A ≤ (N:ℝ) ^ (2/5:ℝ)) :
    (N:ℝ) ^ (-(1/5:ℝ)) * A ^ (1/250:ℝ) * (1 + Real.log N / 5) ^ 100 ≤
      (3128/3:ℝ) ^ 100 * (N:ℝ) ^ (-(4/25:ℝ)) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hA0 : 0 < A := by linarith
  have hA250 : A ^ (1/250:ℝ) ≤ (N:ℝ) ^ (1/625:ℝ) := by
    calc A ^ (1/250:ℝ) ≤ ((N:ℝ) ^ (2/5:ℝ)) ^ (1/250:ℝ) :=
          Real.rpow_le_rpow hA0.le hAle (by norm_num)
      _ = (N:ℝ) ^ (1/625:ℝ) := by rw [← Real.rpow_mul hN0.le]; norm_num
  have hel := zp_ell N hN
  have e : (N:ℝ) ^ (-(1/5:ℝ)) * (N:ℝ) ^ (1/625:ℝ) * (N:ℝ) ^ (24/625:ℝ)
      = (N:ℝ) ^ (-(4/25:ℝ)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
  have hr0 : 0 ≤ (N:ℝ) ^ (-(1/5:ℝ)) := Real.rpow_nonneg hN0.le _
  have hu0 : 0 ≤ (N:ℝ) ^ (1/625:ℝ) := Real.rpow_nonneg hN0.le _
  have hel0 : 0 ≤ (1 + Real.log N / 5) ^ 100 :=
    pow_nonneg (by have := Real.log_nonneg hN1; linarith) _
  calc (N:ℝ) ^ (-(1/5:ℝ)) * A ^ (1/250:ℝ) * (1 + Real.log N / 5) ^ 100
      ≤ (N:ℝ) ^ (-(1/5:ℝ)) * (N:ℝ) ^ (1/625:ℝ) * ((3128/3:ℝ) ^ 100 * (N:ℝ) ^ (24/625:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA250 hr0) hel hel0 (mul_nonneg hr0 hu0)
    _ = (3128/3:ℝ) ^ 100 * ((N:ℝ) ^ (-(1/5:ℝ)) * (N:ℝ) ^ (1/625:ℝ) * (N:ℝ) ^ (24/625:ℝ)) := by
        ring
    _ = (3128/3:ℝ) ^ 100 * (N:ℝ) ^ (-(4/25:ℝ)) := by rw [e]

private theorem zp_r (N : ℕ) (hN : 2 ≤ N) (A : ℝ) (hA1 : 1 ≤ A)
    (hAle : A ≤ (N:ℝ) ^ (2/5:ℝ)) :
    ((N:ℝ) ^ (-(1/5:ℝ))) ^ 7 * A ^ (17/500:ℝ) ≤ 1 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hA0 : 0 < A := by linarith
  have h1 : A ^ (17/500:ℝ) ≤ ((N:ℝ) ^ (2/5:ℝ)) ^ (17/500:ℝ) :=
    Real.rpow_le_rpow hA0.le hAle (by norm_num)
  have h2 : ((N:ℝ) ^ (2/5:ℝ)) ^ (17/500:ℝ) = (N:ℝ) ^ (17/1250:ℝ) := by
    rw [← Real.rpow_mul hN0.le]; norm_num
  have h3 : ((N:ℝ) ^ (-(1/5:ℝ))) ^ 7 = (N:ℝ) ^ (-(7/5:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have h4 : (N:ℝ) ^ (-(7/5:ℝ)) * (N:ℝ) ^ (17/1250:ℝ) ≤ 1 := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hr7 : 0 ≤ ((N:ℝ) ^ (-(1/5:ℝ))) ^ 7 := pow_nonneg (Real.rpow_nonneg hN0.le _) _
  calc ((N:ℝ) ^ (-(1/5:ℝ))) ^ 7 * A ^ (17/500:ℝ)
      ≤ ((N:ℝ) ^ (-(1/5:ℝ))) ^ 7 * (N:ℝ) ^ (17/1250:ℝ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) hr7
    _ = (N:ℝ) ^ (-(7/5:ℝ)) * (N:ℝ) ^ (17/1250:ℝ) := by rw [h3]
    _ ≤ 1 := h4

public theorem ShortOrderedZeroPay : SKSharp.ShortOrderedZeroPayStatement := by
  unfold SKSharp.ShortOrderedZeroPayStatement SKSharp.ShortOrderedAlong
  intro s
  have hβ : 0 < s.β := by linarith [s.beta]
  have hβne : s.β ≠ 0 := hβ.ne'
  have hK0 : 0 ≤ s.β * (3128/3:ℝ) ^ 100 := mul_nonneg hβ.le (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (s.β * (3128/3:ℝ) ^ 100 + 5)
  refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => Filter.Eventually.of_forall fun n d _hA => ?_⟩
  intro hG hC
  have hkR : s.β * (3128/3:ℝ) ^ 100 + 5 ≤ (k:ℝ) := le_trans hk₀ (by exact_mod_cast hk)
  have htime : d.x.O.N = n ∧ d.x.O.β = s.β ∧ d.x.O.ρ = d.x.ρ ∧
      d.x.O.s = SKUpper.scheduledFloor n s.β := d.x.time
  have hDN : d.x.D.N = n := htime.1
  have hDβ : d.x.D.β = s.β := htime.2.1
  have hDρ : d.x.D.ρ = d.x.ρ := htime.2.2.1
  have hDs : d.x.D.s = SKUpper.scheduledFloor n s.β := htime.2.2.2
  have hn2 : 2 ≤ n := d.x.size
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsc := zp_scale n hn2 d.x.ρ d.x.hρ d.x.ht
  have hρpos : 0 < d.x.ρ := lt_of_lt_of_le hsc.1 d.x.hρ
  have hA_eq : d.x.A = d.x.ρ / SKUpper.hardStart n := by
    show d.x.D.ρ / SKUpper.hardStart d.x.D.N = _
    rw [hDρ, hDN]
  have hAle : d.x.A ≤ (n:ℝ) ^ (2/5:ℝ) := by
    rw [hA_eq]; exact hsc.2.2
  have hA1 : 1 ≤ d.x.A := d.x.one
  have hr_eq : d.x.r = (n:ℝ) ^ (-(1/5:ℝ)) := by
    show SKSharp.radius d.x.D.N = _
    rw [hDN]; rfl
  have hr0 : 0 ≤ d.x.r := by rw [hr_eq]; exact Real.rpow_nonneg hn0.le _
  have hH_eq : d.H = d.x.r * d.x.A ^ (1/250:ℝ) := rfl
  have hM_eq : d.x.M = (n:ℝ) * (s.β ^ 2 * d.x.ρ) := by
    show SKUpper.clockMass d.x.D.N d.x.D.β d.x.D.ρ = _
    rw [hDN, hDβ, hDρ]; rfl
  have hM0 : 0 < d.x.M := by
    rw [hM_eq]; exact mul_pos hn0 (mul_pos (pow_pos hβ 2) hρpos)
  have hS_eq : d.D.s = (n:ℝ) ^ (-(4/25:ℝ)) / s.β := by
    show d.x.D.s = _
    rw [hDs]; rfl
  have hS0 : 0 < d.D.s := by
    rw [hS_eq]; exact div_pos (Real.rpow_pos_of_pos hn0 _) hβ
  have hℓ_eq : SKSharp.BudgetScale.ell d.D.N = 1 + Real.log n / 5 := by
    show SKSharp.BudgetScale.ell d.x.D.N = _
    rw [hDN]
    unfold SKSharp.BudgetScale.ell SKSharp.radius
    rw [Real.log_rpow hn0]; ring
  have hthermal : d.H * (SKSharp.BudgetScale.ell d.D.N) ^ 100 ≤
      (s.β * (3128/3:ℝ) ^ 100) * d.D.s := by
    rw [hH_eq, hr_eq, hℓ_eq, hS_eq]
    have hz := zp_thermal n hn2 d.x.A hA1 hAle
    have hKS : s.β * (3128/3:ℝ) ^ 100 * ((n:ℝ) ^ (-(4/25:ℝ)) / s.β)
        = (3128/3:ℝ) ^ 100 * (n:ℝ) ^ (-(4/25:ℝ)) := by
      field_simp
    rw [hKS]; exact hz
  have hrA : d.x.r ^ 7 * d.x.A ^ (17/500:ℝ) ≤ 1 := by
    rw [hr_eq]; exact zp_r n hn2 d.x.A hA1 hAle
  have hIv : 0 ≤ SKUpper.integratedVariance d.x.D d.x.η := by
    unfold SKUpper.integratedVariance
    exact MeasureTheory.integral_nonneg fun q =>
      MeasureTheory.integral_nonneg fun z => sq_nonneg _
  have hLA : 0 ≤ Real.log d.x.A := Real.log_nonneg hA1
  have hWk : (k:ℝ) ≤ d.W k := by
    show (k:ℝ) ≤ (k:ℝ) * (1 + Real.log d.x.A)
    exact le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith)
  have hD2 : d.D₂ ≤ d.W k * d.x.r ^ 2 * d.x.A ^ (-(2/3:ℝ)) :=
    le_trans hG.bounds.replica.2
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWk (sq_nonneg _))
        (Real.rpow_nonneg (by linarith) _))
  have hkey := zp_core (d.W k) d.x.r d.x.A d.H d.x.M d.D.s (SKSharp.BudgetScale.ell d.D.N)
    d.D₂ (SKUpper.integratedVariance d.x.D d.x.η) (s.β * (3128/3:ℝ) ^ 100)
    (by linarith) hK0 hr0 hA1 hM0 hS0 hH_eq hD2 hIv hthermal hrA
  have hE : d.err k 2 = (d.W k) ^ 5 * d.H ^ 2 * d.D₂ + (d.W k) ^ 5 * d.H * d.x.r ^ 10 := by
    simp [SKSharp.ShortOrderedData.err, SKSharp.ShortOrderedData.price]
  have hle : (d.W k) ^ 12 * (d.err k 2 + d.paid k + d.x.r ^ 4 * d.x.A ^ (-(3/100:ℝ))
      + d.H / d.x.M) ≤ (d.W k) ^ 40 * d.goal := by
    rw [hE]
    exact hkey
  unfold SKSharp.ShortOrderedData.Cost at hC
  unfold SKSharp.ShortOrderedData.Pay SKSharp.ShortOrderedData.Cost
  exact ⟨hC.1, hC.2.trans hle⟩

end SKSharp.Short.Proofs
