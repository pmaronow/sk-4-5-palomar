module
public import SX.Short.Statements.OrderedDelay

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology ENNReal
open UpperFlank BudgetScale

private theorem closedBand_measurable (D : Trial) (top A v : ℝ) :
    MeasurableSet (closedBand D top A v) := by
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  exact (hc measurableSet_Icc).inter
    (measurableSet_le (measurable_subtype_coe.add_const _) measurable_const)

private theorem eta_le_closed (O D : Trial) (top C : ℝ) (i : ℕ) (far : ℝ)
    (U : Finset (ℝ × ℝ)) :
    earlyLongBand O D top C i far U ≤
      (fineMeasure O D (bandValue D.s i)).restrict
        (closedBand D top (D.ρ / hardStart D.N) (bandValue D.s i)) := by
  have h1 : earlyLongBand O D top C i far U ≤ earlyLongOriginal O D top i far U := by
    unfold earlyLongBand; exact Measure.restrict_le_self
  have h2 : earlyLongOriginal O D top i far U ≤
      coarseRetainedBand O D top (D.ρ / hardStart D.N)
        (SKSharp.UpperFlank.width (radius D.N) (D.ρ / hardStart D.N)) i U := by
    unfold earlyLongOriginal; exact Measure.restrict_le_self
  have h3 : coarseRetainedBand O D top (D.ρ / hardStart D.N)
        (SKSharp.UpperFlank.width (radius D.N) (D.ρ / hardStart D.N)) i U ≤
      baseBand O D top (D.ρ / hardStart D.N) i := by
    unfold coarseRetainedBand trimmedMeasure
    exact Measure.restrict_le_self.trans Measure.restrict_le_self
  have h4 : baseBand O D top (D.ρ / hardStart D.N) i ≤
      (fineMeasure O D (bandValue D.s i)).restrict
        (closedBand D top (D.ρ / hardStart D.N) (bandValue D.s i)) := by
    unfold baseBand
    exact Measure.restrict_mono inter_subset_right le_rfl
  exact h1.trans (h2.trans (h3.trans h4))

private theorem rpow_three {A : ℝ} : A ^ (3:ℝ) = A ^ 3 := by
  rw [← Real.rpow_natCast]; norm_num

private theorem sq_width_le {A : ℝ} (hA : 1 ≤ A) :
    (A ^ (89/100:ℝ)) ^ 2 ≤ A ^ 3 := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  rw [← Real.rpow_natCast (A ^ (89/100:ℝ)) 2, ← Real.rpow_mul hA0.le, ← rpow_three]
  exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

private theorem scale_width_sq {A r : ℝ} (hA : 1 ≤ A) :
    (r * A ^ (89/100:ℝ)) ^ 2 ≤ A ^ 3 * (r * A ^ (-(1/3):ℝ)) ^ 2 := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h1 : (A ^ (-(1/3):ℝ)) ^ 2 * A ^ 3 = A ^ (7/3:ℝ) := by
    rw [← Real.rpow_natCast (A ^ (-(1/3):ℝ)) 2, ← Real.rpow_mul hA0.le, ← rpow_three,
      ← Real.rpow_add hA0]
    norm_num
  have h2 : A ^ (89/50:ℝ) ≤ A ^ (7/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h3 : (A ^ (89/100:ℝ)) ^ 2 = A ^ (89/50:ℝ) := by
    rw [← Real.rpow_natCast (A ^ (89/100:ℝ)) 2, ← Real.rpow_mul hA0.le]
    norm_num
  calc (r * A ^ (89/100:ℝ)) ^ 2 = r ^ 2 * (A ^ (89/100:ℝ)) ^ 2 := by ring
    _ = r ^ 2 * A ^ (89/50:ℝ) := by rw [h3]
    _ ≤ r ^ 2 * A ^ (7/3:ℝ) := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    _ = A ^ 3 * (r * A ^ (-(1/3):ℝ)) ^ 2 := by rw [← h1]; ring

private theorem rank_width_le {A r v : ℝ} (hA : 0 < A) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hr : r * A ^ (503/500:ℝ) ≤ 1) : rankWidth r A ≤ v := by
  have hpos : 0 ≤ A ^ (-(501/500:ℝ)) := Real.rpow_nonneg hA.le _
  have he : A ^ (1/250:ℝ) = A ^ (503/500:ℝ) * A ^ (-(501/500:ℝ)) := by
    rw [← Real.rpow_add hA]; norm_num
  unfold rankWidth
  calc r * A ^ (1/250:ℝ) = (r * A ^ (503/500:ℝ)) * A ^ (-(501/500:ℝ)) := by
        rw [he]; ring
    _ ≤ 1 * A ^ (-(501/500:ℝ)) := mul_le_mul_of_nonneg_right hr hpos
    _ ≤ v := by rw [one_mul]; exact hv

private theorem prim_alg {k W S A t Y : ℝ} (hk : 3 ≤ k) (hW : 0 < W)
    (hWS : W ^ 2 ≤ A ^ 3 * S ^ 2) (ht : 0 < t) (hY : Y ≤ 73 * t ^ 18)
    (h73 : 73 * A ^ 3 * t ^ 8 ≤ 1) :
    W ^ 2 * (2 * (k ^ 2 * S ^ 2 / W ^ 2) + Y / t ^ 10) ≤ k ^ 3 * S ^ 2 := by
  have hW2 : W ^ 2 ≠ 0 := (pow_pos hW 2).ne'
  have hk2 : (9:ℝ) ≤ k ^ 2 := by nlinarith only [hk]
  have hk3' : 3 * k ^ 2 ≤ k ^ 3 := by
    have := mul_le_mul_of_nonneg_left hk (sq_nonneg k)
    linarith only [this, show k ^ 3 = k ^ 2 * k by ring]
  have hXd : Y / t ^ 10 ≤ 73 * t ^ 8 := by
    rw [div_le_iff₀ (pow_pos ht 10)]
    calc Y ≤ 73 * t ^ 18 := hY
      _ = 73 * t ^ 8 * t ^ 10 := by ring
  have hkey1 : W ^ 2 * (2 * (k ^ 2 * S ^ 2 / W ^ 2)) = 2 * k ^ 2 * S ^ 2 := by
    rw [show W ^ 2 * (2 * (k ^ 2 * S ^ 2 / W ^ 2)) =
        2 * k ^ 2 * S ^ 2 * (W ^ 2 * (W ^ 2)⁻¹) by ring, mul_inv_cancel₀ hW2, mul_one]
  have hP1 : W ^ 2 * (Y / t ^ 10) ≤ W ^ 2 * (73 * t ^ 8) :=
    mul_le_mul_of_nonneg_left hXd (sq_nonneg W)
  have hS : 0 ≤ S ^ 2 := sq_nonneg S
  have hkey2 : W ^ 2 * (73 * t ^ 8) ≤ S ^ 2 := by
    calc W ^ 2 * (73 * t ^ 8) ≤ A ^ 3 * S ^ 2 * (73 * t ^ 8) :=
          mul_le_mul_of_nonneg_right hWS (by positivity)
      _ = S ^ 2 * (73 * A ^ 3 * t ^ 8) := by ring
      _ ≤ S ^ 2 * 1 := mul_le_mul_of_nonneg_left h73 hS
      _ = S ^ 2 := mul_one _
  have hkk : 2 * k ^ 2 * S ^ 2 + S ^ 2 ≤ k ^ 3 * S ^ 2 := by
    calc 2 * k ^ 2 * S ^ 2 + S ^ 2 = (2 * k ^ 2 + 1) * S ^ 2 := by ring
      _ ≤ k ^ 3 * S ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hk3', hk2]) hS
  have hexp : W ^ 2 * (2 * (k ^ 2 * S ^ 2 / W ^ 2) + Y / t ^ 10) =
      W ^ 2 * (2 * (k ^ 2 * S ^ 2 / W ^ 2)) + W ^ 2 * (Y / t ^ 10) := by ring
  rw [hexp, hkey1]
  linarith only [hP1, hkey2, hkk]

set_option maxHeartbeats 1000000 in
public theorem ShortOrderedValid : SKSharp.ShortOrderedValidStatement := by
  unfold SKSharp.ShortOrderedValidStatement SKSharp.ShortOrderedAlong
  intro s
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk3r : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hβ0 : 0 < s.β := zero_lt_one.trans s.beta
  have hβ2 : 0 < s.β ^ 2 := pow_pos hβ0 2
  have hBE := budgetEnvelope_eventually (J := 2) (D := 1) (A := 12) (C := (k:ℝ)+4)
    (B₀ := (k:ℝ)) (c := s.β ^ 2) (p := 100*(s.B+1)+3*s.B+6) (b := 21)
    (by norm_num) (by norm_num) (by linarith only [hk0]) hk1 hβ2
  have e1 := polylog_to_root (A := 1) le_rfl (3*s.B)
  have e2 := polylog_to_root (A := 500) (by norm_num) (6+3*s.B)
  have e3 := polylog_to_root (A := 10) (by norm_num) 4
  have e4 := polylog_to_root (A := 16*(k:ℝ)^4)
    (by have := one_le_pow₀ hk1 (n := 4); linarith only [this]) 84
  have e5 := polylog_to_root (A := 2) (by norm_num) 0
  have e6 := polylog_to_root (A := (k:ℝ)) hk1 (100*(s.B+1))
  have e7 := root_small_multiple (A := 73) (p := 7) (by norm_num)
  have e8 := root_small_multiple (A := 1/(1-s.top)) (p := 50) (by norm_num)
  filter_upwards [hBE, e1, e2, e3, e4, e5, e6, e7, e8, eventually_gt_atTop 0]
    with n eBE f1 f2 f3 f4 f5 f6 f7 f8 hn
  intro d _hkA hG hLP b E hInn

  have hN : d.x.O.N = n := d.x.time.1
  have hβO : d.x.O.β = s.β := d.x.time.2.1
  have hρO : d.x.O.ρ = d.x.ρ := d.x.time.2.2.1
  have hr0 : 0 < radius n := radius_pos hn
  have hr0' : 0 ≤ d.x.r := by
    show 0 ≤ radius d.x.O.N
    rw [hN]; exact hr0.le
  have ht0 : 0 < root n := root_pos hn
  have ht1 : root n ≤ 1 := root_le hn
  have hrn : d.x.r = radius n := by
    show radius d.x.O.N = radius n
    rw [hN]
  have hrt : d.x.r = root n ^ 100 := hrn.trans (root_pow n).symm
  have hHS : 0 < hardStart n := pow_pos hr0 2
  have hAeq : d.x.A = d.x.ρ / hardStart n := by
    show d.x.O.ρ / hardStart d.x.O.N = d.x.ρ / hardStart n
    rw [hN, hρO]
  have hA1 : 1 ≤ d.x.A := by
    rw [hAeq, le_div_iff₀ hHS]
    linarith only [d.x.hρ]
  have hA0 : 0 < d.x.A := zero_lt_one.trans_le hA1
  have hAle : d.x.A ≤ ell n ^ s.B := by
    have h := d.x.poly
    rw [hN, hρO] at h
    rw [hAeq]; exact h
  have hVlo : d.x.A ^ (-(501/500:ℝ)) ≤ d.x.v := d.x.high
  have hvle : d.x.v ≤ 1 := d.x.band
  have hv0 : 0 < d.x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hVlo
  have hW0 : 0 < d.x.W :=
    mul_pos (by rw [hrn]; exact hr0) (Real.rpow_pos_of_pos hA0 _)
  have hWr : radius n ≤ d.x.W := by
    show radius n ≤ d.x.r * d.x.A ^ (89/100:ℝ)
    rw [← hrn]
    exact le_mul_of_one_le_right hr0' (Real.one_le_rpow hA1 (by norm_num))
  have hWS : d.x.W ^ 2 ≤ d.x.A ^ 3 * d.scale ^ 2 := scale_width_sq hA1

  have hℓ1 : 1 ≤ ell n := ell_ge_one hn
  have hℓ0 : 0 ≤ ell n := zero_le_one.trans hℓ1
  have f1' : ell n ^ (3*s.B) ≤ (root n)⁻¹ := by simpa only [one_mul] using f1
  have f5' : (2:ℝ) ≤ (root n)⁻¹ := by simpa only [pow_zero, mul_one] using f5
  have hAt3 : d.x.A ^ 3 ≤ ell n ^ (3*s.B) := by
    calc d.x.A ^ 3 ≤ (ell n ^ s.B) ^ 3 := pow_le_pow_left₀ hA0.le hAle 3
      _ = ell n ^ (3*s.B) := by ring
  have hAt3t : d.x.A ^ 3 ≤ (root n)⁻¹ := hAt3.trans f1'
  have hv_inv : d.x.v⁻¹ ≤ ell n ^ (3*s.B) := by
    have h := inv_anti₀ (Real.rpow_pos_of_pos hA0 _) hVlo
    rw [Real.rpow_neg hA0.le, inv_inv] at h
    have h2 : d.x.A ^ (501/500:ℝ) ≤ d.x.A ^ 3 := by
      calc d.x.A ^ (501/500:ℝ) ≤ d.x.A ^ (3:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
        _ = d.x.A ^ 3 := rpow_three
    exact h.trans (h2.trans hAt3)
  have hvt : root n ≤ d.x.v := by
    have h : d.x.v⁻¹ ≤ (root n)⁻¹ := hv_inv.trans f1'
    exact (inv_le_inv₀ hv0 ht0).1 h

  have hLnn : 0 ≤ UpperFlank.fineDensity d.x.A d.x.v := by
    unfold UpperFlank.fineDensity; positivity
  have hL : UpperFlank.fineDensity d.x.A d.x.v ≤ 4 * ell n ^ (3*s.B) := by
    unfold UpperFlank.fineDensity
    have h1 : d.x.A ^ (51/50:ℝ) ≤ d.x.A ^ 3 := by
      calc d.x.A ^ (51/50:ℝ) ≤ d.x.A ^ (3:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
        _ = d.x.A ^ 3 := rpow_three
    have h2 : Real.sqrt d.x.v ≤ 1 := by
      have := Real.sqrt_le_sqrt hvle
      rwa [Real.sqrt_one] at this
    have h3 : 0 ≤ Real.sqrt d.x.v := Real.sqrt_nonneg _
    calc 4 * d.x.A ^ (51/50:ℝ) * Real.sqrt d.x.v ≤ 4 * d.x.A ^ 3 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 h3 (by positivity)
      _ ≤ 4 * ell n ^ (3*s.B) := by rw [mul_one]; linarith only [hAt3]

  have hX : (((2 * BudgetScale.order n : ℕ) : ℝ) + 1) ^ 3 *
      UpperFlank.fineDensity d.x.A d.x.v ≤ (root n)⁻¹ := by
    have hOrd1 := BudgetScale.order_cast_bound hn
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hOrd1 3) hL hLnn
      (by positivity)
    calc _ ≤ (5 * ell n ^ 2) ^ 3 * (4 * ell n ^ (3*s.B)) := h
      _ = 500 * ell n ^ (6+3*s.B) := by ring
      _ ≤ (root n)⁻¹ := f2
  have hM : 1 + ((BudgetScale.order n : ℝ) + 1) ^ 2 ≤ (root n)⁻¹ := by
    have hOrd2 := (BudgetScale.order_bounds hn).2
    have hℓ2 : (1:ℝ) ≤ ell n ^ 2 := one_le_pow₀ hℓ1
    have h1 : (BudgetScale.order n : ℝ) + 1 ≤ 3 * ell n ^ 2 := by
      linarith only [hOrd2, hℓ2]
    have h2 : ((BudgetScale.order n : ℝ) + 1) ^ 2 ≤ (3 * ell n ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (1:ℝ) ≤ ell n ^ 4 := one_le_pow₀ hℓ1
    have h5 : (3 * ell n ^ 2) ^ 2 = 9 * ell n ^ 4 := by ring
    have h4 : 1 + ((BudgetScale.order n : ℝ) + 1) ^ 2 ≤ 10 * ell n ^ 4 := by
      linarith only [h2, h5, h3]
    exact h4.trans f3
  have hP : (2 * ((k:ℝ) * ell n ^ 21)) ^ (2 * 1 + 2) ≤ (root n)⁻¹ := by
    have h : (2 * ((k:ℝ) * ell n ^ 21)) ^ (2 * 1 + 2) = 16 * (k:ℝ) ^ 4 * ell n ^ 84 := by
      ring
    rw [h]; exact f4
  have hJ : ((1:ℕ):ℝ) + 1 ≤ (root n)⁻¹ := by
    norm_num; linarith only [f5']
  have hK1 : (1:ℝ) ≤ (root n)⁻¹ := by linarith only [f5']
  have hE' : E ≤ root n ^ 299 := by
    have h1 : E ≤ ((k:ℝ) * ell n ^ (100*(s.B+1))) * d.x.r ^ 3 := hInn.1.2
    have h2 : ((k:ℝ) * ell n ^ (100*(s.B+1))) * d.x.r ^ 3 ≤ (root n)⁻¹ * d.x.r ^ 3 :=
      mul_le_mul_of_nonneg_right f6 (pow_nonneg hr0' 3)
    refine h1.trans (h2.trans (le_of_eq ?_))
    rw [hrt, show (root n ^ 100) ^ 3 = root n * root n ^ 299 by ring, ← mul_assoc,
      inv_mul_cancel₀ ht0.ne', one_mul]
  have hl : ((2:ℝ) ^ (BudgetScale.cutoff n))⁻¹ ≤ root n ^ 1000 :=
    BudgetScale.cutoff_decay hn
  have h8 : (root n) ^ 50 ≤ 1 - s.top := by
    have hpos : 0 < 1 - s.top := by linarith only [s.interior.2]
    have := f8
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos] at this
    exact this

  have hLC : UpperFlank.fineDensity d.x.A d.x.v ≤
      ((k:ℝ) + 4) * ell n ^ (100*(s.B+1)+3*s.B+6) := by
    have hp : ell n ^ (3*s.B) ≤ ell n ^ (100*(s.B+1)+3*s.B+6) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    exact hL.trans (mul_le_mul (by linarith only [hk0]) hp (pow_nonneg hℓ0 _) (by positivity))
  have hvC : (d.x.v)⁻¹ ≤ ((k:ℝ) + 4) * ell n ^ (100*(s.B+1)+3*s.B+6) := by
    have hp : ell n ^ (3*s.B) ≤ ell n ^ (100*(s.B+1)+3*s.B+6) :=
      pow_le_pow_right₀ hℓ1 (by omega)
    exact hv_inv.trans (hp.trans (le_mul_of_one_le_left (pow_nonneg hℓ0 _)
      (by linarith only [hk0])))
  have hKC : (1:ℝ) ≤ ((k:ℝ) + 4) * ell n ^ (100*(s.B+1)+3*s.B+6) := by
    have h1p : (1:ℝ) ≤ ell n ^ (100*(s.B+1)+3*s.B+6) := one_le_pow₀ hℓ1
    calc (1:ℝ) ≤ ell n ^ (100*(s.B+1)+3*s.B+6) := h1p
      _ ≤ ((k:ℝ) + 4) * ell n ^ (100*(s.B+1)+3*s.B+6) :=
          le_mul_of_one_le_left (pow_nonneg hℓ0 _) (by linarith only [hk0])
  have hEC : E ≤ ((k:ℝ) + 4) * ell n ^ (100*(s.B+1)+3*s.B+6) * radius n ^ 3 := by
    have h1 := hInn.1.2
    rw [hrn] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le 3))
    exact mul_le_mul (by linarith only [hk0])
      (pow_le_pow_right₀ hℓ1 (by omega)) (pow_nonneg hℓ0 _) (by positivity)
  have hBA := eBE 1 0 (by norm_num)
    (by
      simp only [Nat.cast_zero, zero_add, one_mul]
      exact Real.one_le_rpow hℓ1 (by norm_num))
    d.x.W (UpperFlank.fineDensity d.x.A d.x.v) d.x.v 1 E (d.B k) hWr hLnn hv0 zero_le_one
    hInn.1.1 hLC hvC hKC hEC
  dsimp only at hBA
  obtain ⟨hB1, -, hc0, hp', -, hsec⟩ := hBA
  have hWt : root n ^ 100 ≤ d.x.W := by rw [root_pow n]; exact hWr
  have hW2 : d.x.W ^ 2 ≤ 1 := by
    have h1 : d.x.W ^ 2 ≤ d.x.r ^ 2 * d.x.A ^ 3 := by
      rw [show d.x.W = d.x.r * d.x.A ^ (89/100:ℝ) from rfl, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_width_le hA1) (sq_nonneg _)
    have h2 : d.x.r ^ 2 * d.x.A ^ 3 ≤ (root n) ^ 200 * (root n)⁻¹ := by
      rw [hrt, show (root n ^ 100) ^ 2 = root n ^ 200 by ring]
      exact mul_le_mul_of_nonneg_left hAt3t (by positivity)
    have h3 : (root n) ^ 200 * (root n)⁻¹ ≤ 1 := by
      rw [show (root n) ^ 200 = (root n) ^ 199 * root n by ring, mul_assoc,
        mul_inv_cancel₀ ht0.ne', mul_one]
      exact pow_le_one₀ ht0.le ht1
    linarith only [h1, h2, h3]

  have hEarly : d.x.ρ / hardStart n ≤ (radius n) ^ (-(7/20:ℝ)) := by
    have h := d.x.cap
    rw [hN, hρO] at h
    exact h
  have hVr : rankCut (d.x.ρ / hardStart n) ≤ d.x.v := by
    rw [← hAeq]; exact hVlo
  have h503 : d.x.A ^ (503/500:ℝ) ≤ d.x.A ^ 3 := by
    calc d.x.A ^ (503/500:ℝ) ≤ d.x.A ^ (3:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
      _ = d.x.A ^ 3 := rpow_three
  have hr1 : radius n * d.x.A ^ (503/500:ℝ) ≤ 1 := by
    calc radius n * d.x.A ^ (503/500:ℝ) ≤ radius n * (root n)⁻¹ :=
          mul_le_mul_of_nonneg_left (h503.trans hAt3t) hr0.le
      _ = root n ^ 99 := by
          rw [← root_pow n, show root n ^ 100 = root n ^ 99 * root n by ring, mul_assoc,
            mul_inv_cancel₀ ht0.ne', mul_one]
      _ ≤ 1 := pow_le_one₀ ht0.le ht1
  have hWr' : rankWidth (radius n) (d.x.ρ / hardStart n) ≤ d.x.v := by
    rw [← hAeq]; exact rank_width_le hA0 hVlo hr1
  have hD0 := fineMeasure_density (D := d.x.D) (O := d.x.O) (β := s.β) (ρ := d.x.ρ)
    (v := d.x.v) d.x.size d.x.time d.x.hρ hEarly hVr hWr' d.x.penalty
  rw [← hAeq] at hD0

  have hDN : d.x.D.N = n := hN
  have hβD : d.x.D.β = s.β := hβO
  have hAD : d.x.D.ρ / hardStart n = d.x.A := by
    rw [hAeq]
    show d.x.O.ρ / hardStart n = d.x.ρ / hardStart n
    rw [hρO]
  have hN2 : 2 ≤ d.x.D.N := by
    show 2 ≤ d.x.O.N
    rw [hN]; exact d.x.size
  have hρD : 0 < d.x.D.ρ := by
    show 0 < d.x.O.ρ
    rw [hρO]; exact lt_of_lt_of_le hHS d.x.hρ
  have hMc : s.β ^ 2 / (root n) ^ 300 ≤
      clockMass d.x.D.N d.x.D.β d.x.D.ρ := by
    rw [physical_clockMass hn hDN, hβD, hAD]
    have h300 : (root n) ^ 300 = (radius n) ^ 3 := by
      rw [← root_pow n]; ring
    rw [h300]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hA1)
      (pow_nonneg hr0.le 3)
  have hEv : Even (1 + 1) := by decide
  have hfmb : Measurable (shortOrderedEnd b) := by
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have := hG.geom.finite
  have hsub : d.χ.map (shortOrderedEnd b) ≤
      (fineMeasure d.x.O d.x.D (bandValue d.x.D.s d.x.i)).restrict
        (closedBand d.x.D s.top d.x.A d.x.v) :=
    (hG.geom.dom b).trans (eta_le_closed d.x.O d.x.D s.top s.C d.x.i s.K.far d.x.U)
  have hmapFm : d.χ.map (shortOrderedEnd b) ≤ fineMeasure d.x.O d.x.D d.x.v :=
    hsub.trans Measure.restrict_le_self
  have hmapF : d.χ.map (shortOrderedEnd b) ≤ freeMeasure d.x.D :=
    hmapFm.trans (fineMeasure_free _ _ _)
  have hmass : d.χ.real univ ≤ 1 := by
    have h1 : d.χ univ ≤ freeMeasure d.x.D univ := by
      have h := Measure.le_iff'.1 hmapF univ
      rwa [Measure.map_apply hfmb MeasurableSet.univ, Set.preimage_univ] at h
    have hfu : freeMeasure d.x.D univ = ENNReal.ofReal (1 - d.x.D.s) := by
      rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ]
    have h2 : d.χ univ ≤ ENNReal.ofReal 1 := by
      calc d.χ univ ≤ freeMeasure d.x.D univ := h1
        _ = ENNReal.ofReal (1 - d.x.D.s) := hfu
        _ ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal (by linarith only [d.x.D.floorRange.1])
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one h2
  have hae : ∀ᵐ z ∂d.χ, shortOrderedEnd b z ∈ closedBand d.x.D s.top d.x.A d.x.v := by
    have h1 : ∀ᵐ q ∂((fineMeasure d.x.O d.x.D d.x.v).restrict
        (closedBand d.x.D s.top d.x.A d.x.v)),
        q ∈ closedBand d.x.D s.top d.x.A d.x.v :=
      ae_restrict_mem (closedBand_measurable _ _ _ _)
    exact ae_of_ae_map hfmb.aemeasurable (ae_mono hsub h1)
  have hCDF : ∀ᵐ z ∂d.χ, d.x.v ≤ cdf d.x.D (shortOrderedEnd b z) :=
    hae.mono fun z hz => by
      have hz' := hz
      unfold closedBand at hz'
      exact hz'.1.1
  have hHead : ∀ᵐ z ∂d.χ, (shortOrderedEnd b z : ℝ) + (root n) ^ 50 ≤ 1 :=
    hae.mono fun z hz => by
      have hz' := hz
      unfold closedBand at hz'
      have hz2 : (shortOrderedEnd b z : ℝ) + d.x.A ^ (-(13/25:ℝ)) ≤ s.top := hz'.2
      linarith only [hz2, h8, Real.rpow_nonneg hA0.le (-(13/25:ℝ))]
  have hLM := list_marginal (χ := d.χ) (f := shortOrderedEnd b)
    (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩) (v := d.x.v) (U := 1)
    (K := UpperFlank.fineDensity d.x.A d.x.v) (D := d.x.D) (O := d.x.O) hfmb hmass
    zero_le_one hLnn hD0
    (by rw [ENNReal.ofReal_one, one_smul]; exact hmapFm)
    (Filter.Eventually.of_forall fun z => ⟨(shortOrderedEnd b z).2.1, (shortOrderedEnd b z).2.2⟩)
  have hMarg : Delay.Marginal d.χ (fun z => (shortOrderedEnd b z : ℝ))
      (UpperFlank.fineDensity d.x.A d.x.v) := by
    simpa only [one_mul] using hLM.2.2
  have hDom := hLM.1
  have hLPb := hLP b
  have hV := balanced_valid (D := d.x.D) (χ := d.χ) (f := shortOrderedEnd b)
    (t := root n) (W := d.x.W) (L := UpperFlank.fineDensity d.x.A d.x.v)
    (B := (k:ℝ) * ell n ^ 21) (v := d.x.v) (K := 1) (E := E) (R := d.B k)
    (m := BudgetScale.order n) (j := 1) (l := BudgetScale.cutoff n) (c := s.β ^ 2)
    hN2 hρD hfmb ht0 hB1 hWt hvt hβ2 hMc hc0 hp' hHead hCDF hEv hMarg
    zero_le_one hDom hInn.2
    (hLPb.2.2.mono fun z hz => (hz (2 * (2 * (2 * BudgetScale.order n + 2))) (by simp)).1)
    (hLPb.2.2.mono fun z hz => (hz (2 * (2 * (2 * BudgetScale.order n + 2))) (by simp)).2)
    (hLPb.2.2.mono fun z hz => (hz ((2 + BudgetScale.cutoff n) * (BudgetScale.order n + 1))
      (by simp)).1)
    hLPb.2.1
  have hLoss := BudgetScale.loss_bound (t := root n) (W := d.x.W)
    (L := UpperFlank.fineDensity d.x.A d.x.v) (B := (k:ℝ) * ell n ^ 21) (v := d.x.v)
    (K := 1) (E := E) (R := d.B k) ht0 ht1 hWt hLnn hB1 hvt zero_le_one hK1 hInn.1.1 hE'
    (BudgetScale.order n) 1 (BudgetScale.cutoff n) hJ hX hM hP hl
  dsimp only at hLoss
  dsimp only [ShortOrderedData.Valid, ShortOrderedData.delayData]
  set U := balanced (root n) d.x.W (UpperFlank.fineDensity d.x.A d.x.v) ((k:ℝ) * ell n ^ 21)
    d.x.v 1 E (d.B k) (BudgetScale.order n) 1 (BudgetScale.cutoff n) with hU
  have h73 : 73 * d.x.A ^ 3 * root n ^ 8 ≤ 1 := by
    have htne : root n ≠ 0 := ht0.ne'
    have h1 : 73 * d.x.A ^ 3 * root n ^ 8 ≤ 73 * (root n)⁻¹ * root n ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAt3t (by norm_num))
        (by positivity)
    have h2 : 73 * (root n)⁻¹ * root n ^ 8 = 73 * root n ^ 7 := by
      calc 73 * (root n)⁻¹ * root n ^ 8 = 73 * root n ^ 7 * ((root n)⁻¹ * root n) := by ring
        _ = 73 * root n ^ 7 := by rw [inv_mul_cancel₀ htne, mul_one]
    linarith only [h1, h2, f7]
  refine ⟨hV, rfl, ?_, rfl, ?_, ?_⟩
  · show root n ^ 50 = Real.sqrt d.x.r
    rw [hrt, show (root n) ^ 100 = (root n ^ 50) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg ht0.le 50)]
  · unfold SKSharp.Moving.primary
    rw [BudgetScale.threshold_pow hn]
    have hR : U.R = d.B k := rfl
    rw [hR]
    exact prim_alg hk3r hW0 hWS ht0 hLoss h73
  · have hsec' : SKSharp.Moving.secondary U (BudgetScale.threshold n) ≤ radius n ^ (12:ℕ) := by
      refine hsec.trans (le_of_eq ?_)
      rw [show (12:ℝ) * (((0:ℕ):ℝ) + 1) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc d.x.W ^ 2 * SKSharp.Moving.secondary U (BudgetScale.threshold n)
        ≤ d.x.W ^ 2 * radius n ^ 12 := mul_le_mul_of_nonneg_left hsec' (sq_nonneg _)
      _ ≤ 1 * radius n ^ 12 := mul_le_mul_of_nonneg_right hW2 (by positivity)
      _ = d.x.r ^ 12 := by rw [one_mul, hrn]

end SKSharp.Short.Proofs
