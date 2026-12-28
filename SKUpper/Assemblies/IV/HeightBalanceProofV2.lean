module
public import SKUpper.Statements.IV.HeightCutsV2

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

private theorem powr (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (q : ℝ) (m : ℕ) (h : (n : ℝ) * q = m) :
    (x ^ n) ^ q = x ^ m := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, h, Real.rpow_natCast]

private theorem powrn (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (q : ℝ) (m : ℕ) (h : (n : ℝ) * q = -(m : ℝ)) :
    (x ^ n) ^ q = (x ^ m)⁻¹ := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, h, Real.rpow_neg hx, Real.rpow_natCast]

private theorem root (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : n ≠ 0) : ∃ w, 0 < w ∧ x = w ^ n :=
  ⟨x ^ ((n : ℝ)⁻¹), Real.rpow_pos_of_pos hx _, (Real.rpow_inv_natCast_pow hx.le hn).symm⟩

private theorem root0 (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : n ≠ 0) : ∃ w, 0 ≤ w ∧ x = w ^ n :=
  ⟨x ^ ((n : ℝ)⁻¹), Real.rpow_nonneg hx _, (Real.rpow_inv_natCast_pow hx hn).symm⟩

private theorem final_arith (C B Lk M v ρ e BV H nI1 nI2 n V lh ah lc ac I1 I2 IV : ℝ)
    (hC : 0 < C) (hB : 0 < B) (hLk : 0 ≤ Lk) (hM : 0 < M) (hv : 0 < v) (hv1 : v ≤ 1)
    (hρ : 0 < ρ) (hρv : ρ ≤ B * v) (hH : 0 < H) (hsH : Real.sqrt ρ ≤ B * H) (he : 0 ≤ e)
    (hV : 0 ≤ V) (hBV : V ≤ BV) (hn : n ≤ B * (1 + v / H + v / Real.sqrt ρ))
    (hnI1 : nI1 ≤ n) (hnI2 : nI2 ≤ 1)
    (hlh0 : 0 ≤ lh) (hlh : lh ≤ 8 / ρ * (2 * (ρ * e ^ (1/3 : ℝ)) * n + V))
    (hah0 : 0 ≤ ah) (hah : ah ≤ 2 * v) (hlc0 : 0 ≤ lc) (hlc : lc ≤ B * v)
    (hac0 : 0 ≤ ac) (hac : ac ≤ e ^ (2/3 : ℝ) / ρ)
    (h1 : I1 ≤ C * Lk * (nI1 / (M * v) + (M * v) ^ (-(2/3 : ℝ)) * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ)))
    (h2 : I2 ≤ C * Lk * (nI2 / (M * v) + (M * v) ^ (-(2/3 : ℝ)) * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ)))
    (hIV : IV ≤ I1 + I2) :
    IV ≤ C * ((B + 1) + 4 * (16 * (2 * B * (B + 1)) + 1) ^ 2 + (B + 1) ^ 2 + 16) * Lk *
      ((1 + v / Real.sqrt ρ + v / H) / (M * v) +
        M ^ (-(2/3 : ℝ)) * (ρ ^ (-(1/3 : ℝ)) * e ^ (2/9 : ℝ) +
          v ^ (-(1/3 : ℝ)) * (BV / ρ) ^ (2/3 : ℝ))) := by
  obtain ⟨w, hw, rfl⟩ := root v hv 6 (by norm_num)
  obtain ⟨r, hr, rfl⟩ := root ρ hρ 6 (by norm_num)
  obtain ⟨m, hm, rfl⟩ := root M hM 3 (by norm_num)
  obtain ⟨ε, hε, rfl⟩ := root0 e he 9 (by norm_num)
  have hBV0 : 0 ≤ BV / r ^ 6 := div_nonneg (hV.trans hBV) (by positivity)
  obtain ⟨b, hb, hbe⟩ := root0 _ hBV0 3 (by norm_num)
  have hBVb : BV = b ^ 3 * r ^ 6 := by
    rw [← hbe]; field_simp
  have hsq : Real.sqrt (r ^ 6) = r ^ 3 := by
    rw [show r ^ 6 = (r ^ 3) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  rw [hsq] at hsH hn ⊢
  rw [hbe]
  have hMv : m ^ 3 * w ^ 6 = (m * w ^ 2) ^ 3 := by ring
  rw [hMv, powrn _ (by positivity) 3 _ 2 (by norm_num)] at h1 h2
  rw [powrn _ hm.le 3 _ 2 (by norm_num), powrn _ hr.le 6 _ 2 (by norm_num),
    powr _ hε 9 _ 2 (by norm_num), powrn _ hw.le 6 _ 2 (by norm_num),
    powr _ hb 3 _ 2 (by norm_num)]
  rw [powr _ hε 9 _ 3 (by norm_num)] at hlh
  rw [powr _ hε 9 _ 6 (by norm_num)] at hac

  have hw1 : w ≤ 1 := by
    by_contra h; rw [not_le] at h
    have : 1 < w ^ 6 := one_lt_pow₀ h (by norm_num)
    linarith
  set N0 := 1 + w ^ 6 / r ^ 3 + w ^ 6 / H with hN0
  have hr3 : r ^ 3 ≤ (B + 1) * w ^ 3 := by
    have h6 : (r ^ 3) ^ 2 ≤ ((B + 1) * w ^ 3) ^ 2 := by
      have : B * w ^ 6 ≤ (B + 1) ^ 2 * w ^ 6 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith [sq_nonneg B]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6
  have hwH : w ^ 6 / H ≤ B * (w ^ 6 / r ^ 3) := by
    have h1H : 1 / H ≤ B / r ^ 3 := by
      rw [div_le_div_iff₀ hH (by positivity)]; linarith
    calc w ^ 6 / H = w ^ 6 * (1 / H) := by ring
      _ ≤ w ^ 6 * (B / r ^ 3) := by gcongr
      _ = _ := by ring
  have hw63 : w ^ 6 / r ^ 3 ≤ w ^ 3 / r ^ 3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le hw1 (n := 3)) (pow_pos hw 3).le
    linarith
  have h1le : 1 ≤ (B + 1) * (w ^ 3 / r ^ 3) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
  have hN0le : N0 ≤ 2 * (B + 1) * (w ^ 3 / r ^ 3) := by
    have : (1 + B) * (w ^ 6 / r ^ 3) ≤ (1 + B) * (w ^ 3 / r ^ 3) := by gcongr
    rw [hN0]; linarith
  have hN0ge : 1 ≤ N0 := by
    have : 0 ≤ w ^ 6 / r ^ 3 := by positivity
    have : 0 ≤ w ^ 6 / H := by positivity
    linarith
  set κ := 2 * B * (B + 1) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hnk : n ≤ κ * (w ^ 3 / r ^ 3) := by
    have : n ≤ B * N0 := by rw [hN0]; linarith
    calc n ≤ B * N0 := this
      _ ≤ B * (2 * (B + 1) * (w ^ 3 / r ^ 3)) := by gcongr
      _ = _ := by rw [hκ]; ring
  set c3 := 16 * κ + 1 with hc3
  have hc31 : 1 ≤ c3 := by linarith
  have hc3k : 16 * κ ≤ c3 ^ 3 := by
    have : c3 ≤ c3 ^ 3 := le_self_pow₀ hc31 (by norm_num)
    linarith
  set X := c3 * ε * w / r with hX
  set Y := 2 * b with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity

  have hlhXY : lh ≤ (X + Y) ^ 3 := by
    have hV' : V ≤ b ^ 3 * r ^ 6 := hBVb ▸ hBV
    have e1 : 8 / r ^ 6 * (2 * (r ^ 6 * ε ^ 3) * n + V) = 16 * ε ^ 3 * n + 8 * (V / r ^ 6) := by
      field_simp; ring
    have e2 : V / r ^ 6 ≤ b ^ 3 := by rw [div_le_iff₀ (by positivity)]; exact hV'
    have e3 : 16 * ε ^ 3 * n ≤ X ^ 3 := by
      calc 16 * ε ^ 3 * n ≤ 16 * ε ^ 3 * (κ * (w ^ 3 / r ^ 3)) := by gcongr
        _ = (16 * κ) * (ε * w / r) ^ 3 := by field_simp
        _ ≤ c3 ^ 3 * (ε * w / r) ^ 3 := by gcongr
        _ = X ^ 3 := by rw [hX]; field_simp
    have e4 : X ^ 3 + Y ^ 3 ≤ (X + Y) ^ 3 := by
      linarith [mul_nonneg (mul_nonneg hX0 hY0) hX0, mul_nonneg (mul_nonneg hX0 hY0) hY0]
    rw [e1] at hlh
    have : 8 * (V / r ^ 6) ≤ Y ^ 3 := by rw [hY]; linarith
    linarith
  have hlh23 : lh ^ (2/3 : ℝ) ≤ (X + Y) ^ 2 := by
    calc lh ^ (2/3 : ℝ) ≤ ((X + Y) ^ 3) ^ (2/3 : ℝ) := Real.rpow_le_rpow hlh0 hlhXY (by norm_num)
      _ = _ := powr _ (by positivity) 3 _ 2 (by norm_num)
  have hah13 : ah ^ (1/3 : ℝ) ≤ 2 * w ^ 2 := by
    calc ah ^ (1/3 : ℝ) ≤ ((2 * w ^ 2) ^ 3) ^ (1/3 : ℝ) := by
          apply Real.rpow_le_rpow hah0 _ (by norm_num)
          linarith [pow_pos hw 6]
      _ = _ := by rw [powr _ (by positivity) 3 _ 1 (by norm_num), pow_one]
  have hlc23 : lc ^ (2/3 : ℝ) ≤ ((B + 1) * w ^ 2) ^ 2 := by
    calc lc ^ (2/3 : ℝ) ≤ (((B + 1) * w ^ 2) ^ 3) ^ (2/3 : ℝ) := by
          apply Real.rpow_le_rpow hlc0 _ (by norm_num)
          have : B ≤ (B + 1) ^ 3 := by
            have := le_self_pow₀ (by linarith : (1:ℝ) ≤ B + 1) (by norm_num : 3 ≠ 0); linarith
          calc lc ≤ B * w ^ 6 := hlc
            _ ≤ (B + 1) ^ 3 * w ^ 6 := by gcongr
            _ = _ := by ring
      _ = _ := powr _ (by positivity) 3 _ 2 (by norm_num)
  have hac13 : ac ^ (1/3 : ℝ) ≤ ε ^ 2 / r ^ 2 := by
    calc ac ^ (1/3 : ℝ) ≤ ((ε ^ 2 / r ^ 2) ^ 3) ^ (1/3 : ℝ) := by
          apply Real.rpow_le_rpow hac0 _ (by norm_num)
          calc ac ≤ ε ^ 6 / r ^ 6 := hac
            _ = _ := by field_simp
      _ = _ := by rw [powr _ (by positivity) 3 _ 1 (by norm_num), pow_one]

  set Q := ((m * w ^ 2) ^ 2)⁻¹ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hMv0 : 0 < (m * w ^ 2) ^ 3 := by positivity
  have hnI1 : nI1 + nI2 ≤ (B + 1) * N0 := by
    have : n ≤ B * N0 := by rw [hN0]; linarith
    linarith
  set Te := (m ^ 2)⁻¹ * ((r ^ 2)⁻¹ * ε ^ 2) with hTe
  set Tb := (m ^ 2)⁻¹ * ((w ^ 2)⁻¹ * b ^ 2) with hTb
  have hTe0 : 0 ≤ Te := by positivity
  have hTb0 : 0 ≤ Tb := by positivity
  have k1 : Q * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ) ≤ 4 * c3 ^ 2 * Te + 16 * Tb := by
    calc Q * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ) ≤ Q * (X + Y) ^ 2 * (2 * w ^ 2) := by
          gcongr
      _ ≤ Q * (2 * X ^ 2 + 2 * Y ^ 2) * (2 * w ^ 2) := by
          gcongr; linarith [sq_nonneg (X - Y)]
      _ = 4 * c3 ^ 2 * Te + 16 * Tb := by
          rw [hQ, hX, hY, hTe, hTb]; field_simp; ring
  have k2 : Q * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ) ≤ (B + 1) ^ 2 * Te := by
    calc Q * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ) ≤ Q * ((B + 1) * w ^ 2) ^ 2 * (ε ^ 2 / r ^ 2) := by
          gcongr
      _ = (B + 1) ^ 2 * Te := by
          rw [hQ, hTe]; field_simp
  have k0 : nI1 / (m * w ^ 2) ^ 3 + nI2 / (m * w ^ 2) ^ 3 ≤ (B + 1) * (N0 / (m ^ 3 * w ^ 6)) := by
    rw [← hMv, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hnI1 (by positivity)
  set K0 := (B + 1) + 4 * c3 ^ 2 + (B + 1) ^ 2 + 16 with hK0
  have hN0' : 0 ≤ N0 / (m ^ 3 * w ^ 6) := by positivity
  have hsum : nI1 / (m * w ^ 2) ^ 3 + Q * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ) +
      (nI2 / (m * w ^ 2) ^ 3 + Q * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ)) ≤
      K0 * (N0 / (m ^ 3 * w ^ 6) + (Te + Tb)) := by
    have hc0 : 0 ≤ c3 ^ 2 := by positivity
    have a1 : (B + 1) * (N0 / (m ^ 3 * w ^ 6)) ≤ K0 * (N0 / (m ^ 3 * w ^ 6)) :=
      mul_le_mul_of_nonneg_right (by rw [hK0]; linarith [sq_nonneg (B + 1)]) hN0'
    have a2 : 4 * c3 ^ 2 * Te + (B + 1) ^ 2 * Te ≤ K0 * Te := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by rw [hK0]; linarith) hTe0
    have a3 : 16 * Tb ≤ K0 * Tb :=
      mul_le_mul_of_nonneg_right (by rw [hK0]; linarith [sq_nonneg (B + 1)]) hTb0
    linarith
  have hCL : 0 ≤ C * Lk := by positivity
  have hfin : IV ≤ C * Lk * (K0 * (N0 / (m ^ 3 * w ^ 6) + (Te + Tb))) := by
    calc IV ≤ I1 + I2 := hIV
      _ ≤ C * Lk * (nI1 / (m * w ^ 2) ^ 3 + Q * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ)) +
          C * Lk * (nI2 / (m * w ^ 2) ^ 3 + Q * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ)) := add_le_add h1 h2
      _ = C * Lk * (nI1 / (m * w ^ 2) ^ 3 + Q * lh ^ (2/3 : ℝ) * ah ^ (1/3 : ℝ) +
          (nI2 / (m * w ^ 2) ^ 3 + Q * lc ^ (2/3 : ℝ) * ac ^ (1/3 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hCL
  calc IV ≤ C * Lk * (K0 * (N0 / (m ^ 3 * w ^ 6) + (Te + Tb))) := hfin
    _ = _ := by rw [hTe, hTb]; ring

private theorem var_list_le (P : Level → ℝ) : ∀ (L : List (Set Level)),
    L.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y) →
    (L.map (fun A => eVariationOn P A)).sum ≤ eVariationOn P (⋃ A ∈ L, A)
  | [], _ => by simp
  | A :: L, h => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    have hU : (⋃ B ∈ A :: L, B) = A ∪ ⋃ B ∈ L, B := by
      ext x; simp
    rw [hU]
    calc eVariationOn P A + (L.map (fun A => eVariationOn P A)).sum
        ≤ eVariationOn P A + eVariationOn P (⋃ B ∈ L, B) := by
          gcongr; exact var_list_le P L h.2
      _ ≤ _ := eVariationOn.add_le_union P (fun x hx y hy => by
          simp only [Set.mem_iUnion] at hy
          obtain ⟨B, hB, hyB⟩ := hy
          exact h.1 B hB x hx y hyB)

private theorem slope_bound (D : Trial) (I J A : Set Level)
    (hJ : ∀ p ∈ J, p ∈ I ∧ D.ρ / 8 < imageMultiplier D p - 1)
    (hcont : ContinuousOn (fun p : Level => imageMultiplier D p) (closure I))
    (hS : ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
          scalarDisplacement D y - scalarDisplacement D x =
            ∫ p in (x : ℝ)..(y : ℝ), imageMultiplier D p - 1)
    (hAJ : A ⊆ J) (hA : IsIntervalPart A) (x y : Level) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≤ y) :
    D.ρ / 8 * ((y : ℝ) - x) ≤ scalarDisplacement D y - scalarDisplacement D x := by
  have hxI : x ∈ closure I := subset_closure (hJ x (hAJ hx)).1
  have hyI : y ∈ closure I := subset_closure (hJ y (hAJ hy)).1
  rw [hS x hxI y hyI hxy]
  have hxy' : (x : ℝ) ≤ y := hxy
  have hmem : ∀ t ∈ Icc (x : ℝ) y, (Set.projIcc (0 : ℝ) 1 zero_le_one t) ∈ J ∧
      ((Set.projIcc (0 : ℝ) 1 zero_le_one t : Level) : ℝ) = t := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨x.2.1.trans ht.1, ht.2.trans y.2.2⟩
    rw [Set.projIcc_of_mem _ ht01]
    refine ⟨hAJ (hA x hx y hy ⟨?_, ?_⟩), rfl⟩
    · exact Subtype.mk_le_mk.mpr ht.1
    · exact Subtype.mk_le_mk.mpr ht.2
  have hc1 : ContinuousOn (fun t : ℝ =>
      imageMultiplier D (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) (Icc (x : ℝ) y) :=
    hcont.comp continuous_projIcc.continuousOn
      (fun t ht => subset_closure (hJ _ (hmem t ht).1).1)
  have hc2 : ContinuousOn (imageMultiplier D) (Icc (x : ℝ) y) :=
    hc1.congr (fun t ht => by simp only [(hmem t ht).2])
  have hint : IntervalIntegrable (fun p => imageMultiplier D p - 1) volume (x : ℝ) y :=
    (hc2.sub continuousOn_const).intervalIntegrable_of_Icc hxy'
  calc D.ρ / 8 * ((y : ℝ) - x) = ∫ _ in (x : ℝ)..(y : ℝ), D.ρ / 8 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ p in (x : ℝ)..(y : ℝ), imageMultiplier D p - 1 := by
        apply intervalIntegral.integral_mono_on hxy' intervalIntegrable_const hint
        intro t ht
        have h := (hJ _ (hmem t ht).1).2
        rw [(hmem t ht).2] at h
        exact h.le

private theorem hull_length_sum_bounds {n : ℕ} (len variation : Fin n → ℝ)
    (ρ threshold totalVariation : ℝ) (hρ : 0 < ρ)
    (hLength : ∀ j, 0 ≤ len j ∧ len j ≤ 8 / ρ * (2 * threshold + variation j))
    (hVariation : ∑ j, variation j ≤ totalVariation) :
    0 ≤ ∑ j, len j ∧ ∑ j, len j ≤ 8 / ρ * (2 * threshold * n + totalVariation) := by
  refine ⟨Finset.sum_nonneg (fun j _ => (hLength j).1), ?_⟩
  calc
    ∑ j, len j ≤ ∑ j, 8 / ρ * (2 * threshold + variation j) :=
      Finset.sum_le_sum (fun j _ => (hLength j).2)
    _ = 8 / ρ * (2 * threshold * n + ∑ j, variation j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hVariation) (by positivity)

set_option maxHeartbeats 350000 in
public theorem heightCutsHeightBalanceV2 : HeightCutsHeightBalanceV2Statement := by
  intro C k B hC hk hB
  refine ⟨C * ((B + 1) + 4 * (16 * (2 * B * (B + 1)) + 1) ^ 2 + (B + 1) ^ 2 + 16),
    by positivity, k, hk, ?_⟩
  intro D K i base components overlay P v H I J μ χ M e hρ hv1 hρv hsH hmono hcont hgeo hov
    hband hχ hfi hPb hPv hS hprice

  have hv0 : 0 < v := pos_of_mul_pos_right (lt_of_lt_of_le hρ hρv) hB.le
  have hH0 : 0 < H := pos_of_mul_pos_right (lt_of_lt_of_le (Real.sqrt_pos.2 hρ) hsH) hB.le
  have hM0 : 0 < M := by
    show 0 < clockMass D.N D.β D.ρ
    unfold clockMass fieldSpeed
    have h1 : (0 : ℝ) < D.N := Nat.cast_pos.2 D.positiveSize
    have h2 := D.positiveBeta
    positivity
  have hLk : 0 ≤ logSize D.N ^ k := by
    apply Real.rpow_nonneg
    unfold logSize
    have : 0 ≤ Real.log (2 + (D.N : ℝ)) := Real.log_nonneg (by have := D.N.cast_nonneg (α := ℝ); linarith)
    linarith

  obtain ⟨-, hRef, hParts, hTested, hList, -, hLenParts, -⟩ := hov
  set L := overlay.testedParts with hL
  have hLsub : L.Sublist overlay.parts := by rw [hTested]; exact List.filter_sublist
  have hLmem : ∀ A ∈ L, A ∈ overlay.parts ∧ A ⊆ J := by
    intro A hA
    rw [hTested, List.mem_filter] at hA
    exact ⟨hA.1, of_decide_eq_true hA.2⟩
  have hLmeas : ∀ A ∈ L, MeasurableSet A := fun A hA => (hParts A (hLmem A hA).1).1
  have hLint : ∀ A ∈ L, IsIntervalPart A := fun A hA => (hRef.1.1 A (hLmem A hA).1).2
  have hPpw : overlay.parts.Pairwise
      (fun A B => Disjoint A B ∧ ∀ x ∈ A, ∀ y ∈ B, x ≤ y) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    exact ⟨hRef.1.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => by simp [Fin.ext_iff] at h; omega),
      hRef.1.2.2 ⟨a, ha⟩ ⟨b, hb⟩ hab⟩
  have hLpw := hPpw.sublist hLsub
  have hLord : L.Pairwise (fun A B => ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :=
    hLpw.imp (fun h => h.2)
  have hJL : J = ⋃ A ∈ L, A := hList.symm
  have hJI : ∀ p ∈ J, p ∈ I := fun p hp => hp.1.1
  have hJslope : ∀ p ∈ J, p ∈ I ∧ D.ρ / 8 < imageMultiplier D p - 1 := by
    intro p hp
    obtain ⟨G, ⟨p0, -, -, -, rfl⟩, hpG⟩ := hp.2
    have h := connectedComponentIn_subset _ _ hpG
    exact ⟨h.1, h.2⟩
  set n := L.length with hn

  have hφm : Measurable (varianceMap D) := hcont.measurable
  have hJmeas : MeasurableSet J := by
    rw [hJL]
    exact MeasurableSet.biUnion (s := {A | A ∈ L}) L.finite_toSet.countable
      (fun A hA => hLmeas A hA)
  set W := varianceMap D ⁻¹' J ∩ physicalInterior with hW
  have hWmeas : MeasurableSet W := by
    refine (hφm hJmeas).inter ?_
    show MeasurableSet ({q : Level | 0 < (q : ℝ)} ∩ {q : Level | (q : ℝ) < 1})
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hμW : μ = (freeMeasure D).restrict W := rfl
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure μ := by rw [hμW]; infer_instance
  have hWband : W ⊆ cdfBand D i := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := hJI _ hq.1
    rw [hmono.injective hqq] at hq'
    exact hq'.1
  have hμband : μ ≤ (freeMeasure D).restrict (cdfBand D i) := by
    rw [hμW]; exact Measure.restrict_mono hWband le_rfl
  have hμmass : μ.real univ ≤ 2 * v := by
    refine le_trans ?_ hband
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hμband univ)
  have hχμ : Integrable χ μ := hχ.mono_measure (by rw [hμW]; exact Measure.restrict_le_self)
  have hχ0 : ∀ q, 0 ≤ χ q := fun q => integral_nonneg (fun z => sq_nonneg _)

  have hfm := hfi.aestronglyMeasurable
  set g := hfm.mk _ with hgdef
  have hgm : Measurable g := hfm.stronglyMeasurable_mk.measurable
  have hfg := hfm.ae_eq_mk
  have he0 : 0 ≤ e := integral_nonneg (fun q => abs_nonneg _)
  have hge : ∫ q, g q ∂μ = e := (integral_congr_ae hfg).symm
  have hgi : Integrable g μ := hfi.congr hfg
  have hg0 : 0 ≤ᵐ[μ] g := by
    filter_upwards [hfg] with q hq
    exact (abs_nonneg _).trans_eq hq
  set thr := D.ρ * e ^ (1/3 : ℝ) with hthr
  have hthr0 : 0 ≤ thr := mul_nonneg hρ.le (Real.rpow_nonneg he0 _)
  set Sle := {q | g q ≤ thr} with hSle
  have hSlem : MeasurableSet Sle := measurableSet_le hgm measurable_const

  let E : Fin n → Set Level := fun j => varianceMap D ⁻¹' L[j.1] ∩ Sle
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    (hφm (hLmeas _ (List.getElem_mem _))).inter hSlem
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    have hd : Disjoint L[a.1] L[b.1] := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact (List.pairwise_iff_getElem.1 hLpw _ _ a.2 b.2 h).1
      · exact (List.pairwise_iff_getElem.1 hLpw _ _ b.2 a.2 h).1.symm
    exact Disjoint.mono inter_subset_left inter_subset_left (hd.preimage _)
  let Sset : Set Level → Set ℝ := fun A =>
    {r | ∃ p ∈ A, |scalarDisplacement D p - P p| ≤ thr ∧ (p : ℝ) = r}
  have hSbdd : ∀ A, BddAbove (Sset A) ∧ BddBelow (Sset A) := by
    intro A
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rintro r ⟨p, -, -, rfl⟩; exact p.2.2
    · rintro r ⟨p, -, -, rfl⟩; exact p.2.1
  have hVfin : ∀ A, eVariationOn P A ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top hPv.ne (eVariationOn.mono P (subset_univ A))
  have hPdiff : ∀ A, ∀ x ∈ A, ∀ y ∈ A, |P y - P x| ≤ (eVariationOn P A).toReal := by
    intro A x hx y hy
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono (hVfin A) (eVariationOn.edist_le P hy hx)
  have hlen : ∀ A ∈ L, sInf (Sset A) ≤ sSup (Sset A) ∧
      sSup (Sset A) - sInf (Sset A) ≤ 8 / D.ρ * (2 * thr + (eVariationOn P A).toReal) := by
    intro A hA
    have hR0 : 0 ≤ 8 / D.ρ * (2 * thr + (eVariationOn P A).toReal) := by positivity
    rcases (Sset A).eq_empty_or_nonempty with h0 | hne
    · rw [h0, Real.sSup_empty, Real.sInf_empty]; exact ⟨le_rfl, by simpa using hR0⟩
    refine ⟨csInf_le_csSup hne (hSbdd A).2 (hSbdd A).1, ?_⟩
    rw [sub_le_iff_le_add]
    refine csSup_le hne ?_
    rintro _ ⟨y, hy, hyP, rfl⟩
    rw [← sub_le_iff_le_add, sub_le_comm]
    refine le_csInf hne ?_
    rintro _ ⟨x, hx, hxP, rfl⟩
    rcases le_total x y with hxy | hxy
    · have h1 := slope_bound D I J A hJslope hgeo.2.1 hS (hLmem A hA).2 (hLint A hA) x y hx hy hxy
      have h2 := hPdiff A x hx y hy
      have h3 : scalarDisplacement D y - scalarDisplacement D x ≤
          2 * thr + (eVariationOn P A).toReal := by
        have := abs_sub_comm (scalarDisplacement D x) (P x)
        linarith [le_abs_self (scalarDisplacement D y - P y), le_abs_self (P y - P x),
          le_abs_self (P x - scalarDisplacement D x)]
      have h4 : (y : ℝ) - x ≤ 8 / D.ρ * (2 * thr + (eVariationOn P A).toReal) := by
        calc (y : ℝ) - x = 8 / D.ρ * (D.ρ / 8 * ((y : ℝ) - x)) := by field_simp
          _ ≤ 8 / D.ρ * (2 * thr + (eVariationOn P A).toReal) := by gcongr; linarith
      linarith
    · have : (y : ℝ) ≤ x := hxy
      linarith

  have hdec : integratedVariance D μ =
      ∑ j, integratedVariance D (μ.restrict (E j)) + integratedVariance D (μ.restrict Sleᶜ) := by
    have h1 : integratedVariance D μ = ∫ q in Sle, χ q ∂μ + ∫ q in Sleᶜ, χ q ∂μ :=
      (integral_add_compl hSlem hχμ).symm
    have h2 : μ.restrict Sle = μ.restrict (⋃ j, E j) := by
      rw [hμW, Measure.restrict_restrict hSlem,
        Measure.restrict_restrict (MeasurableSet.iUnion hEm)]
      congr 1
      ext q
      constructor
      · rintro ⟨hq1, hq2⟩
        refine ⟨?_, hq2⟩
        have hqJ : varianceMap D q ∈ ⋃ A ∈ L, A := hJL ▸ hq2.1
        simp only [mem_iUnion] at hqJ
        obtain ⟨A, hA, hqA⟩ := hqJ
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hA
        exact mem_iUnion.2 ⟨⟨j, hj⟩, hqA, hq1⟩
      · rintro ⟨hU, hq2⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hU
        exact ⟨hj.2, hq2⟩
    have h3 : ∫ q in Sle, χ q ∂μ = ∑ j, ∫ q in E j, χ q ∂μ := by
      rw [h2]
      exact integral_iUnion_fintype hEm hEdisj (fun j => hχμ.integrableOn)
    rw [h1, h3]; rfl

  have hcond1 : ∀ j : Fin n, sInf (Sset L[j.1]) ≤ sSup (Sset L[j.1]) ∧
      μ.restrict (E j) ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (μ.restrict (E j)).restrict (BandIntervalAxis.coordinate D BandIntervalAxis.scalar ⁻¹'
        Icc (sInf (Sset L[j.1])) (sSup (Sset L[j.1]))) = μ.restrict (E j) := by
    intro j
    refine ⟨(hlen _ (List.getElem_mem _)).1, Measure.restrict_le_self.trans hμband, ?_⟩
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_restrict_iff' (hEm j)]
    filter_upwards [hfg] with q hq hqE
    have hmem : (varianceMap D q : ℝ) ∈ Sset L[j.1] :=
      ⟨varianceMap D q, hqE.1, hq.trans_le hqE.2, rfl⟩
    show (varianceMap D q : ℝ) ∈ Icc _ _
    exact ⟨csInf_le (hSbdd _).2 hmem, le_csSup (hSbdd _).1 hmem⟩
  have hP1 := (hprice BandIntervalAxis.scalar n (fun j => μ.restrict (E j))
    (fun j => sInf (Sset L[j.1])) (fun j => sSup (Sset L[j.1])) hcond1).2
  dsimp only at hP1

  set I' := (fun p : Level => (p : ℝ)) '' I with hI'
  have hI'bdd : BddAbove I' ∧ BddBelow I' := by
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
    · rintro r ⟨p, -, rfl⟩; exact p.2.2
    · rintro r ⟨p, -, rfl⟩; exact p.2.1
  have hlohi : sInf I' ≤ sSup I' ∧ sSup I' - sInf I' ≤ B * v := by
    rcases I'.eq_empty_or_nonempty with h0 | hne
    · rw [h0, Real.sSup_empty, Real.sInf_empty]
      exact ⟨le_rfl, by rw [sub_zero]; positivity⟩
    · refine ⟨csInf_le_csSup hne hI'bdd.2 hI'bdd.1, ?_⟩
      have := hgeo.2.2.1
      unfold cutHullWidth at this
      split_ifs at this with h
      · exact absurd h hne.ne_empty
      · exact this
  have hcond2 : ∀ _j : Fin 1, sInf I' ≤ sSup I' ∧
      μ.restrict Sleᶜ ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (μ.restrict Sleᶜ).restrict (BandIntervalAxis.coordinate D BandIntervalAxis.scalar ⁻¹'
        Icc (sInf I') (sSup I')) = μ.restrict Sleᶜ := by
    intro _
    refine ⟨hlohi.1, Measure.restrict_le_self.trans hμband, ?_⟩
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_restrict_of_ae
    have hae : ∀ᵐ q ∂μ, q ∈ W := ae_restrict_mem hWmeas
    filter_upwards [hae] with q hq
    have hmem : (varianceMap D q : ℝ) ∈ I' := ⟨varianceMap D q, hJI _ hq.1, rfl⟩
    show (varianceMap D q : ℝ) ∈ Icc _ _
    exact ⟨csInf_le hI'bdd.2 hmem, le_csSup hI'bdd.1 hmem⟩
  have hP2 := (hprice BandIntervalAxis.scalar 1 (fun _ => μ.restrict Sleᶜ)
    (fun _ => sInf I') (fun _ => sSup I') hcond2).2
  dsimp only at hP2

  have hac : (μ.restrict Sleᶜ).real univ ≤ e ^ (2/3 : ℝ) / D.ρ := by
    rw [measureReal_restrict_apply_univ]
    rcases he0.eq_or_lt with he | hepos
    · have hg0' : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).1 (hge.trans he.symm)
      have hnull : μ {q | ¬ g q = 0} = 0 := ae_iff.1 hg0'
      have hz : μ Sleᶜ = 0 := by
        refine measure_mono_null (fun q hq => ?_) hnull
        have : thr < g q := not_le.1 (show ¬ g q ≤ thr from hq)
        show ¬ g q = 0
        intro h0
        rw [h0] at this
        exact absurd this (not_lt.2 hthr0)
      rw [Measure.real, hz, ENNReal.toReal_zero]
      positivity
    · have hthrpos : 0 < thr := mul_pos hρ (Real.rpow_pos_of_pos hepos _)
      have hmk := mul_meas_ge_le_integral_of_nonneg hg0 hgi thr
      have hsub : μ.real Sleᶜ ≤ μ.real {x | thr ≤ g x} :=
        measureReal_mono (fun q hq => le_of_lt (not_le.1 (show ¬ g q ≤ thr from hq)))
      have heq : thr * (e ^ (2/3 : ℝ) / D.ρ) = e := by
        calc thr * (e ^ (2/3 : ℝ) / D.ρ) = e ^ (1/3 : ℝ) * e ^ (2/3 : ℝ) := by
              rw [hthr]; field_simp
          _ = e := by rw [← Real.rpow_add hepos]; norm_num
      refine le_of_mul_le_mul_left ?_ hthrpos
      rw [heq]
      exact (mul_le_mul_of_nonneg_left hsub hthr0).trans (hmk.trans hge.le)
  have hah : ∑ j : Fin n, (μ.restrict (E j)).real univ ≤ 2 * v := by
    simp_rw [measureReal_restrict_apply_univ]
    rw [← measureReal_iUnion_fintype hEdisj hEm]
    exact (measureReal_mono (subset_univ _)).trans hμmass
  have hVsum : ∑ j : Fin n, (eVariationOn P L[j.1]).toReal ≤ (eVariationOn P univ).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hVfin _)]
    apply ENNReal.toReal_mono hPv.ne
    rw [Fin.sum_univ_fun_getElem L (fun A => eVariationOn P A)]
    exact (var_list_le P L hLord).trans (eVariationOn.mono P (subset_univ _))
  let hullLength : Fin n → ℝ := fun j => sSup (Sset L[j.1]) - sInf (Sset L[j.1])
  let hullVariation : Fin n → ℝ := fun j => (eVariationOn P L[j.1]).toReal
  have hullLengthBound (j : Fin n) :
      0 ≤ hullLength j ∧ hullLength j ≤ 8 / D.ρ * (2 * thr + hullVariation j) := by
    obtain ⟨hlo, hhi⟩ := hlen L[j.1] (List.getElem_mem _)
    exact ⟨sub_nonneg.2 hlo, hhi⟩
  obtain ⟨hlh0, hlh⟩ := hull_length_sum_bounds hullLength hullVariation D.ρ thr
    (eVariationOn P univ).toReal hρ hullLengthBound hVsum
  have hah0 : 0 ≤ ∑ j : Fin n, (μ.restrict (E j)).real univ :=
    Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  have hnI1 : (((Finset.univ : Finset (Fin n)).filter
      (fun j => μ.restrict (E j) ≠ 0)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hnI2 : (((Finset.univ : Finset (Fin 1)).filter
      (fun _ => μ.restrict Sleᶜ ≠ 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hnB : (n : ℝ) ≤ B * (1 + v / H + v / Real.sqrt D.ρ) :=
    le_trans (by exact_mod_cast hLsub.length_le) hLenParts
  have hV0 : 0 ≤ (eVariationOn P univ).toReal := ENNReal.toReal_nonneg
  have hVBV : (eVariationOn P univ).toReal ≤ scalarPrimitiveBV P := by
    unfold scalarPrimitiveBV
    have : 0 ≤ sSup (range fun p => |P p|) :=
      Real.sSup_nonneg (by rintro _ ⟨p, rfl⟩; exact abs_nonneg _)
    exact le_add_of_nonneg_left this
  have hlc : ∑ _j : Fin 1, (sSup I' - sInf I') ≤ B * v := by
    rw [Fin.sum_univ_one]; exact hlohi.2
  have hlc0 : 0 ≤ ∑ _j : Fin 1, (sSup I' - sInf I') := by
    rw [Fin.sum_univ_one]; exact sub_nonneg.2 hlohi.1
  have hac' : ∑ _j : Fin 1, (μ.restrict Sleᶜ).real univ ≤ e ^ (2/3 : ℝ) / D.ρ := by
    rw [Fin.sum_univ_one]; exact hac
  have hac0 : 0 ≤ ∑ _j : Fin 1, (μ.restrict Sleᶜ).real univ :=
    Finset.sum_nonneg (fun j _ => measureReal_nonneg)
  have hIV : integratedVariance D μ ≤ ∑ j, integratedVariance D (μ.restrict (E j)) +
      ∑ _j : Fin 1, integratedVariance D (μ.restrict Sleᶜ) := by
    rw [hdec, Fin.sum_univ_one]
  exact final_arith C B (logSize D.N ^ k) M v D.ρ e (scalarPrimitiveBV P) H _ _ (n : ℝ)
    (eVariationOn P univ).toReal _ _ _ _ _ _ _ hC hB hLk hM0 hv0 hv1 hρ hρv hH0 hsH he0
    hV0 hVBV hnB hnI1 hnI2 hlh0 hlh hah0 hah hlc0 hlc hac0 hac' hP1 hP2 hIV

end SKUpper
