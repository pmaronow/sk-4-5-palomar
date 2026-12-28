module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

private theorem fifth_power_scale (N : ℕ) (hN : 2 ≤ N) :
    ((N:ℝ)^(-(1/5:ℝ)))^5 * (N:ℝ) = 1 := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h : ((N:ℝ)^(-(1/5:ℝ)))^5 = (N:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      show -(1/5:ℝ) * ((5:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [h, inv_mul_cancel₀ hN0.ne']

private theorem key_bounds (β C : ℝ) (hβ : 1 < β) (hC : 0 < C) (N : ℕ) (hN : 2 ≤ N)
    (r ρ a Dv : ℝ) (hr : r = (N:ℝ)^(-(1/5:ℝ))) (ha : 1 ≤ a) (hρ : ρ = r^2 * a)
    (hspan : a ≤ r^(-(7/20:ℝ))) (hD0 : 0 ≤ Dv) (hdef : ρ * Dv ≤ C * (r^4 * a^(1/3:ℝ))) :
    Dv + ((N:ℝ)⁻¹)^2 ≤ ((C+1)*β^(4/3:ℝ)) * ((N:ℝ)*(β^2*ρ))^(-(2/3:ℝ)) ∧
    (r^4/ρ + Dv)^(1/5:ℝ) ≤ ((C+1)*β^(4/3:ℝ))^(1/5:ℝ) * ((N:ℝ)*(β^2*ρ))^(-(2/15:ℝ)) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hN0 _
  have hr1 : r ≤ 1 := by rw [hr]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hr5 : r^5 * (N:ℝ) = 1 := by rw [hr]; exact fifth_power_scale N hN
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < a := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact mul_pos (pow_pos hr0 2) ha0
  have hMeq : (N:ℝ)*(β^2*ρ) = β^2 * a * r^(-(3:ℝ)) := by
    rw [hρ, Real.rpow_neg hr0.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have hinv : (r^3)⁻¹ = r^2 * (N:ℝ) := inv_eq_of_mul_eq_one_right (by linear_combination hr5)
    rw [hinv]
    ring
  have hPM : β^(4/3:ℝ) * ((N:ℝ)*(β^2*ρ))^(-(2/3:ℝ)) = r^2 * a^(-(2/3:ℝ)) := by
    rw [hMeq, Real.mul_rpow (mul_nonneg (sq_nonneg β) ha0.le) (Real.rpow_nonneg hr0.le _),
      Real.mul_rpow (sq_nonneg β) ha0.le, ← Real.rpow_natCast β 2, ← Real.rpow_mul hβ0.le,
      ← Real.rpow_mul hr0.le, show ((2:ℕ):ℝ) * (-(2/3:ℝ)) = -(4/3:ℝ) by norm_num,
      show (-(3:ℝ)) * (-(2/3:ℝ)) = 2 by norm_num, Real.rpow_two]
    have hb : β^(4/3:ℝ) * β^(-(4/3:ℝ)) = 1 := by
      rw [← Real.rpow_add hβ0]; norm_num
    linear_combination (a^(-(2/3:ℝ)) * r^2) * hb
  have hA13 : a^(1/3:ℝ) = a^(-(2/3:ℝ)) * a := by
    rw [show (1/3:ℝ) = -(2/3:ℝ) + 1 by norm_num, Real.rpow_add ha0, Real.rpow_one]
  have hdefP : Dv ≤ C * (r^2 * a^(-(2/3:ℝ))) := by
    have h : ρ * Dv ≤ ρ * (C * (r^2 * a^(-(2/3:ℝ)))) := by
      calc ρ * Dv ≤ C * (r^4 * a^(1/3:ℝ)) := hdef
        _ = ρ * (C * (r^2 * a^(-(2/3:ℝ)))) := by rw [hA13, hρ]; ring
    exact le_of_mul_le_mul_left h hρ0
  have hNinv : (N:ℝ)⁻¹ = r^5 := (eq_inv_of_mul_eq_one_left hr5).symm
  have hspan2 : r^8 ≤ a^(-(2/3:ℝ)) := by
    have hs : 0 < a^(2/3:ℝ) := Real.rpow_pos_of_pos ha0 _
    have ht : 0 < r^(7/30:ℝ) := Real.rpow_pos_of_pos hr0 _
    have h1 : a^(2/3:ℝ) ≤ (r^(7/30:ℝ))⁻¹ := by
      calc a^(2/3:ℝ) ≤ (r^(-(7/20:ℝ)))^(2/3:ℝ) := Real.rpow_le_rpow ha0.le hspan (by norm_num)
        _ = (r^(7/30:ℝ))⁻¹ := by
          rw [← Real.rpow_mul hr0.le, show -(7/20:ℝ) * (2/3:ℝ) = -(7/30:ℝ) by norm_num,
            Real.rpow_neg hr0.le]
    have h3 : a^(2/3:ℝ) * r^(7/30:ℝ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right h1 ht.le
      rwa [inv_mul_cancel₀ ht.ne'] at h
    have h2 : r^8 ≤ r^(7/30:ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (show (7/30:ℝ) ≤ 8 by norm_num)
      rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
      exact h
    have h5 : r^(7/30:ℝ) ≤ (a^(2/3:ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hs, mul_comm]
      exact h3
    rw [Real.rpow_neg ha0.le]
    exact h2.trans h5
  have hN2 : ((N:ℝ)⁻¹)^2 ≤ r^2 * a^(-(2/3:ℝ)) := by
    rw [hNinv]
    have h8 : r^2 * r^8 = (r^5)^2 := by ring
    calc (r^5)^2 = r^2 * r^8 := h8.symm
      _ ≤ r^2 * a^(-(2/3:ℝ)) := mul_le_mul_of_nonneg_left hspan2 (sq_nonneg r)
  have part1 : Dv + ((N:ℝ)⁻¹)^2 ≤ ((C+1)*β^(4/3:ℝ)) * ((N:ℝ)*(β^2*ρ))^(-(2/3:ℝ)) := by
    have e : ((C+1)*β^(4/3:ℝ)) * ((N:ℝ)*(β^2*ρ))^(-(2/3:ℝ))
        = (C+1) * (r^2 * a^(-(2/3:ℝ))) := by
      rw [← hPM]; ring
    rw [e]
    have e2 : (C+1) * (r^2 * a^(-(2/3:ℝ))) = C * (r^2 * a^(-(2/3:ℝ))) + r^2 * a^(-(2/3:ℝ)) := by
      ring
    rw [e2]
    linarith [hdefP, hN2]
  have ha' : a ≠ 0 := ha0.ne'
  have hr' : r ≠ 0 := hr0.ne'
  have hr4 : r^4/ρ ≤ r^2 * a^(-(2/3:ℝ)) := by
    have e1 : r^4/ρ = r^2 * a⁻¹ := by
      rw [hρ]; field_simp
    have e2 : a⁻¹ ≤ a^(-(2/3:ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
    rw [e1]
    exact mul_le_mul_of_nonneg_left e2 (sq_nonneg r)
  have part2 : (r^4/ρ + Dv)^(1/5:ℝ) ≤
      ((C+1)*β^(4/3:ℝ))^(1/5:ℝ) * ((N:ℝ)*(β^2*ρ))^(-(2/15:ℝ)) := by
    have hMq : 0 ≤ (N:ℝ)*(β^2*ρ) := mul_nonneg hN0.le (mul_nonneg (sq_nonneg β) hρ0.le)
    have hK : 0 ≤ (C+1)*β^(4/3:ℝ) := mul_nonneg (by linarith) (Real.rpow_nonneg hβ0.le _)
    have hbase0 : 0 ≤ r^4/ρ + Dv := add_nonneg (div_nonneg (pow_nonneg hr0.le 4) hρ0.le) hD0
    have hbase : r^4/ρ + Dv ≤ (C+1) * (r^2 * a^(-(2/3:ℝ))) := by
      have e2 : (C+1) * (r^2 * a^(-(2/3:ℝ)))
          = C * (r^2 * a^(-(2/3:ℝ))) + r^2 * a^(-(2/3:ℝ)) := by ring
      rw [e2]
      linarith [hdefP, hr4]
    have eP : (C+1) * (r^2 * a^(-(2/3:ℝ)))
        = ((C+1)*β^(4/3:ℝ)) * ((N:ℝ)*(β^2*ρ))^(-(2/3:ℝ)) := by
      rw [← hPM]; ring
    calc (r^4/ρ + Dv)^(1/5:ℝ) ≤ ((C+1) * (r^2 * a^(-(2/3:ℝ))))^(1/5:ℝ) :=
          Real.rpow_le_rpow hbase0 hbase (by norm_num)
      _ = ((C+1)*β^(4/3:ℝ))^(1/5:ℝ) * ((N:ℝ)*(β^2*ρ))^(-(2/15:ℝ)) := by
          rw [eP, Real.mul_rpow hK (Real.rpow_nonneg hMq _), ← Real.rpow_mul hMq,
            show -(2/3:ℝ) * (1/5:ℝ) = -(2/15:ℝ) by norm_num]
  exact ⟨part1, part2⟩

public theorem DefectScale : SKSharp.EL.DefectScaleStatement := by
  intro β hβ C W K₀ B hC hW hK₀ hB
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max (max (1 + Real.sqrt 2) K₀)
      (max B (max ((C+1)*β^(4/3:ℝ)) (W*((C+1)*β^(4/3:ℝ))^(1/5:ℝ)))) := ⟨_, rfl⟩
  have hR1 : 1 + Real.sqrt 2 ≤ R := by
    rw [hRdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hK₀R : K₀ ≤ R := by
    rw [hRdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hBR : B ≤ R := by
    rw [hRdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hK1R : (C+1)*β^(4/3:ℝ) ≤ R := by
    rw [hRdef]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hWR : W*((C+1)*β^(4/3:ℝ))^(1/5:ℝ) ≤ R := by
    rw [hRdef]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hR0 : 0 ≤ R := by linarith [Real.sqrt_nonneg 2]
  have hW0 : 0 ≤ W := by linarith
  refine ⟨R, by linarith [Real.sqrt_nonneg 2], ?_⟩
  intro K x hdef δ hMC hBd
  have hN : 2 ≤ x.D.N := x.hn
  have hβD : x.D.β = β := x.node.2.1
  have hstart : SKUpper.hardStart x.D.N ≤ x.D.ρ := x.start
  have hNpos : (0:ℝ) < (x.D.N:ℝ) := by exact_mod_cast (show 0 < x.D.N by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (x.D.N:ℝ)^(-(1/5:ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos hNpos _
  have hH : SKUpper.hardStart x.D.N = r^2 := by rw [hr]; rfl
  have hPB : SKUpper.pressureBudget x.D.N = r^4 := by rw [hr]; rfl
  have hHpos : 0 < SKUpper.hardStart x.D.N := by rw [hH]; exact pow_pos hr0 2
  have ha : 1 ≤ x.A := (one_le_div hHpos).2 hstart
  have hρ : x.D.ρ = r^2 * x.A := by
    show x.D.ρ = r^2 * (x.D.ρ / SKUpper.hardStart x.D.N)
    have hr' : r^2 ≠ 0 := pow_ne_zero 2 hr0.ne'
    rw [hH]
    field_simp
  have hρpos : 0 < x.D.ρ := by
    rw [hρ]; exact mul_pos (pow_pos hr0 2) (by linarith)
  have hspan : x.A ≤ r^(-(7/20:ℝ)) := by rw [hr]; exact x.span
  have hdef' : x.D.ρ * SKUpper.defect x.D ≤ C * (r^4 * x.A^(1/3:ℝ)) := by
    rw [← hPB]; exact hdef
  have hD0 : 0 ≤ SKUpper.defect x.D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg x.D.positiveSize _ _ _ _ _
  obtain ⟨k1, k2⟩ := key_bounds β C hβ hC x.D.N hN r x.D.ρ x.A (SKUpper.defect x.D)
    hr ha hρ hspan hD0 hdef'
  have hMeq : x.site.M = (x.D.N:ℝ)*(β^2*x.D.ρ) := by
    rw [show x.site.M = (x.D.N:ℝ)*(x.D.β^2*x.D.ρ) from rfl, hβD]
  have hMp : 0 ≤ (x.D.N:ℝ)*(β^2*x.D.ρ) :=
    mul_nonneg hNpos.le (mul_nonneg (sq_nonneg β) hρpos.le)
  have hδ : δ = W * (r^4 / x.D.ρ + SKUpper.defect x.D)^(1/5:ℝ) := by
    have h : δ = W * (SKUpper.pressureBudget x.D.N / x.D.ρ + SKUpper.defect x.D)^(1/5:ℝ) := rfl
    rw [h, hPB]
  unfold SKUpper.MomentComparison at hMC
  obtain ⟨hMT, hNδ, hcdf⟩ := hMC
  have hMCR : SKUpper.MomentComparison x.D R δ := by
    unfold SKUpper.MomentComparison
    refine ⟨hMT, hNδ, fun q => ?_⟩
    obtain ⟨h1, h2⟩ := hcdf q
    have hq : (0:ℝ) ≤ (q:ℝ) := q.2.1
    have hc : 0 ≤ SKUpper.cdf x.D q := Paper.parisiCDF_nonneg _ _
    have hδ0 : 0 ≤ δ := le_trans (inv_nonneg.2 hNpos.le) hNδ
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK₀R (by linarith)),
      h2.trans (mul_le_mul_of_nonneg_right hK₀R (by linarith))⟩
  have hL : 1 ≤ SKUpper.logSize x.D.N := by
    unfold SKUpper.logSize
    have h0 : (0:ℝ) ≤ (x.D.N:ℝ) := Nat.cast_nonneg _
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hfac : R ≤ SKSharp.EL.Row.factor x R := by
    unfold SKSharp.EL.Row.factor
    exact le_mul_of_one_le_right hR0 (Real.one_le_rpow hL hR0)
  have hMp0 : 0 ≤ ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/3:ℝ)) := Real.rpow_nonneg hMp _
  have hMp1 : 0 ≤ ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/15:ℝ)) := Real.rpow_nonneg hMp _
  have hpad : SKUpper.defect x.D + ((x.D.N:ℝ)⁻¹)^2 ≤
      R * ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/3:ℝ)) :=
    k1.trans (mul_le_mul_of_nonneg_right hK1R hMp0)
  have hsm : δ ≤ R * ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/15:ℝ)) := by
    rw [hδ]
    calc W * (r^4 / x.D.ρ + SKUpper.defect x.D)^(1/5:ℝ)
        ≤ W * (((C+1)*β^(4/3:ℝ))^(1/5:ℝ) * ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/15:ℝ))) :=
          mul_le_mul_of_nonneg_left k2 hW0
      _ = (W * ((C+1)*β^(4/3:ℝ))^(1/5:ℝ)) * ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/15:ℝ)) := by ring
      _ ≤ R * ((x.D.N:ℝ)*(β^2*x.D.ρ))^(-(2/15:ℝ)) := mul_le_mul_of_nonneg_right hWR hMp1
  refine ⟨hMCR, ?_, ?_, ?_, ?_, ?_⟩
  · exact hBd.trans hBR
  · rw [hMeq]; exact hsm
  · rw [hMeq]; exact hpad
  · exact hR1.trans hfac
  · unfold SKSharp.EL.Row.Comparison
    rw [hMeq]
    exact ⟨hpad.trans (mul_le_mul_of_nonneg_right hfac hMp0),
      δ, hMCR, hBd.trans (hBR.trans hfac), hsm.trans (mul_le_mul_of_nonneg_right hfac hMp1)⟩

end SKSharp.EarlyLong.Proofs
