module
public import SX.Short.Statements.Strip

namespace SKSharp.Short.Proofs

private theorem rpow_nat_pow_aux (E : ℝ) (hE : 0 < E) (n : ℕ) (x : ℝ) (k : ℕ)
    (hk : (n:ℝ) * x = k) : (E ^ n) ^ x = E ^ k := by
  rw [← Real.rpow_natCast E n, ← Real.rpow_mul hE.le, hk, Real.rpow_natCast]

public theorem ShortStripScale : SKSharp.ShortStripScaleStatement := by
  unfold SKSharp.ShortStripScaleStatement SKSharp.ShortDirectionProbeStatement
  intro r A v j m hr hA hvlo hvhi
  dsimp only
  intro a ha
  simp only [SKSharp.UpperFlank.upperTotalSpan, SKSharp.UpperFlank.upperRankShift,
    SKSharp.UpperFlank.upperGrowth, SKSharp.UpperFlank.upperShift,
    SKSharp.UpperFlank.width, SKSharp.UpperFlank.fineDensity] at ha ⊢
  have hA0 : (0:ℝ) < A := by linarith
  have hA1 : (1:ℝ) ≤ A := by linarith
  have hsne : SKSharp.UpperFlank.upperShiftExponent ≠ 0 := by
    unfold SKSharp.UpperFlank.upperShiftExponent; norm_num
  have hP : A ≤ A ^ SKSharp.UpperFlank.upperShiftExponent := le_self_pow₀ hA1 hsne
  have hT : (1:ℝ) ≤ (2:ℝ) ^ (32*(m+1)^2) := one_le_pow₀ (by norm_num)
  have hN2 : (1:ℝ) ≤ (2:ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hG : (1:ℝ) ≤ ((j:ℝ)+1)^6 := one_le_pow₀ (by
    have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith)
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvlo

  obtain ⟨E, hE0, hEA⟩ : ∃ E : ℝ, 0 < E ∧ E ^ 1000 = A :=
    ⟨A ^ (1/1000:ℝ), Real.rpow_pos_of_pos hA0 _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num⟩
  have hE1 : (1:ℝ) ≤ E := by
    by_contra hcon
    have hlt : E < 1 := not_le.mp hcon
    have h1 : E ^ 1000 < 1 := pow_lt_one₀ hE0.le hlt (by norm_num)
    linarith
  have hq : A ^ (51/50:ℝ) = E ^ 1020 := by
    rw [← hEA]; exact rpow_nat_pow_aux E hE0 1000 _ 1020 (by norm_num)
  have hw : A ^ (89/100:ℝ) = E ^ 890 := by
    rw [← hEA]; exact rpow_nat_pow_aux E hE0 1000 _ 890 (by norm_num)
  have hvE : 1 ≤ v * E ^ 1002 := by
    have h1 : A ^ (-(501/500:ℝ)) = (E ^ 1002)⁻¹ := by
      rw [Real.rpow_neg hA0.le, ← hEA, rpow_nat_pow_aux E hE0 1000 _ 1002 (by norm_num)]
    rw [h1] at hvlo
    have hE2 : 0 < E ^ 1002 := pow_pos hE0 _
    have h2 := mul_le_mul_of_nonneg_right hvlo hE2.le
    rw [inv_mul_cancel₀ hE2.ne'] at h2
    exact h2
  subst hEA
  rw [hq] at ha
  rw [hq, hw]
  have hsq : (√v) ^ 2 = v := Real.sq_sqrt hv0.le
  have hu0 : 0 < √v := Real.sqrt_pos.mpr hv0
  generalize hu : √v = u at ha hsq hu0 ⊢
  generalize hPd : (E ^ 1000) ^ SKSharp.UpperFlank.upperShiftExponent = P at ha hP ⊢
  generalize hTd : (2:ℝ) ^ (32*(m+1)^2) = T at ha hT ⊢
  generalize hN2d : (2:ℝ) ^ m = N2 at hN2 ⊢
  generalize hGd : ((j:ℝ)+1)^6 = G at hG ⊢

  have hPpos : 1 ≤ P := le_trans (one_le_pow₀ hE1) hP
  have hh : 0 < r * P * T := mul_pos (mul_pos hr (by linarith)) (by linarith)
  have hF : 0 < 4 * E ^ 1020 * u :=
    mul_pos (mul_pos (by norm_num) (pow_pos hE0 _)) hu0

  have ha0 : 0 < a := by nlinarith

  have hk1 : 1 ≤ u * E ^ 501 := by
    have hy2 : (u * E ^ 501) ^ 2 = v * E ^ 1002 := by rw [← hsq]; ring
    have hy0 : 0 ≤ u * E ^ 501 := mul_nonneg hu0.le (pow_nonneg hE0.le _)
    nlinarith
  have hX : 1 ≤ (u * E ^ 501) * (v * E ^ 1002) * E ^ 1477 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hvE)
      (one_le_pow₀ hE1)
  have hId : (E ^ 1000) ^ 4 * u ^ 3 = E ^ 1020 * ((u * E ^ 501) * (v * E ^ 1002) * E ^ 1477) := by
    rw [← hsq]; ring
  have hc : E ^ 1020 ≤ (E ^ 1000) ^ 4 * u ^ 3 := by
    rw [hId]; exact le_mul_of_one_le_right (pow_nonneg hE0.le _) hX
  have hcu : E ^ 1020 * u ≤ (E ^ 1000) ^ 4 * v ^ 2 := by
    calc E ^ 1020 * u ≤ (E ^ 1000) ^ 4 * u ^ 3 * u := mul_le_mul_of_nonneg_right hc hu0.le
      _ = (E ^ 1000) ^ 4 * (u ^ 2) ^ 2 := by ring
      _ = (E ^ 1000) ^ 4 * v ^ 2 := by rw [hsq]

  have hA2v : 1 ≤ (E ^ 1000) ^ 2 * v := by
    have h1 : E ^ 1002 ≤ (E ^ 1000) ^ 2 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hE1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hv0.le
    linarith

  have hK : 1 ≤ 16 * (E ^ 1000) ^ 52 * G * N2 := by
    have h1 : (1:ℝ) ≤ (E ^ 1000) ^ 52 := one_le_pow₀ hA1
    have hX2 : 1 ≤ (E ^ 1000) ^ 52 * G * N2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hG) hN2
    linarith
  have hWle : r * E ^ 890 ≤ r * P * T := by
    have e1 : E ^ 890 ≤ E ^ 1000 := pow_le_pow_right₀ hE1 (by norm_num)
    calc r * E ^ 890 ≤ r * P := mul_le_mul_of_nonneg_left (le_trans e1 hP) hr.le
      _ ≤ r * P * T := le_mul_of_one_le_right (mul_nonneg hr.le (by linarith)) hT
  have hKH : r * P * T ≤ 16 * (E ^ 1000) ^ 52 * G * N2 * (r * P * T) :=
    le_mul_of_one_le_left hh.le hK
  have hWR : r * E ^ 890 + 16 * E ^ 1000 * ((E ^ 1000) ^ 50 * G) * N2 * (E ^ 1000 * (r * P * T))
      ≤ 2 * (16 * (E ^ 1000) ^ 52 * G * N2) * (r * P * T) := by
    linarith [hWle, hKH]
  have hC0 : 0 ≤ 128 * (E ^ 1000) ^ 56 * G * N2 * v ^ 2 := by
    have : 0 ≤ G := by linarith
    have : 0 ≤ N2 := by linarith
    positivity
  have hmain1 : (r * E ^ 890 + 16 * E ^ 1000 * ((E ^ 1000) ^ 50 * G) * N2 * (E ^ 1000 * (r * P * T)))
      * (4 * E ^ 1020 * u) ≤ 128 * (E ^ 1000) ^ 56 * G * N2 * v ^ 2 * (r * P * T) := by
    have hpos1 : 0 ≤ 128 * (E ^ 1000) ^ 52 * G * N2 * (r * P * T) := by
      have : 0 ≤ G := by linarith
      have : 0 ≤ N2 := by linarith
      positivity
    calc _ ≤ 2 * (16 * (E ^ 1000) ^ 52 * G * N2) * (r * P * T) * (4 * E ^ 1020 * u) :=
          mul_le_mul_of_nonneg_right hWR hF.le
      _ = 128 * (E ^ 1000) ^ 52 * G * N2 * (r * P * T) * (E ^ 1020 * u) := by ring
      _ ≤ 128 * (E ^ 1000) ^ 52 * G * N2 * (r * P * T) * ((E ^ 1000) ^ 4 * v ^ 2) :=
          mul_le_mul_of_nonneg_left hcu hpos1
      _ = 128 * (E ^ 1000) ^ 56 * G * N2 * v ^ 2 * (r * P * T) := by ring
  refine ⟨ha0, ?_, ?_⟩
  ·
    rw [div_le_iff₀ (mul_pos (pow_pos hv0 2) ha0)]
    have h3 := mul_le_mul_of_nonneg_left ha hC0
    have hmain2 : (4 * E ^ 1020 * u) * (r * E ^ 890 + 16 * E ^ 1000 * ((E ^ 1000) ^ 50 * G) * N2 * (E ^ 1000 * (r * P * T)))
        ≤ (4 * E ^ 1020 * u) * (128 * (E ^ 1000) ^ 56 * G * N2 * v ^ 2 * a) := by
      linarith [hmain1, h3]
    have := le_of_mul_le_mul_left hmain2 hF
    linarith
  ·
    have hQ : 1 ≤ P * T * (E ^ 890) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hPpos hT)
        (one_le_pow₀ (one_le_pow₀ hE1))
    have hD : v ^ 2 * (r * P * T) * (r * E ^ 890) ^ 2 * v * E ^ 1000 / r ^ 3
        = v ^ 3 * E ^ 1000 * (P * T * (E ^ 890) ^ 2) := by
      rw [div_eq_iff (pow_ne_zero 3 hr.ne')]; ring
    rw [hD]
    have hDpos : 0 < v ^ 3 * E ^ 1000 * (P * T * (E ^ 890) ^ 2) :=
      mul_pos (mul_pos (pow_pos hv0 3) (pow_pos hE0 _)) (by linarith)
    rw [div_le_iff₀ hDpos]
    have hv2 : E ^ 1020 * u ≤ (E ^ 1000) ^ 6 * v ^ 3 := by
      calc E ^ 1020 * u ≤ (E ^ 1000) ^ 4 * v ^ 2 := hcu
        _ ≤ (E ^ 1000) ^ 4 * v ^ 2 * ((E ^ 1000) ^ 2 * v) :=
            le_mul_of_one_le_right (mul_nonneg (pow_nonneg (pow_nonneg hE0.le _) _) (sq_nonneg _))
              hA2v
        _ = (E ^ 1000) ^ 6 * v ^ 3 := by ring
    calc 4 * E ^ 1020 * u ≤ 4 * ((E ^ 1000) ^ 6 * v ^ 3) := by linarith
      _ ≤ 4 * ((E ^ 1000) ^ 6 * v ^ 3) * (P * T * (E ^ 890) ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg (by norm_num)
            (mul_nonneg (pow_nonneg (pow_nonneg hE0.le _) _) (pow_nonneg hv0.le _))) hQ
      _ = 4 * (E ^ 1000) ^ 5 * (v ^ 3 * E ^ 1000 * (P * T * (E ^ 890) ^ 2)) := by ring

end SKSharp.Short.Proofs
