module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open SKUpper UpperFlank BudgetScale

private noncomputable def polyDeg (k : ℝ) : ℕ := ⌈3*k/2⌉₊

private noncomputable def qRate : ℝ := (2:ℝ)^(-(1/27:ℝ))

private noncomputable def Kcoef (B C : ℝ) : ℝ :=
  4*(1+earlyCutUniversal)*(B*(67*C)) + (4*(1+earlyCutUniversal)*(B*(67*C)))^(3/2:ℝ)

private noncomputable def gTerm (k : ℝ) (m : ℕ) : ℝ := (1+(m:ℝ))^(polyDeg k)*qRate^m

private theorem qRate_pos : 0 < qRate := by
  unfold qRate; positivity

private theorem qRate_lt_one : qRate < 1 := by
  unfold qRate
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

private theorem gTerm_nonneg (k : ℝ) (m : ℕ) : 0 ≤ gTerm k m := by
  unfold gTerm
  have h0 : (0:ℝ) ≤ 1 + (m:ℝ) := by positivity
  exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg qRate_pos.le _)

private theorem gTerm_summable (k : ℝ) : Summable (gTerm k) := by
  have hqN : ‖qRate‖ < 1 := by
    rw [Real.norm_of_nonneg qRate_pos.le]; exact qRate_lt_one
  have hS : Summable (fun j : ℕ => (j:ℝ)^(polyDeg k)*qRate^j) :=
    summable_pow_mul_geometric_of_norm_lt_one (polyDeg k) hqN
  have hShift := (summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^(polyDeg k)*qRate^j) 1).2 hS
  apply (hShift.mul_right qRate⁻¹).congr
  intro m
  have hq0 : qRate ≠ 0 := qRate_pos.ne'
  unfold gTerm
  simp only [Nat.cast_add, Nat.cast_one]
  rw [pow_succ]
  field_simp
  ring

private theorem two_pow_rate (m : ℕ) : ((2:ℝ)^m)^(-(1/27:ℝ)) = qRate^m := by
  unfold qRate
  rw [← Real.rpow_natCast (2:ℝ) m, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

private theorem decay_pow_bound {y u : ℝ} (hu : 0 < u) (hy : u^(1/3:ℝ) ≤ y) :
    y^(-(1/9:ℝ)) ≤ u^(-(1/27:ℝ)) := by
  have hu3 : 0 < u^(1/3:ℝ) := Real.rpow_pos_of_pos hu _
  have h := Real.rpow_le_rpow_of_nonpos hu3 hy (by norm_num : -(1/9:ℝ) ≤ 0)
  rw [← Real.rpow_mul hu.le, show (1/3:ℝ) * -(1/9) = -(1/27) by norm_num] at h
  exact h

private theorem key_bound {r A v u : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hcap : A ≤ r^(-(7/20:ℝ))) (hv : A^(-(501/500:ℝ)) ≤ v) (hu : 0 ≤ u) (hur : u*r ≤ 1) :
    u^(1/3:ℝ) * (Real.sqrt A * r) ≤ v := by
  have hA0 : 0 < A := by linarith
  have hr1 : r ≤ 1 := by
    by_contra h
    have h' : 1 < r := not_le.mp h
    have := Real.rpow_lt_one_of_one_lt_of_neg h' (by norm_num : -(7/20:ℝ) < 0)
    linarith
  have hu' : u ≤ r⁻¹ := by
    calc u = u*r*r⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      _ ≤ 1*r⁻¹ := mul_le_mul_of_nonneg_right hur (inv_nonneg.2 hr.le)
      _ = r⁻¹ := one_mul _
  have h1 : u^(1/3:ℝ) * r ≤ r^(2/3:ℝ) := by
    calc u^(1/3:ℝ) * r ≤ (r⁻¹)^(1/3:ℝ) * r :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu hu' (by norm_num)) hr.le
      _ = r^(2/3:ℝ) := by
          rw [Real.inv_rpow hr.le, show (2/3:ℝ) = 1 - 1/3 by norm_num, Real.rpow_sub hr,
            Real.rpow_one]
          ring
  have hc : A^(751/500:ℝ) ≤ (r^(-(7/20:ℝ)))^(751/500:ℝ) :=
    Real.rpow_le_rpow hA0.le hcap (by norm_num)
  rw [← Real.rpow_mul hr.le] at hc
  have hk : r^(2/3:ℝ) * r^(-(7/20:ℝ)*(751/500:ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hr]
    exact Real.rpow_le_one hr.le hr1 (by norm_num)
  have hmain : r^(2/3:ℝ) * A^(751/500:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hr.le _)).trans hk
  have e1 : A^(1/2:ℝ) * A^(501/500:ℝ) = A^(751/500:ℝ) := by
    rw [← Real.rpow_add hA0]; norm_num
  have e2 : A^(-(501/500):ℝ) * A^(501/500:ℝ) = 1 := by
    rw [← Real.rpow_add hA0]; norm_num
  have h2 : r^(2/3:ℝ) * A^(1/2:ℝ) ≤ A^(-(501/500):ℝ) := by
    calc r^(2/3:ℝ) * A^(1/2:ℝ)
        = r^(2/3:ℝ) * A^(1/2:ℝ) * (A^(-(501/500):ℝ) * A^(501/500:ℝ)) := by rw [e2, mul_one]
      _ = (r^(2/3:ℝ) * A^(751/500:ℝ)) * A^(-(501/500):ℝ) := by rw [← e1]; ring
      _ ≤ 1 * A^(-(501/500):ℝ) := mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hA0.le _)
      _ = A^(-(501/500):ℝ) := one_mul _
  rw [Real.sqrt_eq_rpow]
  calc u^(1/3:ℝ) * (A^(1/2:ℝ) * r) = (u^(1/3:ℝ) * r) * A^(1/2:ℝ) := by ring
    _ ≤ r^(2/3:ℝ) * A^(1/2:ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hA0.le _)
    _ ≤ A^(-(501/500):ℝ) := h2
    _ ≤ v := hv

private theorem Kcoef_nonneg {B C : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) : 0 ≤ Kcoef B C := by
  have hU : 0 ≤ earlyCutUniversal := by unfold earlyCutUniversal; positivity
  have ha0 : 0 ≤ 4*(1+earlyCutUniversal)*(B*(67*C)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  unfold Kcoef
  exact add_nonneg ha0 (Real.rpow_nonneg ha0 _)

private theorem ec_bound {B C k : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (_hk : 0 ≤ k) (m : ℕ) :
    earlyCutCoefficient (B*(67*C*(1+(m:ℝ))^k)) ≤ Kcoef B C * (1+(m:ℝ))^(polyDeg k) := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : (0:ℝ) ≤ 1+(m:ℝ) := by linarith
  have h1 : (1:ℝ) ≤ 1+(m:ℝ) := by linarith
  have hX0 : 0 ≤ (1+(m:ℝ))^k := Real.rpow_nonneg h0 _
  have hceil : 3*k/2 ≤ ((polyDeg k : ℕ) : ℝ) := by
    unfold polyDeg; exact Nat.le_ceil _
  have hX1 : (1+(m:ℝ))^k ≤ (1+(m:ℝ))^(polyDeg k) := by
    calc (1+(m:ℝ))^k ≤ (1+(m:ℝ))^((polyDeg k : ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (1+(m:ℝ))^(polyDeg k) := Real.rpow_natCast _ _
  have hX32 : ((1+(m:ℝ))^k)^(3/2:ℝ) ≤ (1+(m:ℝ))^(polyDeg k) := by
    rw [← Real.rpow_mul h0]
    calc (1+(m:ℝ))^(k*(3/2)) ≤ (1+(m:ℝ))^((polyDeg k : ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = (1+(m:ℝ))^(polyDeg k) := Real.rpow_natCast _ _
  have hU : 0 ≤ earlyCutUniversal := by unfold earlyCutUniversal; positivity
  have ha0 : 0 ≤ 4*(1+earlyCutUniversal)*(B*(67*C)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hW : 4*(1+earlyCutUniversal)*(B*(67*C*(1+(m:ℝ))^k))
      = (4*(1+earlyCutUniversal)*(B*(67*C))) * (1+(m:ℝ))^k := by ring
  unfold earlyCutCoefficient Kcoef
  rw [hW, Real.mul_rpow ha0 hX0]
  calc _ ≤ (4*(1+earlyCutUniversal)*(B*(67*C))) * (1+(m:ℝ))^(polyDeg k)
        + (4*(1+earlyCutUniversal)*(B*(67*C)))^(3/2:ℝ) * (1+(m:ℝ))^(polyDeg k) :=
        add_le_add (mul_le_mul_of_nonneg_left hX1 ha0)
          (mul_le_mul_of_nonneg_left hX32 (Real.rpow_nonneg ha0 _))
    _ = _ := by ring

private theorem excess_shell {B C k : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hk : 0 ≤ k)
    {s : ShortScope} {n : ℕ} (x : ShortCase s n) {m : ℕ} (hm : m ∈ x.shells) :
    x.excess B C k m ≤
      (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ))) * gTerm k m := by
  have hm' := hm
  simp only [ShortCase.shells, Finset.mem_filter, Finset.mem_Icc] at hm'
  obtain ⟨⟨hm1, -⟩, hpow⟩ := hm'
  have hN : x.D.N = n := x.time.1
  have hNpos : 0 < x.D.N := by
    rw [hN]
    have := x.size
    omega
  have hr : 0 < x.r := radius_pos hNpos
  have hhs : hardStart x.D.N = x.r^2 := rfl
  have hne : hardStart x.D.N ≠ 0 := by
    rw [hhs]; positivity
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hρ : x.D.ρ = x.A * x.r^2 := by
    rw [← hhs]
    exact (div_mul_cancel₀ x.D.ρ hne).symm
  have hcap : x.A ≤ x.r^(-(7/20:ℝ)) := by
    have h := x.cap
    have e : x.r = radius n := by
      show radius x.D.N = radius n
      rw [hN]
    rw [← e] at h
    exact h
  have hhigh : x.A^(-(501/500:ℝ)) ≤ x.v := x.high
  have h2pow : (2:ℝ) ≤ (2:ℝ)^m := by
    calc (2:ℝ) = (2:ℝ)^1 := (pow_one 2).symm
      _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm1
  have hu1 : 1 ≤ (2:ℝ)^m/2 := by linarith
  have hu0 : 0 ≤ (2:ℝ)^m/2 := by linarith
  have h2r : (2:ℝ)^m * x.r ≤ 2 := (le_div_iff₀ hr).1 hpow
  have hur : (2:ℝ)^m/2 * x.r ≤ 1 := by
    have e : (2:ℝ)^m/2 * x.r = ((2:ℝ)^m * x.r)/2 := by ring
    rw [e]
    linarith
  have hkey := key_bound hr hA1 hcap hhigh hu0 hur
  have hsq : Real.sqrt x.D.ρ = Real.sqrt x.A * x.r := by
    rw [hρ, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hr.le]
  have hsqpos : 0 < Real.sqrt x.D.ρ := by
    rw [hsq]; exact mul_pos (Real.sqrt_pos.2 hA0) hr
  have hyl : ((2:ℝ)^m/2)^(1/3:ℝ) ≤ x.y m := by
    show _ ≤ min ((2:ℝ)^m) (x.v / Real.sqrt x.D.ρ)
    apply le_min
    · have h2m : (0:ℝ) ≤ (2:ℝ)^m := by positivity
      calc ((2:ℝ)^m/2)^(1/3:ℝ) ≤ ((2:ℝ)^m/2)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
        _ = (2:ℝ)^m/2 := Real.rpow_one _
        _ ≤ (2:ℝ)^m := by linarith
    · rw [le_div_iff₀ hsqpos, hsq]
      exact hkey
  have hy0 : 0 ≤ x.y m := le_trans (Real.rpow_nonneg hu0 _) hyl
  have hu_pos : 0 < (2:ℝ)^m/2 := by linarith
  have hdec : (x.y m)^(-(1/9:ℝ)) ≤ ((2:ℝ)^m/2)^(-(1/27:ℝ)) :=
    decay_pow_bound hu_pos hyl
  have h2m : (0:ℝ) ≤ (2:ℝ)^m := by positivity
  have hhalf : (0:ℝ) ≤ 1/2 := by norm_num
  have hu_eq : ((2:ℝ)^m/2)^(-(1/27:ℝ)) = qRate^m * (1/2:ℝ)^(-(1/27:ℝ)) := by
    rw [show (2:ℝ)^m/2 = (2:ℝ)^m * (1/2) by ring, Real.mul_rpow h2m hhalf, two_pow_rate]
  have hAexp : x.A^(-(1/750:ℝ)) ≤ x.A^(-(1/2000:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hdec0 : 0 ≤ earlyCutDecay x.A (x.y m) := by
    unfold earlyCutDecay
    exact mul_nonneg (Real.rpow_nonneg hA0.le _) (Real.rpow_nonneg hy0 _)
  have hdecay : earlyCutDecay x.A (x.y m)
      ≤ x.A^(-(1/2000:ℝ)) * (qRate^m * (1/2:ℝ)^(-(1/27:ℝ))) := by
    unfold earlyCutDecay
    exact mul_le_mul hAexp (hdec.trans_eq hu_eq) (Real.rpow_nonneg hy0 _) (Real.rpow_nonneg hA0.le _)
  have hexc : x.excess B C k m = earlyCutCoefficient (B*(67*C*(1+(m:ℝ))^k))
      * pressureBudget x.D.N * earlyCutDecay x.A (x.y m) := rfl
  have hEC := ec_bound hB hC hk m
  have hP : 0 ≤ pressureBudget x.D.N := by
    unfold pressureBudget; positivity
  have hK := Kcoef_nonneg hB hC
  have hNn : 0 ≤ (1+(m:ℝ))^(polyDeg k) := by positivity
  have hstep : earlyCutCoefficient (B*(67*C*(1+(m:ℝ))^k)) * pressureBudget x.D.N
      * earlyCutDecay x.A (x.y m)
      ≤ (Kcoef B C * (1+(m:ℝ))^(polyDeg k)) * pressureBudget x.D.N
        * (x.A^(-(1/2000:ℝ)) * (qRate^m * (1/2:ℝ)^(-(1/27:ℝ)))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hEC hP) hdecay hdec0
      (mul_nonneg (mul_nonneg hK hNn) hP)
  rw [hexc]
  refine hstep.trans_eq ?_
  unfold gTerm
  ring

public theorem ShortMaskSeries : SKSharp.ShortMaskSeriesStatement := by
  intro B C k hB hC hk
  refine ⟨Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ)) * ∑' m, gTerm k m, ?_, ?_⟩
  · have hc : 0 ≤ (1/2:ℝ)^(-(1/27:ℝ)) := by positivity
    exact mul_nonneg (mul_nonneg (Kcoef_nonneg hB hC) hc) (tsum_nonneg (gTerm_nonneg k))
  · intro s n x
    have hsum : ∑ m ∈ x.shells, x.excess B C k m ≤
        ∑ m ∈ x.shells, (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ)))
          * gTerm k m :=
      Finset.sum_le_sum (fun m hm => excess_shell hB hC hk x hm)
    have hA1 : 1 ≤ x.A := x.one
    have hpos : 0 ≤ (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ))) := by
      have hP : 0 ≤ pressureBudget x.D.N := by unfold pressureBudget; positivity
      have hc : 0 ≤ (1/2:ℝ)^(-(1/27:ℝ)) := by positivity
      have hAp : 0 ≤ x.A^(-(1/2000:ℝ)) := Real.rpow_nonneg (by linarith) _
      exact mul_nonneg (mul_nonneg (Kcoef_nonneg hB hC) hc) (mul_nonneg hP hAp)
    have hG : ∑ m ∈ x.shells, gTerm k m ≤ ∑' m, gTerm k m :=
      (gTerm_summable k).sum_le_tsum _ (fun m _ => gTerm_nonneg k m)
    calc ∑ m ∈ x.shells, x.excess B C k m
        ≤ ∑ m ∈ x.shells, (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ)))
          * gTerm k m := hsum
      _ = (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ)))
          * ∑ m ∈ x.shells, gTerm k m := by rw [Finset.mul_sum]
      _ ≤ (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ))) * (pressureBudget x.D.N * x.A^(-(1/2000:ℝ)))
          * ∑' m, gTerm k m := mul_le_mul_of_nonneg_left hG hpos
      _ = (Kcoef B C * (1/2:ℝ)^(-(1/27:ℝ)) * ∑' m, gTerm k m) * x.baseLoss := by
          unfold ShortCase.baseLoss; ring

end SKSharp.Short.Proofs
