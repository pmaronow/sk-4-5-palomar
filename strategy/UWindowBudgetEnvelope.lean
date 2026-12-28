module
public import UWindowInnovation
public import LowerBudgetLocal

@[expose] public section

open Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem list_order_le {n : ℕ} (hn : 0 < n) : ((2*order n:ℕ):ℝ)+2 ≤ 6*(ell n)^2 := by
  have h := order_cast_bound hn
  have he : 1 ≤ (ell n)^2 := one_le_pow₀ (ell_ge_one hn)
  linarith only [h,he]

theorem list_order_eventually :
    ∀ᶠ n : ℕ in atTop, ((2*order n:ℕ):ℝ)+2 ≤ ((root n)⁻¹)^16 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_to_root (by norm_num : (1:ℝ) ≤ 6) 2]
    with n hn h
  have hi : 1 ≤ (root n)⁻¹ := (one_le_inv₀ (root_pos hn)).mpr (root_le hn)
  have h' : (root n)⁻¹ ≤ ((root n)⁻¹)^16 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hi (by decide : (1:ℕ) ≤ 16))
  exact (list_order_le hn).trans (h.trans h')

def listEnvelope (C S : ℝ) : ℝ := 4*S+3600*C+7

def listExponent (B p : ℕ) : ℕ := p+3*B+4

theorem listEnvelope_ge_one {C S : ℝ} (hC : 1 ≤ C) (hS : 1 ≤ S) :
    1 ≤ listEnvelope C S := by unfold listEnvelope; linarith only [hC,hS]

set_option maxHeartbeats 900000 in
theorem listEnvelope_bounds {C S A v U : ℝ} {n B p : ℕ} (hn : 0 < n)
    (hC : 1 ≤ C) (hS : 1 ≤ S) (hA : 1 ≤ A) (hAb : A ≤ (ell n)^B)
    (hv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1) (_hU : 0 ≤ U) (hU' : U ≤ S*(ell n)^p) :
    let k := ((2*order n:ℕ):ℝ)+2
    let Z := listEnvelope C S*(ell n)^(listExponent B p)
    1 ≤ Z ∧ k ≤ Z ∧ U ≤ Z ∧ U*fineDensity A v ≤ Z ∧ v⁻¹ ≤ Z ∧
      (cutoff C A v k)⁻¹ ≤ Z := by
  let ℓ := ell n
  let k := ((2*order n:ℕ):ℝ)+2
  let Z := listEnvelope C S*ℓ^(listExponent B p)
  have hℓ := ell_ge_one hn
  have hℓ₀ := zero_le_one.trans hℓ
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hZ := listEnvelope_ge_one hC hS
  have hC₀ := zero_le_one.trans hC
  have hS₀ := zero_le_one.trans hS
  have hV : v⁻¹ ≤ A^2 := by
    refine (inv_anti₀ (Real.rpow_pos_of_pos hA₀ _) hv).trans ?_
    rw [← Real.rpow_neg hA₀.le,neg_neg,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hA₁ : A^(13/25:ℝ) ≤ A :=
    (Real.rpow_le_rpow_of_exponent_le hA (show (13/25:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hZ' {T : ℝ} {m : ℕ} (hT : T ≤ listEnvelope C S) (hm : m ≤ listExponent B p) :
      T*ℓ^m ≤ Z := mul_le_mul hT (pow_le_pow_right₀ hℓ hm)
        (pow_nonneg hℓ₀ _) (zero_le_one.trans hZ)
  have hK : k ≤ 6*ℓ^2 := list_order_le hn
  have hKD : fineDensity A v ≤ 4*A^2 := by
    unfold fineDensity
    have hP := (Real.rpow_le_rpow_of_exponent_le hA (show (51/50:ℝ) ≤ 2 by norm_num)).trans_eq
      (Real.rpow_natCast _ 2)
    have hSqrt : Real.sqrt v ≤ 1 := (Real.sqrt_le_sqrt hv₁).trans_eq Real.sqrt_one
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num : (0:ℝ) ≤ 4)) hSqrt
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hA2 : A^2 ≤ ℓ^(2*B) := by
    rw [Nat.mul_comm 2 B,pow_mul]
    exact pow_le_pow_left₀ hA₀.le hAb 2
  have hA3 : A^3 ≤ ℓ^(3*B) := by
    rw [Nat.mul_comm 3 B,pow_mul]
    exact pow_le_pow_left₀ hA₀.le hAb 3
  have hL : U*fineDensity A v ≤ (4*S)*ℓ^(p+2*B) := by
    refine (mul_le_mul hU' (hKD.trans (mul_le_mul_of_nonneg_left hA2 (by norm_num)))
      (by unfold fineDensity; positivity) (mul_nonneg hS₀ (pow_nonneg hℓ₀ _))).trans_eq ?_
    rw [pow_add]
    ring
  have hη : (cutoff C A v k)⁻¹ ≤ (3600*C)*ℓ^(3*B+4) := by
    unfold cutoff
    rw [inv_div]
    calc
      _ = (100*C)*(A^(13/25:ℝ)*v⁻¹)*k^2 := by ring
      _ ≤ (100*C)*ℓ^(3*B)*(6*ℓ^2)^2 := by
        have h : A^(13/25:ℝ)*v⁻¹ ≤ ℓ^(3*B) :=
          ((mul_le_mul hA₁ hV (inv_nonneg.mpr hv₀.le) hA₀.le).trans_eq (by ring : A*A^2 = A^3)).trans hA3
        exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
          (pow_le_pow_left₀ (by unfold k; positivity) hK 2) (sq_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hC₀) (pow_nonneg hℓ₀ _))
      _ = _ := by rw [pow_add]; ring
  have hNum (x : ℝ) (hx : x ≤ 4*S+3600*C+7) : x ≤ listEnvelope C S := hx
  refine ⟨one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hℓ),
    hK.trans (hZ' (hNum _ (by linarith only [hC,hS])) (by unfold listExponent; omega)),
    hU'.trans (hZ' (hNum _ (by linarith only [hC,hS])) (by unfold listExponent; omega)),
    hL.trans (hZ' (hNum _ (by linarith only [hC])) (by unfold listExponent; omega)),?_,?_⟩
  · refine (hV.trans hA2).trans ?_
    exact (one_mul (ℓ^(2*B))).symm.le.trans
      (hZ' hZ (show 2*B ≤ listExponent B p by unfold listExponent; omega))
  · exact hη.trans (hZ' (hNum _ (by linarith only [hS])) (by unfold listExponent; omega))

end
end SKSharp.UpperFlank
