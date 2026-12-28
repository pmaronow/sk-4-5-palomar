module
public import UWindowPhysical

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def energyConstant (T : ℝ) := 4*(18+8640*16+8640*T^2)

theorem energyConstant_pos (T : ℝ) : 0 < energyConstant T := by
  unfold energyConstant
  positivity

theorem chainPrefactor_le {A v T : ℝ} (hA : 0 < A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (n : ℕ) :
    let k := (n:ℝ)+2
    Energy.chainPrefactor 4 v (T*k*Real.sqrt (v^2*tailFactor A v)) 1 (1/16) n ≤
      energyConstant T*k^5*tailFactor A v := by
  let k := (n:ℝ)+2
  let P := tailFactor A v
  have hk : 1 ≤ k := by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hk₀ := zero_le_one.trans hk
  have hA₀ := hA.le
  have hV : v⁻¹ ≤ P := by
    unfold P tailFactor
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_ge hv hv₁ (by norm_num)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hA₀ _))
  have hP := (inv_nonneg.mpr hv.le).trans hV
  have hSqrt : Real.sqrt (v^2*P)^2 = v^2*P := Real.sq_sqrt (by positivity)
  have hp1 : k ≤ k^5 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : (1:ℕ) ≤ 5))
  have h1 : k/v ≤ k^5*P := calc
    _ ≤ k*P := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hV hk₀
    _ ≤ _ := mul_le_mul_of_nonneg_right hp1 hP
  have h2 : k^2/v ≤ k^5*P := calc
    _ ≤ k^2*P := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hV (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (by decide)) hP
  change Energy.chainPrefactor 4 v (T*k*Real.sqrt (v^2*P)) 1 (1/16) n ≤ energyConstant T*k^5*P
  have he : Energy.chainPrefactor 4 v (T*k*Real.sqrt (v^2*P)) 1 (1/16) n =
      4*(14*(k/v)+(4+8640*16)*(k^2/v)+8640*T^2*k^5*P) := by
    unfold Energy.chainPrefactor
    change 4*(k/v)*(14+4*k+8640*k/(1/16)+8640*k^2*(T*k*Real.sqrt (v^2*P))^2*1/v) = _
    rw [mul_pow,mul_pow,hSqrt]
    field_simp
    ring
  rw [he]
  unfold energyConstant
  linarith only [h1,h2]

theorem chainPrice_le {A v K F V T : ℝ} (hA : 0 < A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hK : 0 ≤ K) (hF : 0 ≤ F) (hV : 0 < V)
    (hScale : K*F^2*tailFactor A v ≤ 8*V) (n : ℕ) :
    let k := (n:ℝ)+2
    Energy.chainPrice (4*F) (4*K*F)
      (Energy.chainPrefactor 4 v (T*k*Real.sqrt (v^2*tailFactor A v)) 1 (1/16) n) V n ≤
      (1024*energyConstant T)*k^7 := by
  let k := (n:ℝ)+2
  let P := tailFactor A v
  let Q := energyConstant T
  have hQ := energyConstant_pos T
  have hK₂ : 1 ≤ k^2 := one_le_pow₀ (by unfold k; linarith only [Nat.cast_nonneg (α:=ℝ) n])
  change Energy.chainPrice (4*F) (4*K*F)
    (Energy.chainPrefactor 4 v (T*k*Real.sqrt (v^2*P)) 1 (1/16) n) V n ≤ (1024*Q)*k^7
  unfold Energy.chainPrice
  calc
    _ ≤ (1+k^2)*4*(4*F)*(4*K*F)*(Q*k^5*P)/V := by
      apply div_le_div_of_nonneg_right _ hV.le
      exact mul_le_mul_of_nonneg_left (chainPrefactor_le hA hv hv₁ n) (by positivity)
    _ = ((1+k^2)*64*Q*k^5)*(K*F^2*P)/V := by ring
    _ ≤ ((1+k^2)*64*Q*k^5)*(8*V)/V :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by positivity)) hV.le
    _ = (1+k^2)*(512*Q*k^5) := by field_simp; ring
    _ ≤ _ := by
      have h : 1+k^2 ≤ 2*k^2 := by linarith only [hK₂]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

end
end SKSharp.UpperFlank
