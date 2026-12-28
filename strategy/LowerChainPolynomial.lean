module
public import EnergyRadius
public import LowerChainCenter

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

def subdivisionCoefficient (η v ξ : ℝ) : ℝ :=
  16*((1/η+1)/v)*(14+4+8640/ξ+34560/(v^3*η))

theorem subdivisionCoefficient_pos {η v ξ : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hξ : 0 < ξ) : 0 < subdivisionCoefficient η v ξ := by
  unfold subdivisionCoefficient
  positivity

theorem subdivision_price_bound (D : Trial) (hρ : 0 < D.ρ) {η v ξ : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hξ : 0 < ξ) (n i : ℕ) :
    let k := (n:ℝ)+2
    let e := η/k
    let P := Real.sqrt (1/(v^2*e))
    16*(1/e+1)*Energy.radiusEnergyPrice D v P 4 (ξ/(2:ℝ)^i) n ≤
      (subdivisionCoefficient η v ξ/clockMass D.N D.β D.ρ)*k^5*(2:ℝ)^i := by
  let k := (n:ℝ)+2
  let s := (2:ℝ)^i
  let e := η/k
  let M := clockMass D.N D.β D.ρ
  let P := Real.sqrt (1/(v^2*e))
  let U := 14+4+8640/ξ+34560/(v^3*η)
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk₀ := zero_lt_one.trans_le hk
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs₀ := zero_lt_one.trans_le hs
  have hM : 0 < M := Energy.clockMass_pos D hρ
  have he : 0 < e := by dsimp [e]; positivity
  have hP : P^2 = k/(v^2*η) := by
    dsimp [P,e]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hDiv : 1/e+1 ≤ (1/η+1)*k := by
    rw [show 1/e=k/η by dsimp [e]; field_simp]
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add le_rfl hk
  have hK₃ : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : (1:ℕ) ≤ 3))
  have hKS : 1 ≤ k^3*s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) hs
  have hKS' : k ≤ k^3*s := hK₃.trans (le_mul_of_one_le_right (by positivity) hs)
  have hA : 14+4*k+8640*k/(ξ/s)+8640*k^2*P^2*4/v ≤ U*k^3*s := by
    unfold U
    rw [hP]
    have h₁ : (14:ℝ) ≤ 14*(k^3*s) := le_mul_of_one_le_right (by norm_num) hKS
    have h₂ : 4*k ≤ 4*(k^3*s) := mul_le_mul_of_nonneg_left hKS' (by norm_num)
    have h₃ : 8640*k/(ξ/s) ≤ (8640/ξ)*(k^3*s) := by
      calc
        _ = (8640/ξ)*(k*s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hK₃ hs₀.le) (by positivity)
    have h₄ : 8640*k^2*(k/(v^2*η))*4/v ≤ (34560/(v^3*η))*(k^3*s) := by
      calc
        _ = (34560/(v^3*η))*k^3 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) hs) (by positivity)
    nlinarith only [h₁,h₂,h₃,h₄]
  change 16*(1/e+1)*(k/(v*M)*(14+4*k+8640*k/(ξ/s)+8640*k^2*P^2*4/v)) ≤
      subdivisionCoefficient η v ξ/M*k^5*s
  calc
    _ ≤ 16*((1/η+1)*k)*(k/(v*M)*(U*k^3*s)) := by
      have h₁ : 0 ≤ k/(v*M)*(14+4*k+8640*k/(ξ/s)+8640*k^2*P^2*4/v) := by positivity
      have h₂ : 0 ≤ 16*((1/η+1)*k) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hDiv (by norm_num))
        (mul_le_mul_of_nonneg_left hA (by positivity)) h₁ h₂
    _ = _ := by unfold subdivisionCoefficient U; ring

theorem local_price_bound {C K E m k : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hm : 0 < m) (hk : 1 ≤ k) :
    64*(1+k^2)*K*C*(E*k^5)/m ≤ (128*K*C*E/m)*k^7 := by
  have h := one_le_pow₀ hk (n:=2)
  have he : 1+k^2 ≤ 2*k^2 := by linarith only [h]
  calc
    _ = (64*K*C*E/m)*(1+k^2)*k^5 := by ring
    _ ≤ (64*K*C*E/m)*(2*k^2)*k^5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by ring

end
end SKSharp.LowerChain
