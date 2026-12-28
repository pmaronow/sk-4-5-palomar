module
public import LowerBudgetCount

@[expose] public section

namespace SKSharp.BudgetScale
noncomputable section

theorem orderEnvelope {n j d : ℕ} {J D : ℝ} (hn : 0 < n) (hJ : 0 ≤ J) (hD : 0 ≤ D)
    (hj : (j:ℝ)+1 ≤ J*((d:ℝ)+1)) (hd : (d:ℝ)+1 ≤ D*(ell n)^(1/3:ℝ)) :
    ((2*order n+2:ℕ):ℝ) ≤ 6*(ell n)^2 ∧
    ((((j+1)*(2*order n+2)):ℕ):ℝ) ≤ 6*J*D*(ell n)^3 ∧
    ((2*((j+1)*(2*order n+2)):ℕ):ℝ) ≤ 12*J*D*(ell n)^3 ∧
    ((((2*j+cutoff n)*(order n+1)):ℕ):ℝ) ≤ 3*(2*J*D+21)*(ell n)^3 := by
  let ℓ := ell n
  have hℓ : 1 ≤ ℓ := ell_ge_one hn
  have hSquare : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  have hpow : ℓ^(1/3:ℝ) ≤ ℓ := by
    nth_rw 2 [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ (by norm_num)
  have hj' : (j:ℝ)+1 ≤ J*D*ℓ := by
    exact (hj.trans (mul_le_mul_of_nonneg_left
      (hd.trans (mul_le_mul_of_nonneg_left hpow hD)) hJ)).trans_eq (by ring)
  have hm : (order n:ℝ)+1 ≤ 3*ℓ^2 := by linarith only [(order_bounds hn).2,hSquare]
  have hml : (2:ℝ)*(order n:ℝ)+2 ≤ 6*ℓ^2 := by linarith only [hm]
  have hc : 2*(j:ℝ)+(cutoff n:ℝ) ≤ (2*J*D+21)*ℓ := by
    linarith only [hj',(cutoff_bounds hn).2]
  have hProduct : ((j:ℝ)+1)*(2*(order n:ℝ)+2) ≤ 6*J*D*ℓ^3 := by
    exact (mul_le_mul hj' hml (by positivity)
      (mul_nonneg (mul_nonneg hJ hD) (zero_le_one.trans hℓ))).trans_eq (by ring)
  push_cast
  exact ⟨hml,hProduct,by linarith only [hProduct],
    (mul_le_mul hc hm (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans hℓ))).trans_eq (by ring)⟩

theorem nat_le_two_pow (k : ℕ) : (k:ℝ) ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,hk]

theorem sharp_primary {H : ℝ} (hH : 0 ≤ H) (J : ℕ) :
    ∃ C : ℕ, ∀ {j d : ℕ}, j+1 ≤ J*(d+1) →
      2*(H*((j:ℝ)+1)^7)^(j+1)+1 ≤ (2:ℝ)^(C*(d+1)^2) := by
  let A := ⌈H⌉₊
  refine ⟨(A+7)*J^2+2,?_⟩
  intro j d hj
  let k := j+1
  have hA : H ≤ 2^A := (Nat.le_ceil H).trans (nat_le_two_pow A)
  have hk : 1 ≤ k := by omega
  have hB : H*(k:ℝ)^7 ≤ (2:ℝ)^(A+7*k) := by
    have hP := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) (nat_le_two_pow k) 7
    exact (mul_le_mul hA hP (by positivity) (by positivity)).trans_eq (by
      rw [← pow_mul,← pow_add]; congr 1; omega)
  have hp : (A+7*k)*k ≤ ((A+7)*J^2)*(d+1)^2 := by
    calc
      _ ≤ ((A+7)*k)*k := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right A (by omega)) _
      _ = (A+7)*k^2 := by ring
      _ ≤ (A+7)*(J*(d+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)
      _ = _ := by ring
  let E := ((A+7)*J^2)*(d+1)^2
  have he : 1 ≤ (2:ℝ)^E := one_le_pow₀ (by norm_num)
  have hR : (H*(k:ℝ)^7)^k ≤ (2:ℝ)^E := by
    refine (pow_le_pow_left₀ (mul_nonneg hH (by positivity)) hB _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hp
  rw [← Nat.cast_succ]
  change 2*(H*(k:ℝ)^7)^k+1 ≤ (2:ℝ)^(((A+7)*J^2+2)*(d+1)^2)
  calc
    _ ≤ 4*(2:ℝ)^E := by linarith only [hR,he]
    _ = (2:ℝ)^(E+2) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold E
      rw [Nat.add_mul ((A+7)*J^2) 2]
      apply Nat.add_le_add_left
      have h := Nat.pow_le_pow_left (show 1 ≤ d+1 by omega) 2
      rw [one_pow] at h
      simpa only [mul_one] using Nat.mul_le_mul_left 2 h

end
end SKSharp.BudgetScale
