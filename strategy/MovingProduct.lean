module
public import MovingSum

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {ι : Type*} {s : Finset ι} {n d : ℕ}

lemma prod_constant (x : ι → ℝ) (a : ℝ) (ha : 1 ≤ a)
    (hx : ∀ i ∈ s, |x i| ≤ a) (hn : d*s.card ≤ n) :
    (∏ i ∈ s, (1+|x i|)^d) ≤ 2^n*a^n := by
  calc
    _ ≤ ∏ _i ∈ s, (2*a)^d := Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun i hi =>
        pow_le_pow_left₀ (by positivity) (by linarith only [ha,hx i hi]) _)
    _ = (2*a)^(d*s.card) := by rw [Finset.prod_const,pow_mul]
    _ ≤ (2*a)^n := pow_le_pow_right₀ (by linarith only [ha]) hn
    _ = _ := mul_pow _ _ _

theorem prod_moment (x : ι → ℝ) (hn : d*s.card ≤ n) :
    (∏ i ∈ s, (1+|x i|)^d) ≤ 2^n * (1 + ∑ i ∈ s, |x i|^n) := by
  have hp (i : ι) (_ : i ∈ s) : 0 ≤ |x i|^n := by positivity
  by_cases h : ∀ i ∈ s, |x i| ≤ 1
  · refine (prod_constant x 1 le_rfl h hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [one_pow]
    exact le_add_of_nonneg_right (Finset.sum_nonneg hp)
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun k => |x k|) ⟨i,hi⟩
  refine (prod_constant x _ (hi'.le.trans (hm _ hi)) hm hn).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (Finset.single_le_sum hp hj).trans (le_add_of_nonneg_left zero_le_one)

lemma prod_moment_sq (x : ι → ℝ) (hn : 2*d*s.card ≤ n) :
    (∏ i ∈ s, (1+|x i|)^d)^2 ≤ 2^n * (1 + ∑ i ∈ s, |x i|^n) := by
  rw [← Finset.prod_pow]
  simp_rw [← pow_mul, Nat.mul_comm d 2]
  exact prod_moment x hn

end
end SKSharp.Moving
