module
public import Signed

@[expose] public section

namespace SKSharp.Cavity
noncomputable section
open Finset
open scoped Nat

abbrev I := Set.Icc (0 : ℝ) 1
abbrev derivOn (f : ℝ → ℝ) (n : ℕ) (x : ℝ) := iteratedDerivWithin n f I x

theorem scalarSubset {T : Type} (n : ℕ) (L : Signed.SumFn T) (fin : Signed.FiniteSum L)
    (M F : T → ℝ) (c R : Finset ℕ → T → ℝ) (V : ℕ → ℝ)
    (separate : ∀ t, M t = ∑ S ∈ (range n).powerset, c S t * R S t)
    (symm : ∀ S ∈ (range n).powerset, L (fun t => c S t * R S t * F t) = V S.card) :
    L (fun t => M t * F t) = ∑ S ∈ (range n).powerset, V S.card := by
  have lin (U : Finset (Finset ℕ)) :
      L (fun t => ∑ S ∈ U, c S t * R S t * F t) =
        ∑ S ∈ U, L (fun t => c S t * R S t * F t) := by
    induction U using Finset.induction_on with
    | empty =>
      have h := fin.mul 0 (fun _ => 0)
      simpa using h
    | insert i U hi ih =>
      simp only [sum_insert hi]
      rw [fin.add,ih]
  simp_rw [separate, sum_mul]
  exact (lin _).trans (sum_congr rfl symm)

theorem triangular {B : ℝ → ℝ} {C : ℕ → ℝ → ℝ} (k : ℕ)
    (h : ∀ n ≤ k, derivOn B n 0 =
      ∑ S ∈ (range n).powerset, derivOn (C S.card) (n-S.card) 0) :
    taylorWithinEval B k I 0 1 =
      ∑ j ∈ range (k+1), taylorWithinEval (C j) (k-j) I 0 1 / (j ! : ℝ) := by
  have aux (f : ℝ → ℝ) (n : ℕ) :
      taylorWithinEval f n I 0 1 = ∑ l ∈ range (n+1), derivOn f l 0 / (l ! : ℝ) := by
    simp only [taylor_within_apply,sub_zero,one_pow,mul_one,smul_eq_mul,derivOn]
    exact sum_congr rfl (fun _ _ => by rw [div_eq_inv_mul])
  rw [aux]
  let F : ℕ → ℕ → ℝ := fun j l => derivOn (C j) l 0 / (l ! : ℝ) / (j ! : ℝ)
  refine Eq.trans ?_ ((sum_range_diag_flip (k+1) F).trans ?_)
  · refine sum_congr rfl (fun n hn => ?_)
    have hn' : n ≤ k := Nat.le_of_lt_succ (mem_range.mp hn)
    rw [h n hn',sum_powerset_apply_card (fun j => derivOn (C j) (n-j) 0),
      card_range,Finset.sum_div]
    refine sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hn0 : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [nsmul_eq_mul,Nat.cast_choose ℝ hj']
    unfold F
    field_simp
  · refine sum_congr rfl (fun j hj => ?_)
    rw [aux,Finset.sum_div]
    have : k+1-j = k-j+1 := by have := mem_range.mp hj; omega
    rw [this]

theorem oneRow {B : ℝ → ℝ} {C : ℕ → ℝ → ℝ} (k : ℕ) {b : ℝ} {r : ℕ → ℝ}
    (h : ∀ n ≤ k, derivOn B n 0 =
      ∑ S ∈ (range n).powerset, derivOn (C S.card) (n-S.card) 0)
    (smoothB : ContDiffOn ℝ (k+1) B I)
    (smoothC : ∀ j ≤ k, ContDiffOn ℝ (↑(k-j : ℕ)+1) (C j) I)
    (bdB : ∀ x ∈ I, |derivOn B (k+1) x| ≤ b)
    (bdC : ∀ j ≤ k, ∀ x ∈ I, |derivOn (C j) (k-j+1) x| ≤ r j) :
    |B 1 - ∑ j ∈ range (k+1), C j 1 / (j ! : ℝ)| ≤
      b / (k ! : ℝ) + ∑ j ∈ range (k+1), r j / ((k-j)! : ℝ) / (j ! : ℝ) := by
  have hTaylor (f : ℝ → ℝ) (n : ℕ) (K : ℝ) (hf : ContDiffOn ℝ (n+1) f I)
      (hb : ∀ x ∈ I, |derivOn f (n+1) x| ≤ K) :
      |f 1 - taylorWithinEval f n I 0 1| ≤ K / (n ! : ℝ) := by
    have ht := taylor_mean_remainder_bound (n := n) zero_le_one hf
      (Set.right_mem_Icc.mpr zero_le_one)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
    simpa only [sub_zero, one_pow, mul_one, Real.norm_eq_abs] using ht
  refine (abs_sub_le _ (taylorWithinEval B k I 0 1) _).trans
    (add_le_add (hTaylor B k b smoothB bdB) ?_)
  rw [triangular k h, ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => ?_))
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ ↑(j !)),abs_sub_comm]
  exact div_le_div_of_nonneg_right (hTaylor (C j) (k-j) _ (smoothC j hj') (bdC j hj'))
    (by positivity)

end
end SKSharp.Cavity
