module
public import SidesLocal
public import LowerBudgetOrders

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open BudgetScale
def price (d C : ℕ) := (2:ℝ)^(C*(d+1)^2)

lemma price_pos (d C : ℕ) : 0 < price d C := by unfold price; positivity

def Small (d C : ℕ) (x : ℝ) := x ∈ Icc (0:ℝ) (price d C)

namespace Small

variable {d A B : ℕ} {x y : ℝ}

lemma of_nat {n : ℕ} (hn : n ≤ A*(d+1)) : Small d A (n:ℝ) := by
  refine ⟨by positivity,(nat_le_two_pow _).trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (hn.trans
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))

lemma fixed (d : ℕ) (hx : 0 ≤ x) : Small d ⌈x⌉₊ x :=
  ⟨hx,(Nat.le_ceil x).trans (of_nat (d := d)
    (Nat.le_mul_of_pos_right ⌈x⌉₊ (Nat.succ_pos _))).2⟩

lemma unit (d : ℕ) : Small d 0 1 := ⟨zero_le_one,by simp [price]⟩

lemma two (d : ℕ) : Small d 1 2 := by
  refine ⟨by norm_num,?_⟩
  have h : 1 ≤ 1*(d+1)^2 := by exact Nat.succ_le_of_lt (by positivity)
  exact (pow_one (2:ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h)

lemma paid (d A : ℕ) : Small d A (price d A) := ⟨(price_pos _ _).le,le_rfl⟩

lemma lower (hx : Small d A x) (hy : 0 ≤ y) (h : y ≤ x) : Small d A y :=
  ⟨hy,h.trans hx.2⟩

lemma mul (hx : Small d A x) (hy : Small d B y) : Small d (A+B) (x*y) :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_mul hx.2 hy.2 hy.1 (price_pos _ _).le).trans_eq
    (by unfold price; rw [Nat.add_mul,pow_add])⟩

lemma add (hx : Small d A x) (hy : Small d B y) : Small d (1+(A+B)) (x+y) := by
  have hA : 1 ≤ price d A := one_le_pow₀ (by norm_num)
  have hB : 1 ≤ price d B := one_le_pow₀ (by norm_num)
  refine ((two d).mul ((paid d A).mul (paid d B))).lower (add_nonneg hx.1 hy.1) ?_
  have ha := hx.2.trans (le_mul_of_one_le_right (price_pos _ _).le hB)
  have hb := hy.2.trans (le_mul_of_one_le_left (price_pos _ _).le hA)
  linarith only [ha,hb]

end Small

theorem two_prices {H : ℝ} (hH : 0 < H) (J : ℕ) :
    ∃ A : ℕ, ∀ k d : ℕ, 2 ≤ k → 2*k ≤ J*(d+1) →
      Small d A (windowPrice k H) ∧ Small d (⌈(84:ℝ)⌉₊+A)
        (pairPrice (2*k) (windowPrice k H)) := by
  let K := 1 + 64*64*H*2^7
  have hK : 0 ≤ K := by unfold K;positivity
  obtain ⟨A,hA⟩ := sharp_primary hK J
  refine ⟨A,?_⟩
  intro k d hk hj
  let n := 2*k
  let B := windowPrice k H
  let R := K*(n:ℝ)^7
  have hn : 1 ≤ n := by unfold n; omega
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := hA (j := n-1) (d := d) (by rw [Nat.sub_add_cancel hn];exact hj)
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn] at hh
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hn')
  have hR : Small d A (R^n) := by
    refine ⟨pow_nonneg (zero_le_one.trans hr) _,le_trans ?_ hh⟩
    change R^n ≤ 2*R^n+1
    linarith only [pow_nonneg (zero_le_one.trans hr) n]
  have hB : 0 ≤ B := by unfold B windowPrice;positivity
  have h₁ : 64*B ≤ R := by
    unfold B windowPrice R K n
    push_cast
    linarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 7]
  refine ⟨hR.lower hB (le_trans (show B ≤ R by linarith only [h₁,hB]) ?_),?_⟩
  · simpa only [pow_one] using (pow_le_pow_right₀ hr hn)
  have hp := hR.lower (pow_nonneg (show 0 ≤ 64*B by positivity) n)
    (pow_le_pow_left₀ (by positivity) h₁ n)
  have e : pairPrice n B = 84*(64*B)^n := by
    unfold pairPrice charge
    rw [show (64:ℝ) = 4^3 by norm_num,mul_pow (4^3:ℝ) B,← pow_mul,← pow_mul,
      Nat.mul_comm n 3]
    ring
  change Small _ _ (pairPrice n B)
  rw [e]
  exact (Small.fixed d (by norm_num : (0:ℝ) ≤ 84)).mul hp

end
end SKSharp.Sides
