module
public import SidesGrowth

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Sides
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def StageSmall (J : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ A : ℕ, ∀ d k : ℕ, k ≤ J*(d+1) → Small d A (f d k)

namespace StageSmall

variable {J : ℕ} {f g : ℕ → ℕ → ℝ}

theorem const (J : ℕ) {a : ℝ} (ha : 0 ≤ a) : StageSmall J (fun _ _ => a) :=
  ⟨⌈a⌉₊,fun d _ _ => Small.fixed d ha⟩

theorem price (J A : ℕ) : StageSmall J (fun d _ => Sides.price d A) :=
  ⟨A,fun d _ _ => Small.paid d A⟩

theorem order (J : ℕ) : StageSmall J (fun _ k => (k:ℝ)) :=
  ⟨J,fun _ _ h => Small.of_nat h⟩

theorem lower (h : StageSmall J f) (h₀ : ∀ d k, k ≤ J*(d+1) → 0 ≤ g d k)
    (hfg : ∀ d k, k ≤ J*(d+1) → g d k ≤ f d k) : StageSmall J g := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun d k h => (hA d k h).lower (h₀ d k h) (hfg d k h)⟩

theorem add (h : StageSmall J f) (h' : StageSmall J g) :
    StageSmall J (fun d k => f d k+g d k) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  exact ⟨1+(A+B),fun d k h => (hA d k h).add (hB d k h)⟩

theorem mul (h : StageSmall J f) (h' : StageSmall J g) :
    StageSmall J (fun d k => f d k*g d k) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := h'
  exact ⟨A+B,fun d k h => (hA d k h).mul (hB d k h)⟩

theorem const_mul (h : StageSmall J f) {c : ℝ} (hc : 0 ≤ c) :
    StageSmall J (fun d k => c*f d k) := (const J hc).mul h

theorem mul_const (h : StageSmall J f) {c : ℝ} (hc : 0 ≤ c) :
    StageSmall J (fun d k => f d k*c) := h.mul (const J hc)

theorem div_const (h : StageSmall J f) {c : ℝ} (hc : 0 ≤ c) :
    StageSmall J (fun d k => f d k/c) := by
  simpa only [div_eq_mul_inv] using h.mul_const (inv_nonneg.mpr hc)

theorem pow (h : StageSmall J f) (n : ℕ) : StageSmall J (fun d k => (f d k)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const J zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sqrt (h : StageSmall J f) : StageSmall J (fun d k => √(f d k)) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A,fun d k hd => ?_⟩
  have hB : 1 ≤ Sides.price d A := one_le_pow₀ (by norm_num)
  refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt (hA d k hd).2).trans ?_⟩
  nlinarith [Real.sq_sqrt (zero_le_one.trans hB), Real.sqrt_nonneg (Sides.price d A)]

theorem two_pow_order (J : ℕ) : StageSmall J (fun _ k => (2:ℝ)^k) := by
  refine ⟨J,fun d k hk => ⟨by positivity,?_⟩⟩
  exact pow_le_pow_right₀ (by norm_num) (hk.trans (Nat.mul_le_mul_left _ (by
    nlinarith only [show 1 ≤ d+1 by omega, Nat.zero_le d])))

theorem moment_order (J : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    StageSmall J (fun _ k => (H*(k:ℝ)^7)^k) := by
  obtain ⟨A,hA⟩ := BudgetScale.sharp_primary hH J
  refine ⟨A,fun d k hk => ?_⟩
  by_cases h : k = 0
  · subst k
    refine ⟨by simp,?_⟩
    change (H*((0:ℕ):ℝ)^7)^0 ≤ Sides.price d A
    rw [pow_zero]
    exact one_le_pow₀ (by norm_num)
  have hk₁ : 1 ≤ k := by omega
  have hh := hA (j:=k-1) (d:=d) (by rwa [Nat.sub_add_cancel hk₁])
  have he : ((k-1:ℕ):ℝ)+1 = (k:ℝ) := by exact_mod_cast Nat.sub_add_cancel hk₁
  rw [Nat.sub_add_cancel hk₁,he] at hh
  have hP : 0 ≤ (H*(k:ℝ)^7)^k := by positivity
  exact ⟨hP,(by linarith only [hP] : (H*(k:ℝ)^7)^k ≤ 2*(H*(k:ℝ)^7)^k+1).trans hh⟩

end StageSmall
end
end SKSharp.Energy
