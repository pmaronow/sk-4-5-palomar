module
public import Mathlib

@[expose] public section

open Finset
open scoped Classical
namespace SKSharp
noncomputable section

variable {J : Type*} [Fintype J]

def flipSign (i : J) (s : J → Bool) (j : J) := if j = i then !s j else s j

omit [Fintype J] in
theorem flip_twice (i : J) (s : J → Bool) : flipSign i (flipSign i s) = s := by
  funext j
  by_cases h : j = i <;> simp [flipSign,h]

theorem goodEdge (good : (J → Bool) → J → Prop)
    (majority : ∀ s, Fintype.card J < 2 * (univ.filter (good s)).card) :
    ∃ s i, good s i ∧ good (flipSign i s) i := by
  let c (s : J → Bool) (i : J) : ℕ := if good s i then 1 else 0
  have ht : (∑ s : J → Bool, Fintype.card J) < ∑ s : J → Bool, 2 * ∑ i, c s i := by
    refine sum_lt_sum_of_nonempty univ_nonempty (fun s _ => ?_)
    simpa only [card_filter,c] using majority s
  have he (i : J) : (∑ s : J → Bool, c (flipSign i s) i) = ∑ s : J → Bool, c s i := by
    let e : (J → Bool) ≃ (J → Bool) :=
      ⟨flipSign i, flipSign i, flip_twice i, flip_twice i⟩
    exact e.sum_comp (fun s => c s i)
  by_contra! bad
  have hu (i : J) (s : J → Bool) : c s i + c (flipSign i s) i ≤ 1 := by
    by_cases h : good s i
    · simp [c,h,bad s i h]
    · simp [c,h]
      split <;> decide
  have hb : (∑ i : J, ∑ s : J → Bool, (c s i + c (flipSign i s) i)) ≤
      ∑ i : J, ∑ _s : J → Bool, (1:ℕ) := sum_le_sum (fun i _ => sum_le_sum (fun s _ => hu i s))
  simp_rw [sum_add_distrib,he,← two_mul] at hb
  rw [sum_comm, sum_comm (s := (univ : Finset J)) (t := (univ : Finset (J → Bool)))] at hb
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at hb
  rw [← mul_sum] at ht
  simp only [sum_const,card_univ,smul_eq_mul] at ht
  exact ht.not_ge hb

end
end SKSharp
