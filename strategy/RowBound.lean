module
public import RowTransfer

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Signed Finset
open scoped Nat

variable {X : Type} {a : ℕ → ℝ} {n : ℕ} {w : ℝ}

theorem factorial_budget (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    b / (k ! : ℝ) + ∑ j ∈ range (k+1), b / ((k-j)! : ℝ) / (j ! : ℝ) ≤
      (k+2 : ℝ) * b := by
  have h (i : ℕ) : (1:ℝ) ≤ (i ! : ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hsum : (∑ j ∈ range (k+1), b / ((k-j)! : ℝ) / (j ! : ℝ)) ≤
      (range (k+1)).card • b :=
    sum_le_card_nsmul _ _ _ (fun i _ =>
      (div_le_self (by positivity) (h i)).trans (div_le_self hb (h _)))
  apply (add_le_add (div_le_self hb (h k)) hsum).trans
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by ring)

theorem Marked.grid_expansion (D : Marked (Tree X n))
    (grid : Grid a n w) (live : Live n D.base)
    {pair : ℕ → List X} (hpair : ∀ i, (pair i).length = 2)
    (hK : D.K = Kernel.ofChoices a n w pair)
    (P : Labels) (k : ℕ) (hk : k+1 ≤ P.card)
    {R b : ℝ} (hr : 3 * (leaves n D.base + 2 * (k+1:ℝ)) ≤ R)
    (hb : 0 ≤ b) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hm : ∀ A : Labels, A.card = k+1 → ∀ t, Reach n (tags pair A) D.base t →
      ∀ u V, V ⊆ A → |D.m t u V| ≤ 1)
    (hw : ∀ A : Labels, A.card = k+1 → ∀ t, Reach n (tags pair A) D.base t →
      ∀ u V, V ⊆ A → ∀ x ∈ I,
        |D.W u A V t x| ≤ b * (charge f n t + gridIntegral a f n w)) :
    |D.W true ∅ ∅ D.base 1 - ∑ j ∈ range (k+1),
        poolAverage P j (fun S => D.K.apply S D.base
          (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      (k+2:ℝ) * ((2^((k+2)^2) * b) * (R^(2*(k+1)) *
        (charge f n D.base + gridIntegral a f n w))) := by
  have hr0 : 0 ≤ R := le_trans (by positivity) hr
  have hi := gridIntegral_nonneg f grid hf
  have hc := charge_nonneg f hf live
  let c : ℝ := 2^((k+2)^2)
  let M := c * b * (R^(2*(k+1)) * (charge f n D.base + gridIntegral a f n w))
  have hc' : 1 ≤ c := one_le_pow₀ (by norm_num)
  have hM : 0 ≤ M := by unfold M c; positivity
  have hbound (A : Labels) (ha : A.card = k+1)
      (G : Tree X n → ℝ) (hG : ∀ t, Reach n (tags pair A) D.base t →
        |G t| ≤ c * b * (charge f n t + gridIntegral a f n w)) :
      |D.K.apply A D.base G| ≤ M := by
    rw [hK,apply_choices]
    have he : (tags pair A).length = 2 * (k+1) := by rw [tags_len hpair,ha]
    have hr' : 3 * (leaves n D.base + ((tags pair A).length:ℝ)) ≤ R := by
      rw [he]; push_cast; exact hr
    have h := Grid.many_charge f grid hf live hr' (mul_nonneg (zero_le_one.trans hc') hb) hG
    rw [he] at h
    exact h
  refine (D.expansion P k hk M (fun _ => M) ?_ ?_).trans (factorial_budget k hM)
  · intro A ha x hx
    refine hbound A ha _ (fun t ht => (hw A ha t ht true A (Subset.refl A) x hx).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb hc')
      (add_nonneg (charge_nonneg f hf (ht.live live)) hi)
  · intro S V hd hcard x hx
    have ha : (S ∪ V).card = k+1 := (card_union_of_disjoint hd).trans hcard
    unfold C
    refine hbound (S ∪ V) ha _ fun t ht => ?_
    have ho := hm _ ha t ht
    have hct := abs_cumulant_le (D.m t) zero_le_one (A := S)
      (fun U hu => ho true U (hu.trans subset_union_left))
      (fun U hu => ho false U (hu.trans subset_union_left))
    have hcs : |cumulant (D.m t) S| ≤ c := by
      rw [one_mul] at hct
      exact hct.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2))
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hcs (hw _ ha t ht false V subset_union_right x hx)
      (abs_nonneg _) (zero_le_one.trans hc')

end
end SKSharp.Cavity
