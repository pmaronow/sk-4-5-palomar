module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

private theorem cumulant_odd_zero (m₀ : SKSharp.Cavity.ScalarMoment)
    (hz : ∀ (b : Bool) (J : SKSharp.Cavity.Labels), Odd J.card → m₀ b J = 0) :
    ∀ J : SKSharp.Cavity.Labels, Odd J.card → SKSharp.Cavity.cumulant m₀ J = 0 := by
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro hJ
    rw [SKSharp.Cavity.cumulant_eq, hz true J hJ, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro S hS
    have hSsub : S ⊆ J := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hlt : S ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, (Finset.mem_erase.mp hS).1⟩
    rcases Nat.even_or_odd S.card with hSe | hSo
    · have hcard := Finset.card_sdiff_add_card_eq_card hSsub
      have hodd : Odd (J \ S).card := by
        rw [Nat.odd_iff] at hJ ⊢
        rw [Nat.even_iff] at hSe
        omega
      rw [hz false _ hodd, mul_zero]
    · rw [ih S hlt hSo, zero_mul]

private theorem cumulant_bound_of_odd (m : SKSharp.Cavity.ScalarMoment)
    (A : SKSharp.Cavity.Labels) (hA : A.card = 3) (ε : ℝ) (hε : 0 ≤ ε)
    (hm : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), S ⊆ A → |m b S| ≤ 1)
    (hodd : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), S ⊆ A → Odd S.card → |m b S| ≤ ε) :
    |SKSharp.Cavity.cumulant m A| ≤ SKSharp.Cavity.cumulantMoveCap 3 * ε := by
  let m₀ : SKSharp.Cavity.ScalarMoment := fun b S => if S.card % 2 = 1 then 0 else m b S
  have e_odd : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), S.card % 2 = 1 → m₀ b S = 0 := by
    intro b S h
    show (if S.card % 2 = 1 then (0:ℝ) else m b S) = 0
    simp [h]
  have e_even : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), ¬ S.card % 2 = 1 → m₀ b S = m b S := by
    intro b S h
    show (if S.card % 2 = 1 then (0:ℝ) else m b S) = m b S
    simp [h]
  have hz : ∀ (b : Bool) (J : SKSharp.Cavity.Labels), Odd J.card → m₀ b J = 0 :=
    fun b J hJ => e_odd b J (Nat.odd_iff.mp hJ)
  have hd : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), S ⊆ A → |m₀ b S - m b S| ≤ ε := by
    intro b S hS
    by_cases h : S.card % 2 = 1
    · rw [e_odd b S h, zero_sub, abs_neg]
      exact hodd b S hS (Nat.odd_iff.mpr h)
    · rw [e_even b S h, sub_self, abs_zero]
      exact hε
  have hm0 : ∀ (b : Bool) (S : SKSharp.Cavity.Labels), S ⊆ A → |m₀ b S| ≤ 1 := by
    intro b S hS
    by_cases h : S.card % 2 = 1
    · rw [e_odd b S h, abs_zero]
      exact zero_le_one
    · rw [e_even b S h]
      exact hm b S hS
  have key := SKSharp.Cavity.cumulant_move_le m m₀ A hε hm hm0 hd
  have h0 : SKSharp.Cavity.cumulant m₀ A = 0 :=
    cumulant_odd_zero m₀ hz A (by rw [hA]; exact ⟨1, rfl⟩)
  rw [h0, zero_sub, abs_neg, hA] at key
  exact key

private theorem cubeObserved_abs : ∀ w, |SKSharp.EL.cubeObserved w| ≤ 1 := by
  intro w
  unfold SKSharp.EL.cubeObserved
  exact (SKSharp.Heat.Sites.pair_abs _ _ w).le

public theorem CubicCumulant : SKSharp.EL.CubicCumulantStatement := by
  unfold SKSharp.EL.CubicCumulantStatement
  intro s A U hA ε hε hodd
  exact cumulant_bound_of_odd
    (fun b V => s.Q.m s.D.profile.val SKSharp.EL.cubeObserved b V U) A hA ε hε
    (fun b S _ => s.Q.abs_m s.D.profile.val SKSharp.EL.cubeObserved le_rfl cubeObserved_abs b S U)
    hodd

end SKSharp.EarlyLong.Proofs
