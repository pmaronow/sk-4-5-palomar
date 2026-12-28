module
public import RowBound

@[expose] public section

namespace SKSharp.Cavity
noncomputable section

open Finset
open scoped Nat

namespace PairFlow

theorem expansion_pool (D : PairFlow) (K : Labels) (k : ℕ) (hk : k+1 ≤ K.card) (b : ℝ) (r : ℕ → ℝ)
    (hb : ∀ A : Labels, A ⊆ K → A.card = k+1 → ∀ x ∈ I, |D.B A x| ≤ b)
    (hr : ∀ S V : Labels, S ∪ V ⊆ K → Disjoint S V → S.card + V.card = k+1 →
      ∀ x ∈ I, |D.C S V x| ≤ r S.card) :
    |D.B ∅ 1 - ∑ j ∈ range (k+1), D.coeff K j 1 / (j ! : ℝ)| ≤
      b / (k ! : ℝ) + ∑ j ∈ range (k+1), r j / ((k-j)! : ℝ) / (j ! : ℝ) := by
  refine oneRow k (fun n hn => D.taylor_identity K n (by omega))
    (D.db.smooth (disjoint_empty_left _) (k+1) |>.of_le (by simp))
    (fun j _ => (D.coeff_smooth K j (k-j+1)).of_le (by simp)) ?_ ?_
  · intro x hx
    obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq hk
    have h := D.db.jet (disjoint_empty_left A) hx
    rw [hcard] at h
    rw [derivOn,h]
    exact hb A hA hcard x hx
  · intro j hj x hx
    rw [D.coeff_jet K _ _ hx]
    apply abs_poolAverage_le K (by omega)
    intro S hS
    obtain ⟨hSK,hs⟩ := mem_powersetCard.mp hS
    have hcard : k-j+1 ≤ (K \ S).card := by rw [card_sdiff_of_subset hSK, hs]; omega
    obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq hcard
    have hd : Disjoint S V := Disjoint.mono_right hv disjoint_sdiff
    have h := (D.dc S).jet hd hx
    rw [hvc] at h
    unfold derivOn
    rw [h, ← hs]
    exact hr S V (union_subset hSK (hv.trans sdiff_subset)) hd (by omega) x hx

end PairFlow

namespace Marked

open Signed

variable {T : Type} (D : Marked T)

theorem expansion_pool (P : Labels) (k : ℕ) (hk : k+1 ≤ P.card) (b : ℝ) (r : ℕ → ℝ)
    (hb : ∀ A : Labels, A ⊆ P → A.card = k+1 → ∀ x ∈ I, |D.B A x| ≤ b)
    (hr : ∀ S V : Labels, S ∪ V ⊆ P → Disjoint S V → S.card + V.card = k+1 →
      ∀ x ∈ I, |D.C S V x| ≤ r S.card) :
    |D.W true ∅ ∅ D.base 1 - ∑ j ∈ range (k+1),
         poolAverage P j (fun S => D.K.apply S D.base
          (fun t => cumulant (D.m t) S * D.W false S ∅ t 1)) / (j ! : ℝ)| ≤
      b / (k ! : ℝ) + ∑ j ∈ range (k+1), r j / ((k-j)! : ℝ) / (j ! : ℝ) := by
  simpa only [PairFlow.coeff, flow, B, C, Kernel.apply_empty, union_empty] using
    D.flow.expansion_pool P k hk b r hb hr

end Marked
end
end SKSharp.Cavity
