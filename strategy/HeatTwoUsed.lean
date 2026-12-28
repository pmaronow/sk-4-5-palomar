module
public import HeatCubicActualChange

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

variable {S : Spine X} {T : Fin k → CompactTree X} {a b : I → X}
  {i j : I} {r s : Fin k} {p p' : Level}

structure TwoUsed (T : Fin k → CompactTree X) (a b : I → X) (i j : I) (r s : Fin k) : Prop where
  left : pairChild T (a i) (b i) = some r
  right : pairChild T (a j) (b j) = some s
  diff : r ≠ s

theorem TwoUsed.ne (h : TwoUsed T a b i j r s) : i≠j := by
  rintro rfl
  exact h.diff (Option.some.inj (h.left.symm.trans h.right))

theorem mem_two_used : r ∈ usedChildren T {i,j} a b ↔
    pairChild T (a i) (b i) = some r ∨ pairChild T (a j) (b j) = some r := by
  simp only [usedChildren,Finset.mem_filter,Finset.mem_univ,true_and,Finset.exists_mem_insert,
    Finset.mem_singleton,exists_eq_left]

theorem TwoUsed.used (h : TwoUsed T a b i j r s) : usedChildren T {i,j} a b = {r,s} := by
  ext t
  simp only [mem_two_used,h.left,h.right,Option.some.injEq,Finset.mem_insert,Finset.mem_singleton]
  exact or_congr eq_comm eq_comm

theorem TwoUsed.of_two (h : 2 ≤ (usedChildren T {i,j} a b).card) :
    ∃ r s, TwoUsed T a b i j r s := by
  have hi := Finset.one_lt_card.mp h
  obtain ⟨r,hr,s,hs,hrs⟩ := hi
  rw [mem_two_used] at hr hs
  rcases hr with h₁|h₁ <;> rcases hs with h₂|h₂
  · exact (hrs (Option.some.inj (h₁.symm.trans h₂))).elim
  · exact ⟨r,s,h₁,h₂,hrs⟩
  · exact ⟨s,r,h₂,h₁,hrs.symm⟩
  exact (hrs (Option.some.inj (h₁.symm.trans h₂))).elim

theorem TwoUsed.power (h : TwoUsed T a b i j r s) :
    ((usedChildren T {i,j} a b).powerset.filter (fun J => 2≤J.card)) = {{r,s}} := by
  rw [h.used]
  have hcard : ({r,s}:Finset (Fin k)).card=2 := by simp [h.diff]
  ext J
  rw [Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
  exact ⟨fun he => Finset.eq_of_subset_of_card_le he.1 (hcard.symm ▸ he.2),
    by rintro rfl; exact ⟨Finset.Subset.refl _,hcard.ge⟩⟩

theorem noTwoUsed (h : ¬∃ r s, TwoUsed T a b i j r s) :
    ((usedChildren T {i,j} a b).powerset.filter (fun J => 2≤J.card)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro J hJ hcard
  exact h (TwoUsed.of_two (hcard.trans (Finset.card_le_card (Finset.mem_powerset.mp hJ))))

theorem increments_all {Ω : Type*} (A : Finset I) (V U : I → Ω → ℝ) (ω : Ω) :
    incrementProduct A A V U ω = ∏ j∈A, (V j ω-U j ω) := by
  simp [incrementProduct]

theorem two_increments {Ω : Type*} (hrs : r≠s) (V U : Fin k → Ω → ℝ) (ω : Ω) :
    incrementProduct {r,s} {r,s} V U ω = (V r ω-U r ω)*(V s ω-U s ω) := by
  rw [increments_all]
  simp [hrs]

end
end SKSharp.Heat.Cubic
