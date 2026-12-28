module
public import SKUpper.Assemblies.VI.ReservedNativeUnusedThermalMaskV1
import all SKUpper.Assemblies.VI.ReservedThermalSeparatedGeometryV1
import all SKUpper.Assemblies.VI.ReservedClassSevenThermalSquaresV4

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical

namespace SKUpper.Route

theorem thermalTestFieldCanRetain_iff_stemContacts {k : ℕ}
    (G : OriginalTree k) (fresh used : Fin k × Fin k) (stem : Fin k)
    (share : pairMeet G used ≤ pairMeet G (used.1,stem)) :
    let r := pairMeet G fresh
    thermalTestFieldCanRetain G fresh used ↔
      pairMeet G used ≤ r ∨
        (pairMeet G (stem,fresh.1) ≤ r ∧ pairMeet G (stem,fresh.2) ≤ r) := by
  intro r
  by_cases elapsed : pairMeet G used ≤ r
  · exact ⟨fun _ => Or.inl elapsed,fun _ => Or.inl elapsed⟩
  · have after : r < pairMeet G used := lt_of_not_ge elapsed
    have longer : r < pairMeet G (used.1,stem) := after.trans_le share
    have transfer (j : Fin k) (h : pairMeet G (stem,j) ≤ r) :
        pairMeet G (used.1,j) = pairMeet G (stem,j) := by
      have hs : pairMeet G (j,stem) < pairMeet G (stem,used.1) := by
        rw [pairMeet_flip G j stem,pairMeet_flip G stem used.1]
        exact h.trans_lt longer
      rw [pairMeet_flip G used.1 j,pairMeet_eq_lower G hs,pairMeet_flip G j stem]
    have ne (j : Fin k) (h : pairMeet G (used.1,j) ≤ r) : used.1 ≠ j := by
      intro he
      rw [he,pairMeet_diag] at h
      exact longer.not_ge (h.trans' (pairMeet G (used.1,stem)).property.2)
    constructor
    · rintro (he | ⟨_,_,h₁,h₂⟩)
      · exact (elapsed he).elim
      · right
        constructor
        · by_contra! hs
          exact h₁.not_gt ((lt_min longer hs).trans_le (pairMeet_three_lower G used.1 stem fresh.1))
        · by_contra! hs
          exact h₂.not_gt ((lt_min longer hs).trans_le (pairMeet_three_lower G used.1 stem fresh.2))
    · rintro (he | ⟨h₁,h₂⟩)
      · exact (elapsed he).elim
      · have a := (transfer fresh.1 h₁).trans_le h₁
        have b := (transfer fresh.2 h₂).trans_le h₂
        exact Or.inr ⟨ne _ a,ne _ b,a,b⟩

theorem unusedThermalFields_iff_elapsed_or_no_sharedChild
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let G := X.history.original
    let F := if key.originalFirst then X.second else X.first
    let t := max y.val.1.2 (reservedOriginalMeetV2 key M)
    let r := pairMeet G F
    ReservedUnusedThermalFields key M ↔ t ≤ r ∨
      (pairMeet G (X.original 0,F.1) ≤ r ∧ pairMeet G (X.original 0,F.2) ≤ r) := by
  intro M X G F t r
  let O := if key.originalFirst then X.first else X.second
  obtain ⟨_,hOld,hProtected⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P y.property
  obtain ⟨_,hQ,_,_⟩ := reservedPairedPiece_namedThermalLevelsV4 P y.property
  have hP : pairMeet G (X.original 2,X.original 3) ≤ pairMeet G (X.original 2,X.original 0) :=
    hQ.trans_le hProtected
  apply (unusedThermalFields_iff_twoPairs key M).trans
  change (thermalTestFieldCanRetain G F (X.original 2,X.original 3) ∧
    thermalTestFieldCanRetain G F O) ↔ _
  have ep := thermalTestFieldCanRetain_iff_stemContacts G F (X.original 2,X.original 3) (X.original 0) hP
  have eo := thermalTestFieldCanRetain_iff_stemContacts G F O (X.original 0) hOld
  dsimp only at ep eo
  rw [ep,eo,show pairMeet G (X.original 2,X.original 3) = y.val.1.2 from hQ]
  change (_ ∧ _) ↔ max y.val.1.2 (pairMeet G O) ≤ r ∨ _
  rw [max_le_iff]
  tauto

theorem not_unusedThermalFields_iff_one_sharedChild
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied) :
    let M := P.native.source y
    let X := M.reservedSummand
    let G := X.history.original
    let F := if key.originalFirst then X.second else X.first
    let t := max y.val.1.2 (reservedOriginalMeetV2 key M)
    let r := pairMeet G F
    let c₁ := pairMeet G (X.original 0,F.1)
    let c₂ := pairMeet G (X.original 0,F.2)
    ¬ ReservedUnusedThermalFields key M ↔
      r < t ∧ ((r < c₁ ∧ c₂ = r) ∨ (r < c₂ ∧ c₁ = r)) := by
  intro M X G F t r c₁ c₂
  have base := unusedThermalFields_iff_elapsed_or_no_sharedChild P y
  dsimp only at base
  rw [base]
  change (¬ (t ≤ r ∨ (c₁ ≤ r ∧ c₂ ≤ r))) ↔ _
  rw [not_or,not_le]
  simp only [not_and_or,not_le]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    rcases h with h₁ | h₂
    · left
      refine ⟨h₁,?_⟩
      have hr : pairMeet G (F.2,F.1) < pairMeet G (F.1,X.original 0) := by
        rw [pairMeet_flip G F.2 F.1, pairMeet_flip G F.1 (X.original 0)]
        exact h₁
      exact (pairMeet_flip G (X.original 0) F.2).trans
        ((pairMeet_eq_lower G hr).trans (pairMeet_flip G F.2 F.1))
    · right
      refine ⟨h₂,?_⟩
      have hr : pairMeet G (F.1,F.2) < pairMeet G (F.2,X.original 0) := by
        rw [pairMeet_flip G F.2 (X.original 0)]
        exact h₂
      exact (pairMeet_flip G (X.original 0) F.1).trans (pairMeet_eq_lower G hr)
  · exact fun h => h.imp And.left And.left

end SKUpper.Route
