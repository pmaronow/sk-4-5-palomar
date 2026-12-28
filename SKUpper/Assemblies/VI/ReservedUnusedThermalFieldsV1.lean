module
public import SKUpper.Assemblies.VI.ReservedThermalSeparatedGeometryV1
public import SKUpper.Assemblies.VI.ReservedSelectedElapsedThermalStratumV1
public import SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
import all SKUpper.Definitions.Local.VI.ReservedThermalV3

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon

namespace SKUpper.Route

def ReservedUnusedThermalFields {D : Trial} (key : ReservedSourceKeyV2)
    (M : Marked.SourceMoves D 4) : Prop :=
  let X := M.reservedSummand
  let G := X.history.original
  let F := if key.originalFirst then X.second else X.first
  let q := pairMeet G F
  ∀ j : Fin 3, (j = 0 ∨ j = (if key.originalFirst then 1 else 2)) →
    let i := reservedSourcePath M j
    reservedSourceMark M j ≤ q ∨
      (i ≠ F.1 ∧ i ≠ F.2 ∧ pairMeet G (i,F.1) ≤ q ∧ pairMeet G (i,F.2) ≤ q)

theorem thermalDeparture_of_unusedFields
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied)
    (empty : P.retainedSides y = [])
    (h : ReservedUnusedThermalFields key (P.native.source y)) :
    P.thermalDeparture y false := by
  let M := P.native.source y
  let X := M.reservedSummand
  let F := if key.originalFirst then X.second else X.first
  let G := X.history.original
  have distinct : F.1 ≠ F.2 := (reservedPairedPiece_namedThermalLevelsV4 P y.property).2.2.1
  unfold ReservedPairedNativePieceV3.thermalDeparture
  dsimp only
  refine ⟨fun e => (Bool.false_ne_true e).elim,?_,?_⟩
  · intro j _
    exact Fin.elim0 (Fin.cast (congrArg List.length empty) j)
  · intro j hj
    have hmark := congrFun (P.marks y y.property) j
    have hpath := congrFun (P.paths y y.property) j
    change P.native.mark y j ≤ pairMeet G F ∨
      ReservedThermalLeavesSeparateV3 G F (P.native.draw y (P.native.path j))
    rw [hmark, show P.native.draw y (P.native.path j) = reservedSourcePath M j from hpath]
    rcases h j hj with elapsed | ⟨n₁,n₂,m₁,m₂⟩
    · exact Or.inl elapsed
    · exact Or.inr (reservedThermalLeavesSeparate_of_contacts G F _ distinct n₁ n₂ m₁ m₂)

theorem unusedThermalFields_of_strict_originalContact
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied)
    (contact : let X := (P.native.source y).reservedSummand
      let F := if key.originalFirst then X.second else X.first
      pairMeet X.history.original (X.original 0,F.1) < pairMeet X.history.original F) :
    ReservedUnusedThermalFields key (P.native.source y) := by
  let M := P.native.source y
  let X := M.reservedSummand
  let F := if key.originalFirst then X.second else X.first
  let O := if key.originalFirst then X.first else X.second
  let G := X.history.original
  let q := pairMeet G F
  let old : Fin 3 := if key.originalFirst then 1 else 2
  obtain ⟨_,hOld,hProtected⟩ := reservedPairedPiece_prefixOnOriginalStemV4 P y.property
  obtain ⟨_,hQ,_,_⟩ := reservedPairedPiece_namedThermalLevelsV4 P y.property
  intro j hj
  have share : reservedSourceMark M j ≤ pairMeet G (reservedSourcePath M j,X.original 0) := by
    rcases hj with rfl | hj
    · change pairMeet G (X.original 2,X.original 3) ≤ pairMeet G (X.original 2,X.original 0)
      exact hQ.trans_le hProtected
    · change j = old at hj
      subst j
      have hm : reservedSourceMark M old = pairMeet G O := by
        cases h : key.originalFirst <;> simp [h, old, O, reservedSourceMark, G, X]
      have hp : reservedSourcePath M old = O.1 := by
        cases h : key.originalFirst <;> simp [h, old, O, reservedSourcePath, X] <;> rfl
      rw [hm,hp]
      exact hOld
  by_cases elapsed : reservedSourceMark M j ≤ q
  · exact Or.inl elapsed
  · obtain ⟨n₁,n₂,h₁,h₂⟩ := thermalLeafContacts_of_strict_stem_contact G F (X.original 0)
      (reservedSourcePath M j) (reservedSourceMark M j) contact (lt_of_not_ge elapsed) share
    exact Or.inr ⟨n₁,n₂,h₁.trans_le contact.le,h₂.trans_le contact.le⟩

theorem unusedThermalFields_of_offStem_contact
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {ext : Set (Level × Level)} {A : ReservedPairedAppendsV3 D ext} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a false A key) (y : P.native.occupied)
    (off : key.meet (P.native.source y) < P.thermalLevel y) :
    ReservedUnusedThermalFields key (P.native.source y) := by
  apply unusedThermalFields_of_strict_originalContact P y
  intro X F
  by_contra! same
  change min (pairMeet X.history.original F) (pairMeet X.history.original (X.original 0,F.1)) <
    pairMeet X.history.original F at off
  rw [min_eq_left same] at off
  exact (lt_irrefl _ off)

end SKUpper.Route
