module
public import SKUpper.Assemblies.VI.ReservedClassChoiceTransportV6
public import SKUpper.Marked.MarkedPromotionLaw
public import SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Subdivision

def nativePromotion_moveTransportV6 (D : Trial) {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1) :
    ReservedMoveTransportV6 D (nativePromotion H a lo hi).after H where
  name := Equiv.refl _
  rank := dropRankChoiceV6 a.1
  measurableRank := measurable_dropRankChoiceV6 a.1
  rankLaw := addressRankMeasure_dropSubdivisionV6 D H.skeleton a.1 a.2 lo hi
  levels := (ae_choiceAddressLevel_dropSubdivisionV6 D H.skeleton a.1 a.2 lo hi).mono fun _ h => h.symm

def nativePromotedClassSummandV6 {H : HistoryTree 4} (X : ConnectedSummand H)
    (a : TreeAddress X.history.vertices)
    (lo : X.history.skeleton.level (X.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < X.history.skeleton.level a.1) : ConnectedSummand H :=
  { X with history := (nativePromotion X.history a lo hi).after }

theorem nativePromotion_pairMeetV6 {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet (nativePromotion H a lo hi).after.original (i,j) := by
  let P := nativePromotion H a lo hi
  let K := P.keep
  have levels {l : Fin k} : K.point (H.skeleton.terminal l,1) = (P.after.skeleton.terminal l,1) := by
    have spin : K.spin l = l := P.spin l
    have hkeep := K.keep_vertex (H.skeleton.terminal l)
    rw [H.skeleton.ends, K.terminals, spin, P.after.skeleton.ends] at hkeep
    exact hkeep
  have before := sameOriginalTerminal_of_contraction H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j
  have after := sameOriginalTerminal_of_contraction P.after.vertices k P.after.skeleton P.after.original
    ⟨P.after.contraction⟩ i j
  have legal (l : Fin k) : legalAddress H.skeleton (H.skeleton.terminal l, 1) :=
    Or.inl (H.skeleton.ends l).symm
  have h := K.ancestry (H.skeleton.terminal i, 1) (H.skeleton.terminal j, 1) (legal i) (legal j)
  rw [levels, levels] at h
  exact before.trans (h.symm.trans after.symm)

def nativePromotion_classTermRelabelV6 (D : Trial) (glue : RowPathCompositionStatement)
    (row : AdmissibleRow (physicalRow D)) {H : HistoryTree 4} (X : ConnectedSummand H)
    (a : TreeAddress X.history.vertices)
    (lo : X.history.skeleton.level (X.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < X.history.skeleton.level a.1) (strict : Bool) (c : Fin 13)
    (selected : let Y := nativePromotedClassSummandV6 X a lo hi
      ∀ l r p, (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
        l r p = some c) ↔
        (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second)
          l r p = some c)) :
    ReservedClassTermRelabelV6 D strict c X (nativePromotedClassSummandV6 X a lo hi) where
  spin := Equiv.refl _
  original := fun _ => rfl
  first := rfl
  second := rfl
  meets := nativePromotion_pairMeetV6 X.history a lo hi
  selected := selected
  physical := by
    let P := nativePromotion X.history a lo hi
    let path : Fin 3 → Fin X.arity :=
      fun i => if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
    let marks (G : OriginalTree X.arity) : Fin 3 → Level :=
      fun i => if i = 0 then pairMeet G (X.original 2,X.original 3)
        else if i = 1 then pairMeet G X.first else pairMeet G X.second
    have same : marks P.after.original = marks X.history.original := by
      funext i
      unfold marks
      have meets := nativePromotion_pairMeetV6 X.history a lo hi
      split <;> try split
      all_goals exact (meets _ _).symm
    have donor := nativePromotion_observations X.history a lo hi glue D.N 3 (physicalRow D) row
      path (marks X.history.original)
    have pathEq : P.keep.spin ∘ path = path := funext fun i => P.spin (path i)
    rw [pathEq] at donor
    change (observedTreeLaw (physicalRow D) P.after.original path (marks P.after.original)).map
      (reservedObservedRelabelV6 (Equiv.refl _)) =
        observedTreeLaw (physicalRow D) X.history.original path (marks X.history.original)
    rw [same]
    convert donor using 1
    rw [show P.keep.spin = id from funext P.spin]
    rfl

theorem nativePromotion_classTerm_eqV6 (D : Trial) (glue : RowPathCompositionStatement)
    (physicalRowLaw : AdmissibleRow (physicalRow D)) (clock : VarianceClockGeometry D)
    (scalarRowLaw : AdmissibleRow (responseScalarRow D)) (matchLaw : MatchLabelledAncestorLevelsStatement)
    {H : HistoryTree 4} (X : ConnectedSummand H) (a : TreeAddress X.history.vertices)
    (lo : X.history.skeleton.level (X.history.skeleton.parent a.1) < a.2)
    (hi : a.2 < X.history.skeleton.level a.1) (q : Level) (strict : Bool) (c : Fin 13)
    (selected : let Y := nativePromotedClassSummandV6 X a lo hi
      ∀ l r p, (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
        l r p = some c) ↔
        (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second)
          l r p = some c)) :
    reservedClassTermValueV6 D q strict c X = reservedClassTermValueV6 D q strict c
      (nativePromotedClassSummandV6 X a lo hi) :=
  (nativePromotion_classTermRelabelV6 D glue physicalRowLaw X a lo hi strict c selected).value_eq
    clock scalarRowLaw matchLaw q

end SKUpper.Subdivision
