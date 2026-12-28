module
public import SKUpper.Statements.VI.ReservedClassChoiceSpanV6
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

theorem physicalSummandLaw_map_relabel_of_sameMeetsV6 {D : Trial}
    {H J : HistoryTree 4} (X : ConnectedSummand H) (Y : ConnectedSummand J)
    (e : Fin X.arity ≃ Fin Y.arity)
    (original : ∀ i, e (X.original i) = Y.original i)
    (first : (e X.first.1, e X.first.2) = Y.first)
    (second : (e X.second.1, e X.second.2) = Y.second)
    (meets : ∀ i j, pairMeet X.history.original (i, j) =
      pairMeet Y.history.original (e i, e j)) :
    (physicalSummandLaw D Y 2 3).map (reservedObservedRelabelV6 e) =
      physicalSummandLaw D X 2 3 := by
  let path {G : HistoryTree 4} (S : ConnectedSummand G) : Fin 3 → Fin S.arity := fun i =>
    if i = 0 then S.original 2 else if i = 1 then S.first.1 else S.second.1
  let mark {G : HistoryTree 4} (S : ConnectedSummand G) : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet S.history.original (S.original 2, S.original 3)
    else if i = 1 then pairMeet S.history.original S.first
    else pairMeet S.history.original S.second
  have hpath : path Y = e ∘ path X := by
    funext i
    fin_cases i <;>
      simp [path, Function.comp_apply, original, ← congrArg Prod.fst first,
        ← congrArg Prod.fst second]
  have hmark : mark Y = mark X := by
    funext i
    have h₀ := meets (X.original 2) (X.original 3)
    rw [original, original] at h₀
    have h₁ := meets X.first.1 X.first.2
    have h₂ := meets X.second.1 X.second.2
    rw [first] at h₁
    rw [second] at h₂
    fin_cases i <;> simp [mark, h₀, h₁, h₂]
  let R := physicalRow D
  have hR : AdmissibleRow R := physicalSourceRow_admissible D
  have hX : 0 < X.arity := Nat.zero_lt_of_lt (X.original 0).isLt
  obtain ⟨G, _, _, hMeetG, hLaw⟩ :=
    Marked.fixedScheduleObservedPruningV3 D.N X.arity Y.arity R hR
      Y.history.original e e.injective hX
  have hMeet (i j : Fin X.arity) : meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel X.history.original.level (X.history.original.labels i) (X.history.original.labels j) :=
    (hMeetG i j).trans (meets i j).symm
  change (observedTreeLaw R Y.history.original (path Y) (mark Y)).map
      (reservedObservedRelabelV6 e) = observedTreeLaw R X.history.original (path X) (mark X)
  rw [hpath, hmark]
  exact (hLaw 3 (path X) (mark X)).trans (Marked.observedRecordSubdivisionV3
    D.N X.arity 3 R hR G X.history.original hMeet (path X) (mark X))

def ReservedClassTermRelabelV6.ofSameMeets {D : Trial} {strict : Bool} {c : Fin 13}
    {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (spin : Fin X.arity ≃ Fin Y.arity)
    (original : ∀ i, spin (X.original i) = Y.original i)
    (first : (spin X.first.1, spin X.first.2) = Y.first)
    (second : (spin X.second.1, spin X.second.2) = Y.second)
    (meets : ∀ i j, pairMeet X.history.original (i, j) =
      pairMeet Y.history.original (spin i, spin j))
    (selected : ∀ a b p,
      (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b p = some c) ↔
      (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b p = some c)) :
    ReservedClassTermRelabelV6 D strict c X Y :=
  ⟨spin, original, first, second, meets, selected,
    physicalSummandLaw_map_relabel_of_sameMeetsV6 X Y spin original first second meets⟩

end SKUpper
