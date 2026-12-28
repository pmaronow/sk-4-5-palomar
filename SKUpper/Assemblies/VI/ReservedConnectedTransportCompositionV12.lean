module
public import SKUpper.Assemblies.VI.ReservedProtectedStrictReferenceV10
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedMasksV11

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace SKUpper

def ReservedClassTermRelabelV6.transV12 {D : Trial} {strict : Bool} {c : Fin 13}
    {H I J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand I} {Z : ConnectedSummand J}
    (R : ReservedClassTermRelabelV6 D strict c X Y)
    (S : ReservedClassTermRelabelV6 D strict c Y Z) :
    ReservedClassTermRelabelV6 D strict c X Z where
  spin := R.spin.trans S.spin
  original := fun i => (congrArg S.spin (R.original i)).trans (S.original i)
  first := (congrArg (fun x => (S.spin x.1,S.spin x.2)) R.first).trans S.first
  second := (congrArg (fun x => (S.spin x.1,S.spin x.2)) R.second).trans S.second
  meets := fun i j => (R.meets i j).trans (S.meets (R.spin i) (R.spin j))
  selected := fun a b p => (R.selected a b p).trans (S.selected a b p)
  physical := by
    have relabel : reservedObservedRelabelV6 (m := D.N) (R.spin.trans S.spin) =
        reservedObservedRelabelV6 R.spin ∘ reservedObservedRelabelV6 S.spin := rfl
    rw [relabel, ← Measure.map_map (measurable_reservedObservedRelabelV6 R.spin)
      (measurable_reservedObservedRelabelV6 S.spin), S.physical, R.physical]

theorem ReservedMoveTransportV6.trans_moveV12 {D : Trial} {k l m : ℕ}
    {H : HistoryTree k} {I : HistoryTree l} {J : HistoryTree m}
    (M : ReservedMoveTransportV6 D H I) (N : ReservedMoveTransportV6 D I J)
    (u : WithinMove H.vertices k) : (M.transV10 N).move u = N.move (M.move u) := by
  cases u <;> rfl

def ReservedConnectedMoveTransportV6.transV12 {D : Trial} {strict : Bool} {c : Fin 13}
    {A B C : ConnectedAppends D 4}
    (R : ReservedConnectedMoveTransportV6 D strict c A B)
    (S : ReservedConnectedMoveTransportV6 D strict c B C) :
    ReservedConnectedMoveTransportV6 D strict c A C where
  first := R.first.transV10 S.first
  second := by
    apply ReservedWithinMoveAEV6.of_and R.second (R.first.ae_pull S.second)
    intro u ra rb
    obtain ⟨M,hM⟩ := ra
    obtain ⟨N,hN⟩ := rb
    rw [ReservedMoveTransportV6.trans_moveV12]
    refine ⟨M.transV10 N,?_⟩
    apply ReservedWithinMoveAEV6.of_and hM (M.ae_pull hN)
    intro v p q
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact ⟨p.some.transV12 q.some⟩

end SKUpper
