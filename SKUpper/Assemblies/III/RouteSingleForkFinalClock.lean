module
public import SKUpper.Assemblies.III.RouteSingleForkClockCells
public import SKUpper.Assemblies.III.RouteProjectedSpinLaw
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.RouteSingleForkClockCells
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open Marked.NativeSchedule
open private firstClockCell firstFiberAt firstFiberAt_eq
  mem_clockCell_iff firstOutput_clock secondValid_of_occupied
  from SKUpper.Assemblies.III.RouteSingleForkClockCells

variable {D : Trial} {choices : SourceChoices D}
  (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (w v : ℝ × ℝ)

def singleForkFinalFiberAt (q : SingleForkExterior) : J.secondFiber :=
  if hq : q ∈ singleForkScheduledClockCell J w v then hq.choose else J.secondCell.ref

theorem singleForkFinalFiberAt_flatten {q : SingleForkExterior}
    (hq : q ∈ singleForkScheduledClockCell J w v) :
    J.flatten (singleForkFinalFiberAt J w v q) = ((q,w),v) := by
  rw [singleForkFinalFiberAt,dite_eq_left hq]
  exact hq.choose_spec

private theorem finalFiberAt_input {q : SingleForkExterior}
    (hq : q ∈ singleForkScheduledClockCell J w v) :
    (singleForkFinalFiberAt J w v q).val = (firstFiberAt J w q,v) := by
  have h := singleForkFinalFiberAt_flatten J w v hq
  apply Prod.ext
  · apply Subtype.ext
    exact (congrArg Prod.fst h).trans
      (firstFiberAt_eq J w ((mem_clockCell_iff J w v q).mp hq).1).symm
  · change (J.flatten (singleForkFinalFiberAt J w v q)).2 = v
    exact congrArg Prod.snd h

theorem singleForkFinalVertex_clock (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (i : Fin (J.secondCell.output.ref.vertices+1)) :
    SingleForkClockLevelOn (singleForkScheduledClockCell J w v)
      (fun q => (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level i) := by
  obtain ⟨j,hj⟩ := canonicalMoveCell_output_levels g J.second (secondValid_of_occupied J nonempty) i
  have sub : singleForkScheduledClockCell J w v ⊆ firstClockCell J w :=
    fun q hq => ((mem_clockCell_iff J w v q).mp hq).1
  have eq (q : SingleForkExterior) (hq : q ∈ singleForkScheduledClockCell J w v) :
      (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level i =
        J.right.landmarks D J.firstCell.output (firstFiberAt J w q,v) j := by
    exact (hj _).trans (congrArg (fun x => J.right.landmarks D J.firstCell.output x j)
      (finalFiberAt_input J w v hq))
  rcases singleForkSlot_landmarks_clock J.firstCell.output (firstFiberAt J w) J.right v
    (singleForkScheduledClockCell J w v) (fun i => (firstOutput_clock g J nonempty w i).mono sub)
    j with hvar | ⟨b,hb⟩
  · exact Or.inl fun q hq => (eq q hq).trans (hvar hq)
  · exact Or.inr ⟨b,fun q hq => (eq q hq).trans (hb hq)⟩

def singleForkChartRoles : Fin 6 → Fin J.secondCell.template.arity :=
  let U := J.firstCell.template
  let V := J.secondCell.template
  ![V.keep.spin (U.keep.spin 0), V.keep.spin (U.keep.spin 1),
    V.keep.spin U.first, V.keep.spin U.second,V.first,V.second]

theorem singleForkFinalMeet_clock (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (a b : Fin 6) :
    SingleForkClockLevelOn (singleForkScheduledClockCell J w v)
      (fun q => pairMeet (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).original
        (singleForkChartRoles J a,singleForkChartRoles J b)) := by
  let H := J.secondCell.template.after
  let ab := (singleForkChartRoles J a,singleForkChartRoles J b)
  let i := H.testedVertex ab
  have h := singleForkFinalVertex_clock J w v g nonempty i
  have he (q : SingleForkExterior) :
      (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level i =
        pairMeet (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).original ab := by
    let p := singleForkFinalFiberAt J w v q
    have ht := testedVertex_level H ab
    change J.secondCell.relevel p (H.skeleton.level i) =
      J.secondCell.relevel p (pairMeet H.original ab)
    exact congrArg (J.secondCell.relevel p) ht
  rcases h with hvar | ⟨b,hb⟩
  · exact Or.inl fun q hq => (he q).symm.trans (hvar hq)
  · exact Or.inr ⟨b,fun q hq => (he q).symm.trans (hb hq)⟩

theorem singleForkFinalVertex_comparison (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    (i j : Fin (J.secondCell.output.ref.vertices+1))
    {a b : SingleForkExterior} (_ha : a ∈ singleForkScheduledClockCell J w v)
    (_hb : b ∈ singleForkScheduledClockCell J w v) :
    let A := J.secondCell.output.history (singleForkFinalFiberAt J w v a)
    let B := J.secondCell.output.history (singleForkFinalFiberAt J w v b)
    A.skeleton.level i ≤ A.skeleton.level j ↔ B.skeleton.level i ≤ B.skeleton.level j := by
  let p := singleForkFinalFiberAt J w v a
  let q := singleForkFinalFiberAt J w v b
  have hp := p.property
  have hq := q.property
  obtain ⟨l,hl⟩ := canonicalMoveCell_output_levels g J.second (secondValid_of_occupied J nonempty) i
  obtain ⟨m,hm⟩ := canonicalMoveCell_output_levels g J.second (secondValid_of_occupied J nonempty) j
  change (J.secondCell.output.history p).skeleton.level i ≤ (J.secondCell.output.history p).skeleton.level j ↔
    (J.secondCell.output.history q).skeleton.level i ≤ (J.secondCell.output.history q).skeleton.level j
  rw [hl p,hm p,hl q,hm q]
  exact sameDecision _ _ (congrArg (fun k : MovePattern J.firstCell.output.ref.vertices => k.2 l m)
    (hp.trans hq.symm))

def singleForkFinalSummand (p : J.secondFiber) :
    ConnectedSummand (singleForkFamily.history p.val.1.val.1) :=
  let U := J.firstCell.append p.val.1
  let V := J.secondCell.append p
  ⟨V.arity,V.after,V.keep.spin ∘ U.keep.spin,
    (V.keep.spin U.first,V.keep.spin U.second),(V.first,V.second)⟩

def singleForkFinalPhysicalReadout (q : SingleForkExterior) : ℝ :=
  physicalSourceMoment D (singleForkFinalSummand J (singleForkFinalFiberAt J w v q)) 0 1 (fun _ => 1)

theorem singleForkFinalPhysicalReadout_constant {a b : SingleForkExterior}
    (h : ∀ i j : Fin 4,
      pairMeet (J.secondCell.output.history (singleForkFinalFiberAt J w v a)).original
        (singleForkChartRoles J (Fin.natAdd 2 i),singleForkChartRoles J (Fin.natAdd 2 j)) =
      pairMeet (J.secondCell.output.history (singleForkFinalFiberAt J w v b)).original
        (singleForkChartRoles J (Fin.natAdd 2 i),singleForkChartRoles J (Fin.natAdd 2 j))) :
    singleForkFinalPhysicalReadout J w v a = singleForkFinalPhysicalReadout J w v b := by
  let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
  let Y := singleForkFinalSummand J (singleForkFinalFiberAt J w v b)
  have ex (i : Fin 4) :
      testedTerminalLabels X i = singleForkChartRoles J (Fin.natAdd 2 i) := by fin_cases i <;> rfl
  have ey (i : Fin 4) :
      testedTerminalLabels Y i = singleForkChartRoles J (Fin.natAdd 2 i) := by fin_cases i <;> rfl
  apply physicalSourceMoment_eq_of_projected_meets X Y
  · intro i j
    rw [ex i,ex j,ey i,ey j]
  · intro i j
    rw [ex i,ex j,ey i,ey j]
    exact h i j

end SKUpper.Route
