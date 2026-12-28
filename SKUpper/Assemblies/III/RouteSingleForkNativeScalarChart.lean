module
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarReadout
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarRoster
public import SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ProbabilityTheory

namespace SKUpper.Route
open Marked Marked.NativeSchedule NativeCut
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut

variable {D : Trial} {choices : SourceChoices D}
variable (J : Marked.NativeSchedule.RowIndex choices singleForkFamily) (w v : ℝ × ℝ)

theorem singleForkChartClock_levelEq (a b : SingleForkExterior) (i j : ℕ) :
    singleForkChartClock J w v a i = singleForkChartClock J w v a j ↔
      singleForkChartClock J w v b i = singleForkChartClock J w v b j := by
  let A := J.secondCell.relevel (singleForkFinalFiberAt J w v a)
  let B := J.secondCell.relevel (singleForkFinalFiberAt J w v b)
  let L := (singleForkChartTree J).level
  change A (L i) = A (L j) ↔ B (L i) = B (L j)
  exact A.injective.eq_iff.trans B.injective.eq_iff.symm

theorem singleForkChartScalarChild_meanTransport
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : AllGeometry choices) (nonempty : J.occupied.Nonempty)
    {a q r : SingleForkExterior} (ha : a ∈ singleForkScheduledClockCell J w v)
    (hq : q ∈ singleForkScheduledClockCell J w v) (hr : r ∈ singleForkScheduledClockCell J w v)
    (hqr : q.val ≤ r.val)
    {d : ℕ} (C : NativeCut d (singleForkChartTree J).depth) (U : FiniteTerminalGenealogy d)
    (h : (singleForkChartTree J).tree = C.plug U)
    (hClock : ∀ z ∈ singleForkScheduledClockCell J w v, singleForkChartClock J w v z d = z.val)
    (B : ChildBlock (singleForkChartClock J w v a) U) (marks : List (SpinAddress U))
    (x : RowEntrance 1) :
    let R := responseScalarRow D
    childScalarMean R (singleForkChartScalarClock J w v q) marks x B =
      ∫ y, childScalarMean R (singleForkChartScalarClock J w v r) marks y B
        ∂rowFieldEndpointV3 R (varianceMap D q.val) (varianceMap D r.val) x := by
  intro R
  let c := singleForkChartClock J w v
  let L := singleForkChartScalarClock J w v
  let X (z : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v z)
  let T := singleForkChartTree J
  let e := observedLabels T C U h
  let root (i : SpinAddress B.tree) := e.symm (C.suffixLeaf U (B.child.label i))
  have actual (z : SingleForkExterior) (i j : SpinAddress B.tree) :
      pairMeet (X z).history.original (root i,root j) = meetLevel (c z) i j := by
    let G := (X z).history.original
    have hG := originalTree_eq_cut G C U h
    change pairMeet G (root i,root j) = _
    rw [hG,pairMeet]
    change meetLevel (c z) (e (root i)) (e (root j)) = _
    simp only [root,Equiv.apply_symm_apply,meetLevel,C.suffixLeaf_commonDepth,B.child.contactDepth_eq]
  have aSide (i j : SpinAddress B.tree) : pairMeet (X a).history.original (root i,root j) ≠ a.val := by
    rw [actual a i j,← hClock a ha]
    exact (B.child.meet_gt (X a).history.original.schedule.1 (X a).history.original.schedule.2.1
      ((hClock a ha).symm ▸ a.property.2) i j).ne'
  have fixed : ForkTimesFixed (L q) (L r) B.tree := ForkTimesFixed.of_meets B.tree fun i j => by
    have qfixed := singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hq (root i) (root j) (aSide i j)
    have rfixed := singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hr (root i) (root j) (aSide i j)
    rw [actual a,actual q] at qfixed
    rw [actual a,actual r] at rfixed
    exact congrArg (varianceMap D) (qfixed.symm.trans rfixed)
  have hDepth (z : SingleForkExterior) (hz : z ∈ singleForkScheduledClockCell J w v) :
      L z B.depth = varianceMap D z.val := by
    have eq := (singleForkChartClock_levelEq J w v a z B.depth d).mp B.child.depth_eq
    exact congrArg (varianceMap D) (eq.trans (hClock z hz))
  have mono := clock.2.2.2.2.1.monotone
  have ends (z : SingleForkExterior) : L z 0 = 1 :=
    (congrArg (varianceMap D) (X z).history.original.schedule.2.1).trans clock.2.2.2.2.2.2.1
  have anti (z : SingleForkExterior) : Antitone (L z) := mono.comp_antitone (X z).history.original.schedule.1
  have hle : L q B.depth ≤ L r B.depth := by rw [hDepth q hq,hDepth r hr]; exact mono hqr
  have trans := childScalarMean_transport R (responseScalarRow_admissibleV5 D clock mass) (L q) (L r)
    (ends q) (ends r) (anti q) (anti r) marks B fixed hle x
  rw [hDepth q hq,hDepth r hr] at trans
  exact trans

end SKUpper.Route
