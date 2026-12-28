module
public import SX.Expand.Statements.StrictLinear
public import KCompactWindowSupport
public import KScalarSpineFubini
public import KSitesLinearCell

namespace SKSharp.Expand.Proofs

public theorem StrictOffLift : SKSharp.expStrictOffLiftStatement := by
  intro D ht m Q j x chart i G c hcharge
  dsimp only
  let T : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) :=
    SKSharp.jointTree x
  let w := SKSharp.Heat.CompactWeights.ofFree D.s (SKUpper.freeMeasure D)
  have hlabels : T.labels = (SKSharp.Heat.MarkedNames.active ∅).val := by
    simpa only [SKSharp.Heat.Sites.emptyNames] using chart.names
  have hmarked (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)))
      (hU : T.InsertionSupport ∅ (SKSharp.Heat.MarkedNames.marks i) U) :
      U.labels = (SKSharp.Heat.MarkedNames.active {i}).val := by
    exact SKSharp.Heat.Sites.markedTree_insert_labels T U hlabels hU.2.2.1
  let gate (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :=
    SKSharp.Heat.clockGateProduct (SKSharp.Heat.hardClockGate x.2)
      [(SKSharp.Heat.MarkedNames.mark i false, SKSharp.Heat.MarkedNames.mark i true, false)] U
  let factor (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :=
    SKSharp.Heat.Sites.scalarFactor Q D.profile.val
      (SKSharp.Heat.Sites.pair (none, false) (none, true)) {i} U
  let fone (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :=
    gate U * (SKSharp.Heat.Sites.observedCharge D ht (fun _ => 1) i U * factor U)
  let fshift (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :=
    gate U * (SKSharp.Heat.Sites.observedCharge D ht (fun z => G z - c) i U * factor U)
  let fG (U : SKSharp.Heat.CompactTree (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) :=
    gate U * (SKSharp.Heat.Sites.observedCharge D ht G i U * factor U)
  have hRunOne : T.run w 0 (SKSharp.Heat.MarkedNames.marks i) fone =
      T.run w 0 (SKSharp.Heat.MarkedNames.marks i) (fun _ => 0) := by
    apply T.run_congr_support w ∅ MeasureTheory.measure_empty 0
      (SKSharp.Heat.MarkedNames.marks i) chart.ordered
    intro U hU
    have h := (hcharge U hU.1 (hmarked U hU)).1
    dsimp [fone, gate, factor]
    rw [h]
    ring
  have hZeroRun : T.run w 0 (SKSharp.Heat.MarkedNames.marks i) (fun _ => 0) = 0 := by
    have hfun : (fun _ : SKSharp.Heat.CompactTree
        (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) => 0) =
        (fun _ => 0 * (1 : ℝ)) := by
      funext U
      exact (zero_mul 1).symm
    rw [hfun, T.run_mulConst w 0 (SKSharp.Heat.MarkedNames.marks i) (fun _ => 1) 0]
    exact zero_mul _
  have hRunShift : T.run w 0 (SKSharp.Heat.MarkedNames.marks i) fshift =
      T.run w 0 (SKSharp.Heat.MarkedNames.marks i) fG := by
    apply T.run_congr_support w ∅ MeasureTheory.measure_empty 0
      (SKSharp.Heat.MarkedNames.marks i) chart.ordered
    intro U hU
    have h := (hcharge U hU.1 (hmarked U hU)).2
    dsimp [fshift, fG, gate, factor]
    rw [h]
  constructor
  · exact hRunOne.trans hZeroRun
  · exact hRunShift

end SKSharp.Expand.Proofs
