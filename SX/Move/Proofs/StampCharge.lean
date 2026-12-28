module
public import SX.Move.Statements.Stamps
public import KSitesLinearTests
public import HeatTrialExpansion
public import HeatCompactClip
public import KCompactWindowMeasure

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Scalar

public theorem StampCharge : SKSharp.MoveStampChargeStatement := by
  unfold SKSharp.MoveStampChargeStatement
  intro D ht hc O _ a b second G
  have hφ : Continuous (varianceMap D) := (CompactRow.trialVarianceClock_properties D hc).1
  have hshape : ∀ S : CompactShape (Name O), Continuous (fun p : CompactShape.clocks S =>
      SKSharp.moveStampCharge D ht hc a b second G (CompactShape.realize S p)) := by
    intro S
    cases second
    · have h := (continuous_scalarLinearTest_shape D hc ht G a b 0 S).comp
        ((continuous_const : Continuous fun _ : CompactShape.clocks S => imageProfile D).prodMk
          (CompactShape.continuous_mapClocks hφ S))
      refine h.congr fun p => ?_
      simp only [Function.comp_apply, SKSharp.moveStampCharge, realize_mapClocks_retime,
        Bool.false_eq_true, ↓reduceIte]
    · have h := (continuous_scalarLinearDerivativeTest_shape D hc ht G a b 0 1 S).comp
        ((continuous_const : Continuous fun _ : CompactShape.clocks S => imageProfile D).prodMk
          (CompactShape.continuous_mapClocks hφ S))
      refine h.congr fun p => ?_
      simp only [Function.comp_apply, SKSharp.moveStampCharge, realize_mapClocks_retime,
        ↓reduceIte]
  unfold SKSharp.MoveStampTest
  refine ⟨⟨fun t => ?_, ?_⟩, hshape⟩
  · have : BorelSpace (CompactShape.clocks t) := CompactShape.clockBorel t
    exact (hshape t).measurable
  · cases second
    · obtain ⟨C, hC, hB⟩ := scalarLinearTest_uniform D hc ht G a b 0
      exact ⟨C, hC, fun t => by
        unfold SKSharp.moveStampCharge
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hB _ _⟩
    · obtain ⟨C, hC, hB⟩ := scalarLinearDerivativeTest_uniform D hc ht G a b 0 1
      exact ⟨C, hC, fun t => by
        unfold SKSharp.moveStampCharge
        simp only [↓reduceIte]
        exact hB _ _⟩

end SKSharp.Move.Proofs
