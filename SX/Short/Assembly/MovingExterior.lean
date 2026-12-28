module
public import SX.Short.Statements.MovingExterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open MovingPlacement

theorem moving_both {F G : MovingRule} (a : MovingUniform F) (b : MovingUniform G) :
    MovingUniform (movingBoth F G) := by
  intro s
  filter_upwards [a s,b s] with k f g
  filter_upwards [f,g] with n hf hg
  exact fun x h j d => ⟨hf x h j d,hg x h j d⟩

theorem moving_after {F G : MovingRule} (a : MovingUniform F) (b : MovingAfter F G) :
    MovingUniform G := by
  intro s
  obtain ⟨j,h⟩ := (a s).exists
  filter_upwards [b s j] with k g
  filter_upwards [h,g] with n hf hg
  exact fun x f i d => hg x f i d (hf x f i d)

theorem moving_exterior_of_parts (p : MovingUniform movingPinData)
    (d12 : MovingSingleStatement) (d13 : MovingSupportStatement)
    (d14 : MovingCoverStatement) (d15 : MovingAnchorStatement)
    (d16 : MovingTransferStatement) (d17 : MovingFixedStatement)
    (d18 : MovingDeleteStatement) (d19 : MovingCancelStatement)
    (d20 : MovingPayoffStatement) (d21 : MovingBalanceStatement)
    (d22 : MovingSlicesStatement) (d23 : MovingExteriorStatement) :
    MovingUniform movingExteriorPrice := by
  have a := moving_after (moving_after d13 (d14 d12)) d15
  have b := moving_after (moving_both d20 (moving_after d18 d19)) d21
  have t := moving_after (moving_both (moving_both d16 d17)
    (moving_both p (moving_both a d20))) d22
  exact moving_after (moving_both (moving_both b d20) t) d23

theorem moving_smooth_of_parts
    (d01 : MovingThermalPinStatement) (d02 : MovingPlantedPinStatement)
    (d03 : MovingPinTransferStatement) (d04 : MovingColumnStatement)
    (d05 : MovingScalarStatement) (d06 : MovingSplitStatement)
    (d07 : MovingKernelRegularityStatement) (d08 : MovingKernelPriceStatement)
    (d09 : MovingTwigPriceStatement) (d10 : MovingStrictPriceStatement)
    (d11 : MovingWeakTraceStatement)
    (d12 : MovingSingleStatement) (d13 : MovingSupportStatement)
    (d14 : MovingCoverStatement) (d15 : MovingAnchorStatement)
    (d16 : MovingTransferStatement) (d17 : MovingFixedStatement)
    (d18 : MovingDeleteStatement) (d19 : MovingCancelStatement)
    (d20 : MovingPayoffStatement) (d21 : MovingBalanceStatement)
    (d22 : MovingSlicesStatement) (d23 : MovingExteriorStatement) :
    MovingSmoothStatement := by
  intro ex er
  have p := d03 d01 d02
  have a := moving_exterior_of_parts p d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23
  have b := d04 ex.2.2.1 er.2.2.1
  have r := moving_after (moving_both b d05) d06
  have y := moving_both p b
  exact d11 ex.2.2.1 ex.2.2.2.2 (moving_after
    (moving_both (moving_both r (moving_after y (d08 d07)))
      (moving_both (moving_after y d09) a)) d10)

end
end SKSharp
