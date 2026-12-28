module
public import SX.Short.Assembly.MovingExterior
public import SX.Short.Statements.MovingPrices

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Motion MovingPlacement

theorem motion_both {F G : Motion} (a : ShortAlong F) (b : ShortAlong G) :
    ShortAlong (motionBoth F G) := by
  intro Z i s
  filter_upwards [a Z s,b Z s] with k j h
  filter_upwards [j,h] with n hj hh
  intro x hA u hu f w hw
  exact ⟨hj x hA u hu f w hw,hh x hA u hu f w hw⟩

theorem motion_after {F G : Motion} (a : ShortAlong F) (b : MotionStep F G) :
    ShortAlong G := by
  intro Z i s
  obtain ⟨j,h⟩ := (a Z s).exists
  filter_upwards [b Z s j,eventually_ge_atTop j] with k g hj
  filter_upwards [h,g] with n hf hg
  intro x hA u hu f w hw
  exact hg x hA u hu f w hw (hf x ((Nat.cast_le.mpr hj).trans hA) u hu f w hw)

theorem motion_charts (m : ShortMarksStatement) (t : ShortStageStatement) :
    ShortAlong charts := by
  intro Z i s
  filter_upwards with k
  filter_upwards with n
  intro x _ u hu _ w hw
  have a := m u hu w (hw.trans (Nat.le_succ _))
  exact ⟨a,t u hu w hw a⟩

theorem motion_paid (a : ShortAlong Motion.initial) (b : ShortAlong later) :
    ShortAlong paid := by
  intro Z i s
  filter_upwards [motion_both a b Z s] with k h
  filter_upwards [h] with n g
  intro x hx u hu f w hw
  obtain ⟨ini,pos⟩ := g x hx u hu f w hw
  exact (Nat.eq_zero_or_pos w.length).elim ini pos

theorem moving_of_leaves (m : ShortMarksStatement) (t : ShortStageStatement)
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
    (d22 : MovingSlicesStatement) (d23 : MovingExteriorStatement)
    (d24 : MovingGeometryStatement) (d25 : MovingRawStatement)
    (d26 : MovingBoundedStatement) (d27 : MovingOccupationStatement)
    (d28 : MovingRegularStatement) (d29 : MovingSmoothIntegratedStatement)
    (d30 : MovingReplacementStatement) (d31 : MovingTriangleStatement)
    (d32 : MovingInitialStatement) (d33 : MovingLaterStatement)
    (d34 : MovingFractionStatement) (d35 : MovingIntervalStatement) :
    ShortMovingStatement := by
  intro h
  have a := motion_charts m t
  have g := motion_after a d24
  have r := motion_after a (d25 h.exp h.err h.growth)
  have b := motion_after (motion_both a r) (d26 h.exp)
  have c : ShortAlong core := motion_both a (motion_both g r)
  have p := moving_smooth_of_parts d01 d02 d03 d04 d05 d06 d07 d08 d09 d10 d11
    d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 h.exp h.err
  have q := d04 h.exp.2.2.1 h.err.2.2.1
  have reg := motion_after c (d28 h.exp q p)
  have sm := motion_after c (d29 d01 p)
  have tr := motion_both a g
  have o := motion_after tr d27
  have rep := motion_after (motion_both (motion_both c b) o) (d30 q)
  have est := motion_both g (motion_after (motion_both tr b) d31)
  have receipt := motion_paid (motion_after est d32) (motion_after est d33)
  have frac := motion_after (motion_both (motion_both reg sm) (motion_both rep receipt)) d34
  exact motion_after (motion_both reg frac) d35

end
end SKSharp
