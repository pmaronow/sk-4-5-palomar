module
public import SX.Short.Statements.MovingRuns

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

namespace Motion
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (w : History.Word)

def charge (θ : ℝ) (z : Z) :=
  ∫ y in Ioo (u.base w z) (cut u w θ z),
    Real.sqrt (∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D) ∂band x

def occupation : Motion := fun {_} {_} {x} {_} [_] u _ w k => ∀ θ,
  MemLp (charge u w θ) 2 u.χ ∧
    (∫ z, (charge u w θ z)^2 ∂u.χ) ≤ (span u w)^2 * D₀ x k

def core : Motion := motionBoth charts (motionBoth geo raw)
def rowData : Motion := motionBoth core bounded

end Motion

open Motion

def MovingGeometryStatement : Prop := MotionStep charts geo
def MovingRawStatement : Prop :=
  ExpandStatement → JointErrorsStatement → ShortGrowthStatement → MotionStep charts raw
def MovingBoundedStatement : Prop :=
  ExpandStatement → MotionStep (motionBoth charts raw) bounded
def MovingOccupationStatement : Prop :=
  MotionStep (motionBoth charts geo) occupation
def MovingRegularStatement : Prop :=
  ExpandStatement → MovingUniform movingColumn → MovingUniform MovingProbe.smoothAt →
    MotionStep core regular
def MovingSmoothIntegratedStatement : Prop :=
  MovingThermalPinStatement → MovingUniform MovingProbe.smoothAt → MotionStep core smooth
def MovingReplacementStatement : Prop :=
  MovingUniform movingColumn → MotionStep (motionBoth rowData occupation) Motion.replace
def MovingTriangleStatement : Prop :=
  MotionStep (motionBoth (motionBoth charts geo) bounded) triangle
def MovingInitialStatement : Prop :=
  MotionStep (motionBoth geo triangle) Motion.initial
def MovingLaterStatement : Prop :=
  MotionStep (motionBoth geo triangle) later
def MovingFractionStatement : Prop :=
  MotionStep (motionBoth (motionBoth regular smooth) (motionBoth Motion.replace paid)) fraction
def MovingIntervalStatement : Prop :=
  MotionStep (motionBoth regular fraction) (fun u f w k => u.MovingPrice f w k)

end
end SKSharp
