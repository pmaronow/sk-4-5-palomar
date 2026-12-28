module
public import SX.Short.Statements.PrimitiveArms
public import ShortMixedSlotGate

@[expose] public section
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity

variable {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o)

abbrev bounded (o : Order r) (G : test o) := ∀ y, |G y| ≤ o.C

abbrev terminal (o : Order r) (G : test o) :=
  endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) G (feature o) (marksA o)

def literal (o : Order r) (x : oldTimes o) (G : test o) (U : Tree o) : ℝ :=
  if ∀ i ∈ marksA o, U.sharedLevel (mark i false) (mark i true) ∉ stamps o x
  then terminal o G U else 0

abbrev Template.masked (x : oldTimes o) (G : test o) :=
  integrateSlots (freeMeasure r.D) (fun σ => R.panel r.w (literal o x G) (T.atTime x σ))
    R.freeSlots id

def EndpointRead (o : Order r) : Prop :=
  ∀ x, weak o x → ∀ G, bounded o G →
    value o x G = coeff o * (jointTree x).run r.w 0 (tags marks (marksA o)) (literal o x G)

def RawExpansion : Prop :=
  ∀ x, weak o x → ∀ G, bounded o G →
    value o x G = coeff o * (T.choices.map fun R => T.masked R x G).sum

def RouteMask : Prop :=
  ∀ x, weak o x → ∀ G, bounded o G →
    T.masked R x G = if allFree o R then T.integral R x G else 0

def Expanded : Prop :=
  ∀ x, weak o x → ∀ G, bounded o G →
    value o x G = coeff o * (T.activeRoutes.map fun R => T.integral R x G).sum

def PanelRegular : Prop :=
  (∀ G, bounded o G → ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
    Measurable (T.read R x G) ∧ ∀ σ, ‖T.read R x G σ‖ ≤ B) ∧
  ∀ {Z : Type} [MeasurableSpace Z] (d : Family o Z), d.Strict →
    Measurable (Function.uncurry (T.moved d R)) ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ z σ, ‖T.moved d R z σ‖ ≤ B

def ContinuousTerminal : Prop :=
  ∀ G, bounded o G → ∀ σ, Continuous fun x => terminal o G (R.tree.retimeClocks (T.atTime x σ))

def ContinuousIntegral : Prop :=
  ∀ G, bounded o G → Continuous fun x => T.integral R x G

def Limit (o : Order r) : Prop :=
  ∀ x, weak o x → ∀ G, bounded o G → ∀ y : ℕ → oldTimes o,
    (∀ i, strict o (y i)) → Tendsto y atTop (𝓝 x) →
    Tendsto (fun i => value o (y i) G) atTop (𝓝 (value o x G))

def TemplateStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} (o : Order r), Nonempty (Template o)

def FrameworkStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z), d.Strict → ∀ R ∈ T.activeRoutes, Framework T d R

def EndpointReadStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} (o : Order r), EndpointRead o

def RawExpansionStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), EndpointRead o → RawExpansion T

def RouteMaskStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.choices, RouteMask T R

def ExpandedStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), Expanded T

def PanelRegularStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes, PanelRegular T R

def ContinuousTerminalStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes, ContinuousTerminal T R

def ContinuousIntegralStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} (T : Template o), ∀ R ∈ T.activeRoutes,
    PanelRegular T R → ContinuousTerminal T R → ContinuousIntegral T R

def LimitStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} (o : Order r), Limit o

end
end SKSharp.Primitive
