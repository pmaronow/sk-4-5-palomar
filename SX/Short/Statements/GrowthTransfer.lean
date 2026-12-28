module

public import SX.Short.Statements.GrowthCut
public import SX.Short.Statements.GrowthThermal
public import SitesRun

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

namespace GrowthInput
variable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)

def slotLoss (z : p.T) (i : Fin w.h) (ω : Path.Point R.D) :=
  jointSideAverage R.D (w.times z) (fun t => (w.oldSlot z i t - w.newSlot z i ω)^2) ω

def loss (z : p.T) (ω : Path.Point R.D) :=
  (jointSideAverage R.D (w.times z) (w.full z) ω - w.planted z ω)^2

def slope (y : JointTimes w.h) (G : JointTest w.h R.D.N) :=
  jointSecond R.D w.ht.1 w.Q G (none,false) (none,true) (jointPast y.1) 0 1 y.2

end GrowthInput

def growthSlotLoss : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ z, w.times z ∈ w.weak → ∀ i : Fin w.h,
    let y := (w.times z).1 i
    Integrable (w.slotLoss z i) (Path.law R.D) ∧
    (∫ ω, w.slotLoss z i ω ∂Path.law R.D) ≤
      16*((∫ ω, Energy.V R.D y ω ∂Path.law R.D) + SKUpper.longitudinal R.D y)/R.H^2

def growthTelescoping : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
    Integrable (w.loss z) (Path.law R.D) ∧
    (∫ ω, w.loss z ω ∂Path.law R.D) ≤
      6*R.r^20 + R.price k*R.L^(2*w.h)*
        ∑ i, (∫ ω, w.slotLoss z i ω ∂Path.law R.D)

def growthReplacement : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R,
    Moving.Majorant R.χ (fun z => ∫ ω, w.loss z ω ∂Path.law R.D) (R.r^(24/25:ℝ))

def growthPruneCharge : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ y ∈ w.strict, ∀ G : JointTest w.h R.D.N,
    let T := jointTree y
    let keep := fun t => t ∈ emptyNames (JointName w.h)
    let tags : List (Name (JointName w.h)) := marks (O := JointName w.h) 0 ++ marks 1
    ∀ U : CompactTree (Name (JointName w.h)), U.orderedForks →
      U.trimKeep keep = T.trimKeep keep → U.labels = (↑tags:Multiset _) + T.labels →
      |observedCharge R.D w.ht.1 G 0 U| ≤ 2*w.law y (fun t => |G t|)

def growthStrictSlope : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ y ∈ w.strict, ∀ G : JointTest w.h R.D.N,
    |w.slope y G| ≤ R.price k*(1+w.law y (fun t => (G t)^2))

def growthTerminal : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ Z : JointTimes w.h × JointTest w.h R.D.N → ℝ,
    ContinuousOn Z (w.weak ×ˢ univ) →
    (∀ t ∈ w.strict, ∀ G : JointTest w.h R.D.N,
      IgnoresMovingPair (D := R.D) G (none,false) (none,true) → Z (t,G) = w.slope t G) →
    let f := fun z => Z (w.times z,w.full z)
    Integrable f R.χ ∧ listAbs R.χ f ≤ R.price k

def GrowthSlotLossStatement : Prop :=
  JointSlotsStatement → GrowthNext growthBase growthSlotLoss
def GrowthTelescopingStatement : Prop :=
  SpineReadoutStatement →
  GrowthNext (growthBoth growthData (growthBoth growthScreen growthSlotLoss)) growthTelescoping
def GrowthReplacementRateStatement : Prop :=
  GrowthNext (growthBoth growthBase (growthBoth growthUnary
    (growthBoth growthSlotLoss growthTelescoping))) growthReplacement
def GrowthPruneChargeStatement : Prop :=
  StrictExpansionStatement → GrowthNext growthBase growthPruneCharge
def GrowthStrictSlopeStatement : Prop :=
  StrictExpansionStatement → JointGrowthStatement →
  GrowthNext (growthBoth growthBase growthPruneCharge) growthStrictSlope
def GrowthTerminalTraceStatement : Prop :=
  OrderedTraceStatement → GrowthNext (growthBoth growthData growthStrictSlope) growthTerminal

def GrowthReplacementStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthReplacement
def GrowthTerminalStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthTerminal

end
end SKSharp
