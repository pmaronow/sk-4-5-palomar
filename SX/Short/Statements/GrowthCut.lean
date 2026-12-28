module

public import SX.Short.Statements.GrowthBlocks
public import HeatUnweightedBirth
public import UpperMeshTruncation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

namespace GrowthInput
variable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)

def payment (z : p.T) (y : JointTimes w.h) :=
  siteBudget w.Q (freeMeasure R.D) 4 (jointTree y).size
    (siteError w.Q R.D.profile.val (w.cut z) (w.castFull z) (jointTree y))

def fifth (z : p.T) (y : JointTimes w.h) :=
  expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
    (∑ i ∈ Finset.range 5, singlePrice R.D w.Q (w.cut z) (jointTree y) i 5)

def markAt (y : JointTimes w.h) (i : Option (Fin w.h)) : Level := i.elim y.2 y.1

def eighth (y : JointTimes w.h) : Prop :=
  ∀ i, Path.replicaMoment R.D (w.markAt y i) 1 8 ≤ (GrowthInput.num (p := p) 8 * R.W)^8

def screened (z : p.T) (v : Fin w.h → ℝ) := w.poly z (fun i => SKUpper.clip R.L (v i))
end GrowthInput

def growthRawCut : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
    w.ev z (fun t => (w.full z t - w.unscreened z (w.rest t))^2) ≤ R.price k*R.r^8

def growthScreen : GrowthRule := fun {p} {_} R _ =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ (X : Type) [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (u v : Fin w.h → X → ℝ),
    (∀ i, Measurable (u i) ∧ Measurable (v i)) →
    (∀ i x, |u i x| ≤ 8/R.r ∧ |u i x - v i x| ≤ 2*R.r^4) →
    (∀ i, (∫ x, |u i x|^R.tailOrder ∂μ) ≤
      (GrowthInput.num (p := p) R.tailOrder)^R.tailOrder) →
    let f := fun x => w.poly z (fun i => v i x) - w.screened z (fun i => v i x)
    Integrable (fun x => (f x)^2) μ ∧ (∫ x, (f x)^2 ∂μ) ≤ R.r^20

def growthSiteMass : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
    w.ev z (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha/(R.D.N:ℝ)*|w.full z t|) ≤
      R.price k*R.r^4

def growthSiteNear : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ᶠ y in 𝓝[w.strict] (w.times z),
    w.payment z y ≤ R.price k*R.r^4

def growthTruncation : GrowthRule := fun {p} {_} R _ =>
  ∃ δ : ℝ, 0 ≤ δ ∧ HasTail R.D δ (R.r^20) ∧
    markThreshold R.D δ ≤ R.r^(3/100:ℝ) ∧ priceTail R.D 1 0 (R.r^20) ≤ R.r^19 ∧
    unweightedPaid R.D ((GrowthInput.num (p := p) 8 * R.W)^8) ≤ R.r^(-(1/400:ℝ))/R.M

def growthFrame : GrowthRule := fun {p} {_} R _ =>
  ∀ w : GrowthInput R, ∀ y ∈ w.strict, w.eighth y →
    PairFrame R.D (Measure.dirac ()) (fun _ => jointTree y)
      (fun i => (i,false)) (fun i => (i,true)) (fun i _ => w.markAt y i)
      (3*w.h+3) ((GrowthInput.num (p := p) 8 * R.W)^8)

def growthConstantFifth : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ y ∈ w.strict, w.eighth y → ∀ i : ℕ,
    singlePrice R.D w.Q (fun _ => 1) (jointTree y) i 5 ≤ R.price k*R.r^(11/400:ℝ)/R.M

def growthEighthNear : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ᶠ y in 𝓝[w.strict] (w.times z), w.eighth y

def growthFifthNear : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ᶠ y in 𝓝[w.strict] (w.times z),
    w.fifth z y ≤ R.price k*R.r^(1/50:ℝ)/R.M

def growthCut : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
    ShortGrowthCutAt R.D w.hn w.hN w.ht w.hc (w.times z) (w.full z) (w.cut z) (R.price k)

def growthData : GrowthRule := growthBoth growthBase growthBlocks

def GrowthRawCutStatement : Prop := JointProductStatement → GrowthNext growthData growthRawCut
def GrowthScreenStatement : Prop := GrowthNext growthData growthScreen
def GrowthSiteMassStatement : Prop :=
  SpineReadoutStatement →
  GrowthNext (growthBoth growthData (growthBoth growthScreen growthRawCut)) growthSiteMass
def GrowthSiteNearStatement : Prop :=
  OrderedTraceStatement → JointGrowthStatement →
  GrowthNext (growthBoth growthData growthSiteMass) growthSiteNear
def GrowthTruncationStatement : Prop := GrowthNext growthBase growthTruncation
def GrowthFrameStatement : Prop :=
  StrictExpansionStatement → JointGrowthStatement → GrowthNext growthBase growthFrame
def GrowthConstantFifthStatement : Prop :=
  GrowthNext (growthBoth growthBase (growthBoth growthFrame growthTruncation)) growthConstantFifth
def GrowthEighthNearStatement : Prop :=
  OrderedTraceStatement → GrowthNext growthBase growthEighthNear
def GrowthFifthNearStatement : Prop :=
  JointGrowthStatement →
  GrowthNext (growthBoth growthData (growthBoth growthConstantFifth growthEighthNear)) growthFifthNear
def GrowthCutTraceStatement : Prop :=
  StrictExpansionStatement → OrderedTraceStatement →
  GrowthNext (growthBoth growthData (growthBoth growthSiteNear growthFifthNear)) growthCut

def GrowthSiteStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthSiteNear
def GrowthFifthStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthFifthNear
def GrowthCutStatement : Prop :=
  ExpandStatement → JointErrorsStatement → GrowthReady growthCut

end
end SKSharp
