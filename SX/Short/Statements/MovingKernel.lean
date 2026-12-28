module

public import SX.Short.Statements.Rows
public import KSitesAMoving
public import KTriangleJumpUniform
public import EnergyRoughThermal
public import UShortFractionPrice
public import UShortActualDerivative
public import UShortNormalizedReceipt
public import SpinePrune
public import KScalarSymbolicSlot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

structure MovingProbe {s n} {x : ShortCase s n} (f : ShortFrame x) (h : ℕ) where
  v : Fin h → Level
  t : Level
  chart : (v,t) ∈ jointDomain x.D h (· ≤ ·)
  last : ∃ i, v i = t
  G : JointTest h x.D.N
  ignores : shortTieIgnores x.D G

def MovingPin (D : Trial) (b : ℝ) : Prop :=
  Integrable (fun q => Real.sqrt (physicalThermalSquare D q)) (freeMeasure D) ∧
  (∫ q, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D) ≤ b ∧
  ∀ a : Level → ℝ, Measurable a → (∀ q, |a q| ≤ 1) →
    let F := fun p => ∫ q, a q * centeredSelf D q p ∂freeMeasure D
    MemLp F 2 (physicalLaw D) ∧ (∫ p, (F p)^2 ∂physicalLaw D) ≤ b^2

namespace MovingProbe
variable {s n} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h)

def strict := (List.ofFn d.v).Pairwise (· < ·)
def size := Real.sqrt (jointExpect x.D f.ht.1 (jointTree (d.v,d.t)) (fun t => (d.G t)^2))
def price (k : ℕ) := Sides.price h k*(1+d.size)
def span (q : Level) := (varianceMap x.D q:ℝ) - varianceMap x.D d.t
def arm := x.r^(7/5:ℝ)+∑ i, Real.sqrt (physicalThermalSquare x.D (d.v i))
def path := jointSideAverage x.D (d.v,d.t) d.G
def pair (q : Level) := ∫ ω, d.path ω * centeredSelf x.D q ω ∂Path.law x.D
def jump (q : Level) := ∫ y in Ioo d.t q,
  trialKernelJumpWeight x.D (blend x.D) y*d.pair y ∂freeMeasure x.D
def slope (q : Level) := f.T.slope h ((d.v,q),d.G)
def spine := comb (jointPast (fun i => varianceMap x.D (d.v i)))
def desc := descendantPairWeight x.D f.hc f.ht.1 d.G 0 d.spine
def twig (q : Level) := commonTwigCorrectionSlope (siteScalarBeta x.D) (imageProfile x.D)
  (varianceMap x.D d.t) (parisiFreeMeasure (imageProfile x.D) x.D.s) d.desc (varianceMap x.D q)
def exterior (q : Level) := scalarOffExteriorSlope x.D f.hc f.ht.1 d.G (none,false) (none,true)
    0 (imageProfile x.D) d.spine (varianceMap x.D q)
def kernel (q : Level) := ∫ y in Ioi d.t,
    movingKernelSlope (siteScalarBeta x.D) (imageProfile x.D) (varianceMap x.D q)
      (varianceMap x.D y) * d.pair y ∂freeMeasure x.D
def smoothAt (k : ℕ) : Prop :=
  ∀ q ∈ Ico d.t (1:Level),
    |d.slope q - d.slope d.t - d.jump q| ≤ d.price k*d.span q*d.arm
end MovingProbe

abbrev MovingRule := {s : ShortScope} → {n : ℕ} → {x : ShortCase s n} →
    {f : ShortFrame x} → {h : ℕ} → MovingProbe f h → ℕ → Prop

def MovingUniform (F : MovingRule) : Prop :=
  ∀ s : ShortScope, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (x : ShortCase s n)
    (f : ShortFrame x) (h : ℕ) (d : MovingProbe f h), F d k

def MovingAfter (F G : MovingRule) : Prop :=
  ∀ (s : ShortScope) (j : ℕ), ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ (x : ShortCase s n) (f : ShortFrame x) (h : ℕ) (d : MovingProbe f h), F d j → G d k

def movingBoth (F G : MovingRule) : MovingRule := fun d k => F d k ∧ G d k

def movingPinData : MovingRule := fun {_} {_} {x} {_} {_} _ _ => MovingPin x.D (x.r^(7/5:ℝ))

def movingColumn : MovingRule := fun {_} {_} {x} {_} {_} d _ =>
  Measurable d.pair ∧ MemLp d.path 2 (Path.law x.D) ∧
    (∫ ω, (d.path ω)^2 ∂Path.law x.D) ≤ d.size^2 ∧ (∀ y, |d.pair y| ≤ 2*d.size) ∧
    (∀ y ∈ Ioi d.t,
      d.pair y = ∫ ω, d.path ω * rawPlanted x.D y ω ∂Path.law x.D) ∧
    (d.strict → ∀ y ∈ Ioi d.t, y ∈ freeSupport x.D → y < 1 → d.desc (varianceMap x.D y) = d.pair y)

def movingScalar : MovingRule := fun {_} {_} {x} {f} {_} d _ =>
  d.strict → ∀ q ∈ Ioo d.t (1:Level),
    d.slope q = incidentVariance x.D/2 *
      scalarLinearKernelSlope x.D f.hc f.ht.1 d.G (none,false) (none,true) 0
        (imageProfile x.D) d.spine (varianceMap x.D q)

def movingSplit : MovingRule := fun {_} {_} {x} {_} {_} d _ =>
  d.strict → ∀ q ∈ Ioo d.t (1:Level),
    d.slope q = -(blend x.D)*d.kernel q +
      incidentVariance x.D/2*(d.exterior q-d.twig q)

def movingKernelPrice : MovingRule := fun {_} {_} {x} {_} {_} d k =>
  ∀ a ∈ Ico d.t (1:Level), ∀ b ∈ Ico a (1:Level),
    |-(blend x.D)*(d.kernel b-d.kernel a) - (d.jump b-d.jump a)| ≤
      d.price k*((varianceMap x.D b:ℝ)-varianceMap x.D a)*x.r^(7/5:ℝ)

def movingTwigPrice : MovingRule := fun {_} {_} {x} {_} {_} d k =>
  d.strict → ∀ a ∈ Ico d.t (1:Level), ∀ b ∈ Ico a (1:Level),
    |d.twig b-d.twig a| ≤ d.price k*((varianceMap x.D b:ℝ)-varianceMap x.D a)*x.r^(7/5:ℝ)

def movingExteriorPrice : MovingRule := fun {_} {_} {x} {_} {_} d k =>
  d.strict → ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
    |d.exterior b-d.exterior a| ≤ d.price k*((varianceMap x.D b:ℝ)-varianceMap x.D a)*d.arm

def movingStrictPrice : MovingRule := fun d k => d.strict → d.smoothAt k

def MovingThermalPinStatement : Prop :=
  ∀ s : ShortScope, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n,
    Integrable (fun q => Real.sqrt (physicalThermalSquare x.D q)) (freeMeasure x.D) ∧
      (∫ q, Real.sqrt (physicalThermalSquare x.D q) ∂freeMeasure x.D) ≤ x.r^(7/5:ℝ)/8

def MovingPlantedPinStatement : Prop :=
  ∀ s : ShortScope, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, ∀ a : Level → ℝ,
    Measurable a → (∀ q, |a q| ≤ 1) →
    let F := fun p => ∫ q, a q * rawPlanted x.D q p ∂freeMeasure x.D
    MemLp F 2 (physicalLaw x.D) ∧ (∫ p, (F p)^2 ∂physicalLaw x.D) ≤ (x.r^(7/5:ℝ)/2)^2

def MovingPinTransferStatement : Prop :=
  MovingThermalPinStatement → MovingPlantedPinStatement → MovingUniform movingPinData

def MovingColumnStatement : Prop :=
  SpineReadoutStatement → JointSlotsStatement → MovingUniform movingColumn

def MovingScalarStatement : Prop := MovingUniform movingScalar

def MovingSplitStatement : Prop :=
  MovingAfter (movingBoth movingColumn movingScalar) movingSplit

def MovingKernelRegularityStatement : Prop :=
  ∀ s : ShortScope, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : ShortCase s n, ∀ a b : Level, a ≤ b →
    ∀ y : Level, |trialSlopeRemainder x.D (blend x.D) a b y| ≤
      C*((varianceMap x.D b:ℝ)-varianceMap x.D a)

def MovingKernelPriceStatement : Prop :=
  MovingKernelRegularityStatement →
    MovingAfter (movingBoth movingPinData movingColumn) movingKernelPrice

def MovingTwigPriceStatement : Prop :=
  MovingAfter (movingBoth movingPinData movingColumn) movingTwigPrice

def MovingStrictPriceStatement : Prop :=
  MovingAfter (movingBoth (movingBoth movingSplit movingKernelPrice)
    (movingBoth movingTwigPrice movingExteriorPrice)) movingStrictPrice

def MovingWeakTraceStatement : Prop :=
  SpineReadoutStatement → OrderedTraceStatement → MovingUniform movingStrictPrice → MovingUniform MovingProbe.smoothAt

def MovingSmoothStatement : Prop :=
  ExpandStatement → JointErrorsStatement → MovingUniform MovingProbe.smoothAt

end
end SKSharp
