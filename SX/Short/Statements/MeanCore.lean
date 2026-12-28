module

public import SX.Short.Statements.Readout
public import SX.Short.Statements.Panel
public import SX.Short.Statements.Mixed
public import SX.Short.Statements.GrowthCut
public import ShortMixedRelabel
public import ShortMixedProjectedScalar
public import HeatTwoStampedRun

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

structure Slice {s n} (x : ShortCase s n) where
  ζ : Measure Level
  j : ℕ
  b : ℝ
  caps : x.Caps ζ j b

variable {s n} {x : ShortCase s n}
abbrev Slice.μ (y : Slice x) := x.θ y.ζ y.j
abbrev carrier (x : ShortCase s n) := physicalInterior ∩ freeSupport x.D
abbrev chart (p : Level) : JointTimes 0 := (fun _ => p,p)
abbrev cash (x : ShortCase s n) (k : ℕ) := (k:ℝ)*x.r^3*x.A^(-(1/20:ℝ))

def Base (x : ShortCase s n) : Prop :=
  x.η₀.real univ ≤ 1 ∧ (∀ q, x.η₀ {q} = 0) ∧
  ∀ᵐ p ∂x.η₀, p ∈ carrier x ∧
    cdf x.D p + (varianceMap x.D p:ℝ) ≤ (2 + |s.K.far|)*x.v

def Point (f : ShortFrame x) (p : Level) : Prop :=
  let T := jointTree (chart p)
  chart p ∈ jointDomain x.D 0 (· < ·) ∧ chart p ∈ jointDomain x.D 0 (· ≤ ·) ∧
    jointExpect x.D f.ht.1 T (fun _ => 1) = 1 ∧
    jointExpect x.D f.ht.1 T (timesOverlap (fun _ => 1) (none,false) (none,true)) =
      expectedSelfOverlap x.D p ∧
    (∀ ω, jointSideAverage x.D (chart p) (fun _ => 1) ω = 1)

def site (f : ShortFrame x) (p : Level) :=
  let T := jointTree (chart p)
  siteBudget f.Q (freeMeasure x.D) 4 T.size (siteError f.Q x.D.profile.val
    (fun _ : JointName 0 → Configuration f.m => 1)
    (fun _ : JointName 0 → Configuration (f.m+1) => 1) T)

def fifth (f : ShortFrame x) (p : Level) :=
  let T := jointTree (chart p)
  expansionFactor (scalarSpeed x.D) 4 T.leafCount *
    (∑ i ∈ shortTiePool, singlePrice x.D f.Q (fun _ => 1) T i 5)

def Strict (f : ShortFrame x) (p : Level) : Prop :=
  let T := jointTree (chart p)
  T.orderedForks ∧ T.occupied ∧ T.labels = (emptyNames (JointName 0)).val ∧
  (∀ q ∈ T.forkNodes, q ∈ freeSupport x.D) ∧
  f.meanEntry p 0 = imageGamma x.D (varianceMap x.D p) ∧
  f.meanEntry p 1 = 0 ∧ f.meanEntry p 2 = 0 ∧ |f.meanRest p| ≤ fifth f p + site f p

def BaseStatement : Prop :=
  ∀ {s n} (x : ShortCase s n), Base x

def PointStatement : Prop :=
  SpineReadoutStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x),
    ∀ p ∈ carrier x, Point f p

def StrictStatement : Prop :=
  StrictExpansionStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) p,
    Point f p → Strict f p

def TraceStatement : Prop :=
  OrderedTraceStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Base x →
    AEStronglyMeasurable f.meanU x.η₀ ∧ AEStronglyMeasurable f.meanRest x.η₀

abbrev Tree := CompactTree (Name (JointName 0))
def rename (e : Equiv.Perm ℕ) : Name (JointName 0) → Name (JointName 0) :=
  Sum.map id (Prod.map e id)
def spin (f : ShortFrame x) (i j : ℕ) (T : Tree) :=
  scalarFactor f.Q x.D.profile.val (Heat.Sites.pair (none,false) (none,true)) {i,j} T

def realPair (f : ShortFrame x) (i j : ℕ) (T : Tree) :=
  productMoment x.D f.ht.1 (fun _ => 1) {i,j} T

def gate (p : Level) (i j : ℕ) (T : Tree) :=
  clockGateProduct (hardClockGate p) (offGates (JointName 0) i j) T

def off (f : ShortFrame x) (p : Level) (i j : ℕ) :=
  offResponse x.D f.ht.1 f.Q (none,false) (none,true) (fun _ => 1) i j p (jointTree (chart p))

def SpinStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (e : Equiv.Perm ℕ) (T : Tree),
    T.orderedForks → T.labels = (active {0,1}).val →
    spin f (e 0) (e 1) (T.rename (rename e)) = spin f 0 1 T

def PhysicalStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) (e : Equiv.Perm ℕ) (T : Tree),
    T.orderedForks → T.labels = (active {0,1}).val →
    realPair f (e 0) (e 1) (T.rename (rename e)) = realPair f 0 1 T ∧
    ∀ p, gate p (e 0) (e 1) (T.rename (rename e)) = gate p 0 1 T

def OffStatement : Prop :=
  SpinStatement → PhysicalStatement →
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) p, Point f p → Strict f p →
    ∀ i j, i ≠ j → off f p i j = off f p 0 1

def FreshStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) p,
    (∀ i j, i ≠ j → off f p i j = off f p 0 1) → f.meanEntry p 3 = f.meanFree 2 p

def IdentityStatement : Prop :=
  PhysicalNormalizationStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) P,
    f.matchesP P → ∀ p ∈ carrier x, Strict f p → f.meanEntry p 3 = f.meanFree 2 p →
      earlyCorrectedMean x.D P p = f.meanL p + f.meanU p + f.meanC p

def Core (f : ShortFrame x) : Prop :=
  Base x ∧ (∀ p ∈ carrier x, Point f p ∧ Strict f p) ∧
  AEStronglyMeasurable f.meanU x.η₀ ∧ AEStronglyMeasurable f.meanRest x.η₀ ∧
  ∀ P, f.matchesP P → earlyCorrectedMean x.D P =ᵐ[x.η₀]
    fun p => f.meanL p + f.meanU p + f.meanC p

def CoreStatement : Prop :=
  ShortInputs → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Core f

end Mean

end
end SKSharp
