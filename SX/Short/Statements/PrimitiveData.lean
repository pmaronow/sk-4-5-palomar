module
public import SX.Short.Statements.PrimitiveTargets
public import HeatCubicRunActual
public import HeatCubicScalarWeight
public import PlacementCount

@[expose] public section
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Cavity

structure Row (β : ℝ) where
  D : Trial
  beta : D.β = β
  clock : VarianceClockGeometry D
  mass : VarianceClockMassTransport D
  n : ℕ
  hn : 0 < n
  hN : D.N = n+1
  ht : D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock D

variable {β : ℝ}

abbrev Row.Q (r : Row β) := CompactRow.ofTrial r.D r.hn r.ht r.hc
abbrev Row.w (r : Row β) := CompactWeights.ofFree r.D.s (freeMeasure r.D)
abbrev Row.V (r : Row β) := shortFreeVariance r.D

structure Order (r : Row β) where
  h : ℕ
  a : ℕ
  bound : a ∈ Finset.Icc 2 4
  b : ℝ
  pos : 0 < b
  cap : b ≤ 2
  C : ℝ
  nonneg : 0 ≤ C

variable {r : Row β} (o : Order r)
abbrev Names := Name (JointName o.h)
abbrev Tree := CompactTree (Names o)
abbrev RouteOn := Route (Names o)
abbrev test := JointTest o.h r.D.N
abbrev oldTimes := JointTimes o.h
abbrev marksA : Labels := Finset.range o.a
abbrev left : Names o := .inl (none,false)
abbrev right : Names o := .inl (none,true)
abbrev feature := pair (none,false) (none,true) (O := JointName o.h)
abbrev amount := o.C*o.b^(o.a-2)
abbrev price (k : ℕ) := (2:ℝ)^(k*(o.h+1)^2)
abbrev coeff := (r.Q.alpha/2)^o.a / (o.a.factorial : ℝ)
abbrev value (x : oldTimes o) (G : test o) := shortClippedFresh r.D r.ht.1 r.Q x G o.a o.b
abbrev slot (R : RouteOn o) (i : ℕ) := R.tree.sharedLevel (mark i false) (mark i true)
abbrev allFree (R : RouteOn o) := ∀ i ∈ marksA o, slot o R i ∈ R.freeSlots
abbrev total (R : RouteOn o) (σ : Times) := frozenReplicaTotal r.D R.tree (marksA o) σ 1
abbrev namesOK (R : RouteOn o) := R.tree.labels = (active (O := JointName o.h) (marksA o)).val
abbrev stamps (x : oldTimes o) := List.ofFn x.1 ++ [x.2]
def strict (x : oldTimes o) : Prop :=
  (stamps o x).Pairwise (· < ·) ∧ ∀ p ∈ stamps o x, p ∈ Ioo (0:Level) 1
def weak (x : oldTimes o) : Prop :=
  (stamps o x).Pairwise (· ≤ ·) ∧ ∀ p ∈ stamps o x, p ∈ Ioo (0:Level) 1

structure Template where
  y : oldTimes o
  good : strict o y
  L : List (Names o × Level)
  unused : Unused 0 (jointTree y) L
  top : ∀ z ∈ L, z.2 ≠ 1
  tagsL : L.map Prod.fst = tags marks (marksA o)
  names : ((↑(L.map Prod.fst) : Multiset (Names o)) + (jointTree y).labels).Nodup
  clocks : ((jointTree y).windowForks univ).Nodup
  lift : oldTimes o → Times
  mlift : Measurable lift
  clift : Continuous lift
  root : ∀ x, lift x 0 = 0
  pivot : ∀ x, lift x y.2 = x.2
  relabel : ∀ x, (jointTree y).retimeClocks (lift x) = jointTree x
  update : ∀ x t, lift (x.1,t) = Function.update (lift x) y.2 t

structure Family (Z : Type) [MeasurableSpace Z] where
  χ : Measure Z
  fin : IsFiniteMeasure χ
  x : Z → oldTimes o
  t : Z → Level
  lo : Z → Level
  hi : Z → Level
  G : Z → test o
  e : ℝ
  he : 0 ≤ e
  mx : Measurable x
  mt : Measurable t
  ml : Measurable lo
  mh : Measurable hi
  mG : ∀ y, Measurable fun z => G z y
  good : ∀ᵐ z ∂χ, shortFreshWindow (x z) (t z) (lo z) (hi z) ∧
    IgnoresMovingPair (D := r.D) (G z) (none,false) (none,true) ∧ ∀ y, |G z y| ≤ o.C
  occ : ∀ q, χ.real {z | q ∈ Icc (lo z) (hi z)} ≤ e

variable {o} {Z : Type} [MeasurableSpace Z] (d : Family o Z) (T : Template o)
namespace Family
abbrev other (z : Z) : oldTimes o := ((d.x z).1,d.t z)
abbrev cost (z : Z) := value o (d.other z) (d.G z) - value o (d.x z) (d.G z)

def Strict : Prop :=
  (∀ᵐ z ∂d.χ, strict o (d.x z)) ∧
    ∀ z, IgnoresMovingPair (D := r.D) (d.G z) (none,false) (none,true) ∧
      ∀ y, |d.G z y| ≤ o.C

abbrev Paid (k : ℕ) := Integrable d.cost d.χ ∧ listAbs d.χ d.cost ≤
  price o k*o.C*o.b^(o.a-2)*d.e*r.V

end Family

namespace Template
abbrev tree := jointTree T.y
abbrev pivotStamp := T.y.2
abbrev choices := routes 0 T.L T.tree
abbrev activeRoutes := T.choices.filter (fun R => decide (allFree o R))
abbrev atTime (x : oldTimes o) (σ : Times) := rootPanelAt 0 T.tree (T.lift x) σ

def read (R : RouteOn o) (x : oldTimes o) (G : test o) (σ : Times) :=
  R.panel r.w (endpointCubicTest r.D r.ht.1 r.Q (SKUpper.clip o.b) G (feature o) (marksA o))
    (T.atTime x σ)

def integral (R : RouteOn o) (x : oldTimes o) (G : test o) :=
  integrateSlots (freeMeasure r.D) (T.read R x G) R.freeSlots id

abbrev moved (R : RouteOn o) (z : Z) (σ : Times) :=
  T.read R (d.other z) (d.G z) σ - T.read R (d.x z) (d.G z) σ

abbrev physical (R : RouteOn o) :=
  clippedShiftPanel r.D r.ht.1 o.b d.G (marksA o) 0 T.pivotStamp T.tree R
    (T.lift ∘ d.x) d.t d.lo d.hi

abbrev motion :=
  ShiftMotion 0 T.pivotStamp T.tree d.χ (T.lift ∘ d.x) d.t d.lo d.hi d.e

end Template

end
end SKSharp.Primitive
