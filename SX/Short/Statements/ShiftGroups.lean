module
public import SX.Short.Statements.ShiftFrame

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

variable (d : ShortShiftDiagram (u.len w)) (l : ShortShiftFlags (u.len w))

abbrev routeValue (R : ShortRoute (u.len w)) (b : Bool) (z : Z) :=
  d.c.term f R (u.upper w b z) (u.centered f w z)

def family (b : Bool) (z : Z) :=
  (d.c.rs.map fun R => if d.live R ∧ d.same l R then u.routeValue f w d R b z else 0).sum

def complete (z : Z) :=
  let A := d.arm l
  shortTwigGroup x.D f.ht.1 f.Q (u.past w z) (u.centered f w z) A.slot A.i A.j
    A.side A.swap A.ex A.ey

def exteriorRun (b : Bool) (z : Z) :=
  let p := u.p w.length b z
  let A := d.arm l
  let a : JointName (u.len w) := (none,false)
  let c : JointName (u.len w) := (none,true)
  let ν := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  (CompactTree.twig A.old).run ν (u.past w z A.slot) [A.x,A.y] fun U =>
    (CompactTree.twig (.inl a)).choose ν A.left p fun L =>
      (CompactTree.twig (.inl c)).choose ν A.right p fun V =>
        let T := shortTwigTree (u.past w z) A.slot A.side U p L V
        scalarFactor f.Q x.D.profile.val (Heat.Sites.pair a c) (Finset.range 2) T *
          productMoment x.D f.ht.1 (u.centered f w z) (Finset.range 2) T

def twigE (z : Z) :=
  u.complete f w d l z (u.hi w z) (u.hi w z) - u.complete f w d l z (u.hi w z) (u.lo w z)
def twigL (z : Z) :=
  (u.complete f w d l z (u.hi w z) (u.lo w z) -
    u.complete f w d l z (u.lo w z) (u.lo w z))/u.δ w.length z

def kept (b : Bool) (z : Z) :=
  (d.c.rs.map fun R => if d.regular R then u.routeValue f w d R b z else 0).sum

def shiftE (z : Z) :=
  f.Q.alpha^2/8 * ((d.c.rs.map fun R =>
    if d.regular R then u.hold f w d.c R z else 0).sum + ∑ l, u.twigE f w d l z)
def shiftL (z : Z) :=
  f.Q.alpha^2/8 * ((d.c.rs.map fun R =>
    if d.regular R then u.turn f w d.c R z + u.flip f w d.c R z else 0).sum +
      ∑ l, u.twigL f w d l z)

def TraceRows :=
  ∀ (d : ShortShiftDiagram (u.len w)) b, (fun z => u.entry f w b z 3) =ᵐ[u.χ]
    fun z => d.c.total f (u.upper w b z) (u.centered f w z) d.live

def Fibers :=
  ∀ (d : ShortShiftDiagram (u.len w)) b,
    (fun z => d.c.total f (u.upper w b z) (u.centered f w z) d.live) =ᵐ[u.χ]
      fun z => f.Q.alpha^2/8 * (u.kept f w d b z + ∑ l, u.family f w d l b z)

def ExteriorRows :=
  ∀ (d : ShortShiftDiagram (u.len w)) l b, u.family f w d l b =ᵐ[u.χ] u.exteriorRun f w d l b

def CompleteRows :=
  ∀ (d : ShortShiftDiagram (u.len w)) l b, u.family f w d l b =ᵐ[u.χ]
    fun z => u.complete f w d l z (u.p w.length b z) (u.p w.length b z)

def OrdinaryRows :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    ∀ᵐ z ∂u.χ, u.routeValue f w d R true z - u.routeValue f w d R false z =
      u.hold f w d.c R z + u.δ w.length z*(u.turn f w d.c R z+u.flip f w d.c R z)

def SplitRows :=
  ∀ d : ShortShiftDiagram (u.len w), ∀ᵐ z ∂u.χ,
    u.zeroDiff f w z = u.shiftE f w d z + u.δ w.length z*u.shiftL f w d z

def TwigCosts (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) l,
    u.Cost (u.twigE f w d l) (u.rayPrice w k) ∧
    u.Cost (u.twigL f w d l) (u.sweepRate w k)

def Held (k : ℕ) :=
  ∀ d : ShortShiftDiagram (u.len w),
    u.Cost (u.shiftE f w d) (Sides.price w.length k*shortPolynomial u.j*x.A^250/x.M) ∧
    u.Cost (u.shiftL f w d) (u.sweepRate w k)

end ShortRun

def shortShiftTrace : ShortRule := fun u f w _ => u.TraceRows f w
def shortShiftFibers : ShortRule := fun u f w _ => u.Fibers f w
def shortShiftExt : ShortRule := fun u f w _ => u.ExteriorRows f w
def shortShiftComplete : ShortRule := fun u f w _ => u.CompleteRows f w
def shortShiftOrdinary : ShortRule := fun u f w _ => u.OrdinaryRows f w
def shortShiftSplit : ShortRule := fun u f w _ => u.SplitRows f w
def shortShiftTwigs : ShortRule := fun u f w k => u.TwigCosts f w k
def shortShiftHeld : ShortRule := fun u f w k => u.Held f w k

def ShortShiftTraceStatement : Prop :=
  NormalizeStatement → ShortThen shortLocalRule shortShiftTrace
def ShortShiftFibersStatement : Prop := ShortThen shortLocalRule shortShiftFibers
def ShortShiftExtStatement : Prop := ShortThen shortLocalRule shortShiftExt
def ShortShiftCompleteStatement : Prop :=
  ShortThen (shortAnd shortLocalRule shortShiftExt) shortShiftComplete
def ShortShiftOrdinaryStatement : Prop := ShortThen shortLocalRule shortShiftOrdinary
def ShortShiftSplitStatement : Prop :=
  ShortThen (shortAnd shortLocalRule
    (shortAnd (shortAnd shortShiftTrace shortShiftFibers)
      (shortAnd shortShiftComplete shortShiftOrdinary))) shortShiftSplit

def ShortShiftTwigsStatement : Prop :=
  ShortTwigShiftStatement → ShortThen shortLocalRule shortShiftTwigs
def ShortShiftHeldStatement : Prop :=
  NormalizeStatement → ShortPanelCountStatement →
    ShortThen (shortAnd shortShiftHoldCost (shortAnd shortShiftTwigs shortSweepRule)) shortShiftHeld
def ShortShiftPayStatement : Prop :=
  (∀ h : ℕ, Nonempty (ShortShiftDiagram h)) →
    ShortThen (shortAnd shortShiftSplit shortShiftHeld) shortSplitRule

end
end SKSharp
