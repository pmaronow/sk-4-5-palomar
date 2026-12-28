module
public import SX.Short.InterfaceProposed
public import SX.Short.Tests.Ties
public import SX.Short.Tests.Growth
public import SX.Short.Tests.Strip
public import SX.Short.Tests.Fresh

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Sites Cavity History

structure ShortFrame {s : ShortScope} {n : ℕ} (x : ShortCase s n) where
  m : ℕ
  hm : 0 < m
  size : x.D.N = m+1
  ht : x.D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock x.D
  T : ShortTieCharts x.D
  ready : ShortTieReady x.D m hm ht hc T

structure ShortRun {s : ShortScope} {n : ℕ} (x : ShortCase s n) (Z : Type) [MeasurableSpace Z] where
  ζ : Measure Level
  χ : Measure Z
  o : Z → ℝ
  q : Z → Level
  j : ℕ
  clip : Bool
  mixed : Bool
  later : Bool

namespace ShortRun
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z)

abbrev t := rankMark u.ζ 0 ∘ u.o
abbrev δ := shortClockGap x.D u.ζ u.o x.r x.A
abbrev p (m : ℕ) (b : Bool) := rankMark u.ζ (upperChoiceShift x.r x.A m b) ∘ u.o
abbrev seed : ℕ := if u.mixed then 2 else 1
abbrev S := if u.mixed then x.H*x.W else if u.clip then x.H else x.W
abbrev Θ : ℝ := if u.mixed then x.H else 1
abbrev len (w : Word) := w.length+u.seed

structure Valid : Prop where
  finite : IsFiniteMeasure u.ζ
  listFinite : IsFiniteMeasure u.χ
  caps : ∃ b, x.Caps u.ζ u.j b
  growth : ShortGrowthList u.ζ u.χ u.o u.q x.W
  scheduled : u.χ.map u.o ≤ scheduledRankLaw u.ζ x.r x.A x.d u.j
  shape : (u.mixed → u.clip) ∧ (u.later → u.mixed)
  spans : ∀ᵐ z ∂u.χ, u.q z ≤ u.t z ∧
    (u.t z:ℝ)-u.q z ≤ x.H ∧ (varianceMap x.D (u.t z):ℝ)-varianceMap x.D (u.q z) ≤ x.H ∧
    (freeMeasure x.D).real (Icc (u.q z) (u.t z)) ≤ x.H

def offsets (w : Word) (i : Fin (u.len w)) : Option ℝ :=
  if i.val < u.seed then (if u.later && decide (i.val = 1) then some 0 else none)
  else (upperHistoryShifts x.r x.A w).reverse[i.val-u.seed]?

def last (w : Word) : Option ℝ :=
  match w with
  | [] => if u.later then some 0 else none
  | b::v => some (upperChoiceShift x.r x.A v.length b)

def past (w : Word) (z : Z) (i : Fin (u.len w)) :=
  rankHistoryMark u.ζ u.o u.q (u.offsets w i) z
def base (w : Word) := rankHistoryMark u.ζ u.o u.q (u.last w)
def lower (w : Word) (z : Z) : JointTimes (u.len w) := (u.past w z,u.base w z)
def upper (w : Word) (b : Bool) (z : Z) : JointTimes (u.len w) := (u.past w z,u.p w.length b z)

def raw (f : ShortFrame x) (w : Word) (z : Z) : JointTest (u.len w) x.D.N :=
  (shortGrowthViews x.D f.ht.1 (u.lower w z) f.m u.seed u.clip false x.H x.W ((ell x.D.N)^32)).1
def centered (f : ShortFrame x) (w : Word) (z : Z) :=
  shortTieCenter x.D f.ht.1 (u.lower w z) (u.raw f w z)
def value (f : ShortFrame x) (w : Word) (z : Z) :=
  f.T.slope (u.len w) (u.lower w z,u.raw f w z)
def moving (f : ShortFrame x) (w : Word) (z : Z) :=
  shortTieVariation x.D f.hc f.T (u.past w z) (u.raw f w z)
    (u.base w z) (u.p w.length false z) (u.p w.length true z) / u.δ w.length z

def entry (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  f.T.terms (u.len w) (u.upper w b z,u.centered f w z)
def moment (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
    (timesOverlap (u.centered f w z) (none,false) (none,true))
def left (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  multiplierGap x.D (u.p w.length b z) * u.moment f w b z
def correction (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  let p := u.p w.length b z
  (multiplierGap x.D p-oneSpinGap x.D p)*u.moment f w b z
def mixedError (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  shortTieError x.D f.T (u.len w) (u.upper w b z,u.centered f w z)
def rest (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  u.moment f w b z - ∑ i, u.entry f w b z i
def fresh (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) (a : ℕ) :=
  shortFreshTerm x.D f.ht.1 (CompactRow.ofTrial x.D f.hm f.ht f.hc)
    (u.upper w b z) (u.centered f w z) a
def refTerm (f : ShortFrame x) (w : Word) (z : Z) :=
  u.fresh f w false z 3 + u.fresh f w false z 4
def cubic (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  u.entry f w b z 6 + u.entry f w b z 7 + u.rest f w b z + u.correction f w b z - u.refTerm f w z
def zeroDiff (f : ShortFrame x) (w : Word) (z : Z) :=
  u.entry f w true z 3 - u.entry f w false z 3

def Dm (k m : ℕ) := (2:ℝ)^(k*(m+1)^2)*shortEnvelope x.A u.j
def E := x.r^3*x.A*(shortDyadic u.j)^2
def unscaled (k m : ℕ) := u.Dm k m*u.E/32
def scaled (k m : ℕ) :=
  if m = 0 then (k:ℝ)*shortPolynomial u.j*u.Θ*x.r^3*x.A^(-(1/50:ℝ))/u.S
  else u.Dm k m*x.r^2/4

def Cost (a : Z → ℝ) (B : ℝ) := Integrable a u.χ ∧ listAbs u.χ a ≤ B

def MovingPrice (f : ShortFrame x) (w : Word) (k : ℕ) : Prop :=
  u.Cost (u.moving f w) (u.scaled k w.length)

end ShortRun

def ShortAlong (P : ∀ {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z], ShortRun x Z → ShortFrame x → Word → ℕ → Prop) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope),
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    ∀ u : ShortRun x Z, u.Valid → ∀ (f : ShortFrame x) (w : Word), w.length ≤ x.d → P u f w k

structure ShortInputs : Prop where
  norm : NormalizeStatement
  exp : ExpandStatement
  move : MoveStatement
  err : JointErrorsStatement
  growth : ShortGrowthStatement
  strip : ShortStripProbeStatement
  direction : ShortDirectionProbeStatement

def ShortMovingStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => u.MovingPrice f w k)

end
end SKSharp
