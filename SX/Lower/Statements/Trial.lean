module
public import SX.Lower.Interface
public import SX.Errors.Interface
public import HeatShiftPanelErrors
public import HeatShiftPanelFixed
public import HeatCubicScalarWeight
public import HeatCubicRate

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork

structure Parameters where
  β : ℝ
  hβ : 1 < β
  J : Core β
  A : ℝ
  hA : 0 < A

def Parameters.η (P : Parameters) : ℝ := (P.J.c-P.J.a)/8192

structure Sample (P : Parameters) where
  b : ℝ
  n : ℕ
  hb : 1 ≤ b
  hn : 2 ≤ n
  D : Trial
  hN : D.N = n
  hβ : D.β = P.β
  hρ : D.ρ = radius n ^ 2
  hs : D.s = (radius n ^ 4 / b ^ 10) / P.β
  signs : Fin (countTiles P.J (radius n * b^4)) → Bool
  formula : Formula D.profile (P.J.spreadCDF D.s (radius n/b^3))
    (tileLeft P.J (radius n*b^4)) (radius n*b^4) (1/b^11) signs
  small : defect D ≤ P.A * (radius n/b^3)^2
  d : ℕ
  tail : 1/(2:ℝ)^(d^3) ≤ radius n^10
  least : ∀ i < d, radius n^10 < 1/(2:ℝ)^(i^3)
  fit : 2 * shift (radius n) d ≤ P.η
  ht : D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock D
  mass : VarianceClockMassTransport D

variable {P : Parameters}

def Along (P : Parameters) (p : Sample P → Prop) : Prop :=
  ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ X : Sample P, X.b = b → X.n = n → p X

def Uniform (p : ∀ {P : Parameters}, Sample P → ℕ → Prop) : Prop :=
  ∀ P : Parameters, ∃ C : ℕ, Along P (fun X => p X C)

namespace Sample
variable (X : Sample P)

def r := radius X.n
def L := X.r * X.b^4
def m := countTiles P.J X.L
def t : Fin X.m → ℝ := tileLeft P.J X.L
def S := retainedSet X.D P.J X.t X.L X.r P.η
def cell (i : Fin X.m) := Ioc (X.t i) (X.t i + X.L)
def region := retainedRegion X.D P.J X.t X.L X.r P.η
def χ : Measure ℝ := volume.restrict X.region
def square : Measure (ℝ × ℝ) :=
  ∑ i ∈ X.S, ENNReal.ofReal X.L⁻¹ •
    (volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))
def W := slopeCost X.D X.t X.L X.S
def Q := CompactRow.ofTrial X.D (show 0 < X.n - 1 by have := X.hn; omega) X.ht X.hc

def offset : History.Word → Bool → ℝ
  | [], _ => 0
  | _ :: s, e => if e then 2*shift X.r s.length else shift X.r s.length

def width : History.Word → ℝ
  | [] => X.r
  | _ :: s => LowerFork.width X.r s.length

def offsets : (s : History.Word) → Fin s.length → ℝ
  | [] => Fin.elim0
  | e :: s => Fin.snoc (offsets s) (X.offset s e)

def widths : (s : History.Word) → Fin s.length → ℝ
  | [] => Fin.elim0
  | _ :: s => Fin.snoc (widths s) (X.width s)

def past (s : History.Word) (x : ℝ) := fun i => translatedMark (X.offsets s i) x
def mark (s : History.Word) (e : Bool) (x : ℝ) := translatedMark (X.offset s e) x
def times (s : History.Word) (e : Bool) (x : ℝ) : JointTimes s.length :=
  (X.past s x, X.mark s e x)

def prev {k N : ℕ} (w : JointName (k+1) → Configuration N) (a : JointName k) :=
  w (a.1.map Fin.castSucc, a.2)

def extend (s : History.Word) (e : Bool) (x : ℝ) (G : JointTest s.length X.D.N) :
    JointTest (e::s).length X.D.N := fun w =>
  G (prev w) * ((overlap X.D.N (w (some (Fin.last s.length),false))
    (w (some (Fin.last s.length),true)) - expectedSelfOverlap X.D (X.mark s e x)) / X.width s)

def average (s : History.Word) (e : Bool) (x : ℝ) (G : JointTest (e::s).length X.D.N) :=
  jointExpect X.D X.ht.1 (jointTree (X.past (e::s) x, X.mark s e x)) G

def test : (s : History.Word) → ℝ → JointTest s.length X.D.N
  | [], _ => fun _ => 1
  | e::s, x =>
    let F := X.extend s e x (test s x)
    fun w => F w - X.average s e x F

def terms (s : History.Word) (e : Bool) (x : ℝ) :=
  jointTerms X.D X.ht.1 X.Q (Finset.range 4) 3 (X.times s e x) (X.test s x)

def slot (s : History.Word) (i : Fin 8) (e : Bool) (x : ℝ) := X.terms s e x i

def slope (s : History.Word) (e : Bool) (x : ℝ) :=
  jointSlope X.D X.ht.1 X.Q (X.test (e::s) x) (none,false) (none,true)
    (jointPast (X.past (e::s) x)) (X.mark s e x)

def Z : History.Word → ℝ → ℝ
  | [] => X.slope [] false
  | e::s => X.slope (s ++ [false]) e

end Sample
end
end SKSharp.Low
