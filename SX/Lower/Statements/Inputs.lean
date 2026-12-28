module
public import SX.Lower.Statements.Trial

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork

structure Shared : Prop where
  norm : NormalizeStatement
  expand : ExpandStatement
  move : MoveStatement
  errors : JointErrorsStatement

def Bill {T : Type} [MeasurableSpace T] (μ : Measure T) (f : T → ℝ) (K : ℝ) :=
  Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ K

def depth (s : History.Word) := s.length - 1
def row (s : History.Word) : History.Word := s ++ [false]

variable {P : Parameters}
namespace Sample
variable (X : Sample P)

def Y (s : History.Word) (e : Bool) (x : ℝ) :=
  jointExpect X.D X.ht.1 (jointTree (X.times s e x)) (X.test s x)

def obs (s : History.Word) (e : Bool) (x : ℝ) :=
  jointExpect X.D X.ht.1 (jointTree (X.times s e x))
    (timesOverlap (X.test s x) (none,false) (none,true))

def left (s : History.Word) (e : Bool) (x : ℝ) :=
  oneSpinGap X.D (X.mark s e x) *
    (X.obs s e x - expectedSelfOverlap X.D (X.mark s e x)*X.Y s e x)

def rest (s : History.Word) (e : Bool) (x : ℝ) :=
  X.obs s e x - ∑ i, X.terms s e x i

def mixed (s : History.Word) (e : Bool) (x : ℝ) :=
  X.slot s 4 e x - blend X.D * X.width s * X.slope s e x

def charge (s : History.Word) (i : Fin s.length) (x : ℝ)
    (w : JointName s.length → Configuration X.D.N) :=
  (overlap X.D.N (w (some i,false)) (w (some i,true)) -
    expectedSelfOverlap X.D (X.past s x i)) / X.widths s i

def atSize (N : ℕ) : (s : History.Word) → ℝ → JointTest s.length N
  | [], _ => fun _ => 1
  | e::s, x => fun w =>
    atSize N s x (prev w) * ((overlap N (w (some (Fin.last s.length),false))
      (w (some (Fin.last s.length),true)) - expectedSelfOverlap X.D (X.mark s e x)) / X.width s)
    - X.average s e x (X.extend s e x (X.test s x))

structure Geo (C : ℕ) : Prop where
  tiling : Tiling P.J X.t X.L
  finite : IsFiniteMeasure X.χ
  mass_le : X.χ.real univ ≤ 1
  fits : Sides.Fits X.r X.d P.η
  buf : Real.sqrt (3*X.r) ≤ P.η
  design : ∃ B M, Design X.D P.J X.t B M X.L (1/X.b^11) (X.r/X.b^3)
  supp : ∀ x ∈ X.region, ∀ z ∈ Icc x (x+2*shift X.r X.d),
    z ∈ Ioo P.J.a P.J.c ∧ Path.level z ∈ freeSupport X.D ∧
      clock X.D X.D.profile z ∈ Ioo P.J.a P.J.c
  localMoment : ∀ j ≤ X.d, ∀ u w, Sides.Stage X.r j u w → ∀ x ∈ X.region,
    ∀ k : ℕ, 2 ≤ k → Path.replicaMoment X.D (translatedMark u x) w k ≤
      ((2:ℝ)^C * (k:ℝ)^7)^k
  scalar : ∃ v, 0 < v ∧ TrialScalarControl X.D P.J (X.r/X.b^3) X.r (2^C) v
  density : ∀ a b : ℝ, P.J.a ≤ a → a ≤ b → b ≤ P.J.c →
    cdf X.D b - cdf X.D a ≤ 2^C*(b-a)

structure Charts : Prop where
  strict : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    X.times s e x ∈ jointDomain X.D s.length (· < ·)
  stages : ∀ s : History.Word, depth s ≤ X.d →
    (∀ i, Sides.Stage X.r (depth s) (X.offsets s i) (X.widths s i)) ∧
    (∀ e, Sides.Stage X.r (depth s) (X.offset s e) (X.width s))
  gap : ∀ s : History.Word, depth s ≤ X.d →
    StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false
  ignore : ∀ s x, IgnoresMovingPair (D := X.D) (X.test s x) (none,false) (none,true)
  constant : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    X.Y s e x = if s = [] then 1 else 0
  bounded : ∀ s, ∃ M : ℝ, ∀ x w, |X.test s x w| ≤ M
  continuous : ∀ s : History.Word, depth s ≤ X.d → ∀ w, ContinuousOn (fun x => X.test s x w) X.region
  cast : ∀ s x, Casts X.D (show X.D.N = X.n - 1 + 1 by rw [X.hN]; have := X.hn; omega)
    (X.atSize (X.n - 1 + 1) s x) (X.test s x) ∧ Invariant (X.atSize (X.n - 1 + 1) s x)
  regular : ∀ s : History.Word, depth s ≤ X.d → ∀ i e, Integrable (X.slot s i e) X.χ

structure Moments (C : ℕ) : Prop where
  envelope : ∀ s : History.Word, depth s ≤ X.d → ∀ x ∈ X.region, ∀ w,
    |X.test s x w| ≤ Sides.price (depth s) C * ∏ i, (1+|X.charge s i x w|)
  high : ∀ s : History.Word, depth s ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ k : ℕ, 1 ≤ k → k ≤ 64 →
      jointExpect X.D X.ht.1 (jointTree (X.times s e x)) (fun w => |X.test s x w|^k) ≤
        Sides.price (depth s) C

def Thermal (C : ℕ) : Prop :=
  ∀ s : History.Word, depth s ≤ X.d → ∀ e, ∀ j ≤ X.d, ∀ u w, Sides.Stage X.r j u w →
    depth s ≤ j → ∀ k : ℕ, k ≤ 2 →
    Energy.WordThermalPrice X.D X.χ (translatedMark u)
      (fun x => jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z|^k))
      (Sides.price j C * X.r^3)

def Absolute (f : History.Word → Bool → ℝ → ℝ) (C : ℕ) :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e,
    Bill X.χ (f s e) (Sides.price (depth s) C * X.r^3)

def Difference (f : History.Word → Bool → ℝ → ℝ) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d →
    Bill X.χ (History.increment (f (row s))) (Sides.price s.length C * X.r^3)

end Sample

def GeometryStatement : Prop := Uniform fun X C => X.Geo C
def ChartsStatement : Prop := ∀ P, Along P Sample.Charts
def MomentsStatement : Prop := Uniform fun X C => X.Moments C
def ThermalStatement : Prop := Uniform fun X C => X.Thermal C

structure Inputs : Prop where
  shared : Shared
  geo : GeometryStatement
  charts : ChartsStatement
  moments : MomentsStatement
  thermal : ThermalStatement

def RestorationStatement : Prop := Uniform fun X C => X.Absolute X.rest C
def TerminalStatement : Prop := Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d →
  History.Paid X.t X.L X.S (X.Z s) (Sides.price s.length C)
def MovingStatement : Prop := Uniform fun X C => ∀ s : History.Word, s.length < X.d →
  History.Paid X.t X.L X.S
    (History.moving X.D X.r X.Z s.length s (X.slot (row s) 1))
    (Sides.price s.length C * X.r^3)
def LeftStatement : Prop := Uniform fun X C => ∀ s : History.Word, s.length < X.d →
  ∀ e, Bill X.χ (X.left (row s) e) (X.r * (Sides.price s.length C * (X.r^2+X.W)))
def OffStatement : Prop := Uniform fun X C => X.Difference (fun s => X.slot s 3) C

end
end SKSharp.Low
