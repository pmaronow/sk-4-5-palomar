module

public import SX.Short.Statements.Shell
public import UPhysicalTailBins
public import UShortTail
public import EnergyRoughThermal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open History SKSharp.Path

namespace Shell

abbrev Rule := {s : ShortScope} → {n : ℕ} → ShortCase s n → ℕ → Prop

def Uniform (P : Rule) : Prop :=
  ∀ s : ShortScope, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ x : ShortCase s n, (k:ℝ) ≤ x.A → ∀ _ : ShortFrame x, P x k
def Step (P Q : Rule) : Prop :=
  ∀ (s : ShortScope) (j : ℕ), ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ x : ShortCase s n, (k:ℝ) ≤ x.A → ∀ _ : ShortFrame x, P x j → Q x k
def both (P Q : Rule) : Rule := fun x k => P x k ∧ Q x k

variable {s n} (x : ShortCase s n)

def low : Finset ℝ := {194/65,8/3}
def ν := (freeMeasure x.D).restrict (cdfBand x.D x.i)
def L := 1+Real.log x.A
def depth := ⌈Real.logb 2 (1/x.radiusV)⌉₊
def y (i : ℕ) := x.radiusV*(2:ℝ)^i
def predictor (p : ℝ) (q : Level) := ∫ ω, |centeredSelf x.D q ω|^p ∂physicalLaw x.D
def bins (i : ℕ) := 1+2*(12*s.C*x.v)/y x i
def binCost (i : ℕ) :=
  256*bins x i/(x.M*x.v)*Real.log (1+(ν x).real univ*(y x i)^2*(x.M*x.v)/(16*bins x i))
def weight (p : ℝ) (i : ℕ) := (2*y x i)^(p-2)
def highCost (a b : ℝ) := a^(31/32:ℝ) * b^(1/32:ℝ)

structure Base : Prop where
  trial : MomentTrial x.D
  temp : x.D.β = s.β
  beta : 1 ≤ x.D.β
  pos : 0 < x.v
  rad : x.radiusV ∈ Ioc (0:ℝ) 1
  scale : x.M*x.v = s.β^2/x.radiusV^3
  time : x.M = s.β^2*x.A/x.r^3
  cover : x.η₀ ≤ ν x
  mass : (ν x).real univ ≤ 2*x.v
  range : ∀ᵐ q ∂ν x, expectedSelfOverlap x.D q ≤ 12*s.C*x.v
  endpt : 1 ≤ y x (depth x)
  small : ∀ i < depth x, y x i ≤ 1

def base : Rule := fun x _ => Base x
def rates : Rule := fun x _ =>
  (∀ p ∈ low, ((depth x:ℝ)+logSize x.D.N+1)^2 * x.radiusV^3 ≤ x.v*x.radiusV^p) ∧
  (L x)^2 ≤ x.A^(1/25:ℝ) ∧ x.W ≤ x.radiusV*x.A^(37/30:ℝ)

def comparison : Rule := fun x _ =>
  (∀ p ∈ insert (97/32:ℝ) low, Integrable (x.rMoment p) (ν x)) ∧
  ∀ p ∈ low, Integrable (predictor x p) (ν x) ∧ ∀ q,
    x.rMoment p q ≤ 8*(predictor x p q + physicalThermalSquare x.D q)

def binsPaid : Rule := fun x _ =>
  ∀ i < depth x, ShortBill (ν x) (physicalSquareShellAt x.D (y x i)) (binCost x i)

def dyadic : Rule := fun x k =>
  ∀ p ∈ low, ∀ i < depth x,
    weight x p i * binCost x i ≤ (k:ℝ)*(i+1:ℝ)*
      (x.radiusV^3+x.v*x.radiusV^p*((2:ℝ)^(p-3))^i)

def summed : Rule := fun x k =>
  ∀ p ∈ low, (∑ i ∈ Finset.range (depth x), weight x p i * binCost x i) ≤
    (k:ℝ)*x.v*x.radiusV^p

def selfPaid : Rule := fun x k =>
  ∀ p ∈ low, ShortBill (ν x) (predictor x p) ((k:ℝ)*x.v*x.radiusV^p)

def thermal : Rule := fun x k =>
  ShortBill (ν x) (physicalThermalSquare x.D) ((k:ℝ)*(logSize x.D.N)^2*x.radiusV^3)

def transferred : Rule := fun x k => x.lowShell x.η₀ k ∧ x.lowShell (ν x) k

def trimmed : Rule := fun x k =>
  ShortBill x.η₀ (x.rMoment 3) ((k:ℝ)*(L x)^2/x.M) ∧
  ShortBill x.η₀ (x.rMoment 4) ((k:ℝ)*x.v*x.W^4)

def interpolated : Rule := fun x k =>
  ShortBill x.η₀ (x.rMoment (97/32))
    (highCost ((k:ℝ)*(L x)^2/x.M) ((k:ℝ)*x.v*x.W^4))

def high : Rule := fun x k =>
  ShortBill x.η₀ (x.rMoment (97/32)) ((k:ℝ)*x.v*x.radiusV^(97/32:ℝ)*x.A^(1/5:ℝ))

def ShellBaseStatement : Prop := Uniform base
def ShellRatesStatement : Prop := Step base rates
def ShellComparisonStatement : Prop := Step base comparison
def ShellBinsStatement : Prop := Step base binsPaid
def ShellDyadicStatement : Prop := Step base dyadic
def ShellSumStatement : Prop := Step (both rates dyadic) summed
def ShellPredictorStatement : Prop :=
  Step (both (both base comparison) (both binsPaid summed)) selfPaid
def ShellThermalStatement : Prop := Step base thermal
def ShellTransferStatement : Prop :=
  Step (both (both (both base rates) comparison) (both selfPaid thermal)) transferred
def ShellTrimStatement : Prop := TwigMomentsStatement → Step base trimmed
def ShellInterpolateStatement : Prop := Step (both (both base comparison) trimmed) interpolated
def ShellHighStatement : Prop := Step (both (both base rates) interpolated) high
def ShellWindowStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ w : Word, u.Stage w → Base x →
      MeasurableSet (cdfBand x.D x.i) ∧ ∀ᵐ z ∂u.χ, u.window w z ⊆ cdfBand x.D x.i

end Shell
end
end SKSharp
