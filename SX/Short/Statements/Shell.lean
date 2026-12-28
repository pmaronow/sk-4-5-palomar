module
public import SX.Short.Statements.Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open History SKSharp.Path

namespace ShortCase
variable {s n} (x : ShortCase s n)

def radiusV := x.r*(x.A*x.v)^(-(1/3:ℝ))
def rMoment (p : ℝ) (q : Level) :=
  ∫ z, |centeredOverlap x.D q z|^p ∂replicaLaw x.D q

def lowShell (ν : Measure Level) (k : ℕ) :=
  ∀ p ∈ ({194/65,8/3} : Finset ℝ),
    ShortBill ν (x.rMoment p) ((k:ℝ)*x.v*x.radiusV^p*x.A^(1/20:ℝ))
end ShortCase

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z)
def Shell (w : Word) (k : ℕ) :=
  ShortBill x.η₀ (x.rMoment (97/32))
    ((k:ℝ)*x.v*x.radiusV^(97/32:ℝ)*x.A^(1/5:ℝ)) ∧
  x.lowShell x.η₀ k ∧
  ∃ F : Set Level, MeasurableSet F ∧ (∀ᵐ z ∂u.χ, u.window w z ⊆ F) ∧
    x.lowShell ((freeMeasure x.D).restrict F) k
end ShortRun

def ShortShellStatement : Prop := ShortAlong (fun u _ w k => u.Shell w k)
end
end SKSharp
