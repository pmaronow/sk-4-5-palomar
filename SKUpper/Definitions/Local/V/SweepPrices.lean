module
public import SKUpper.Definitions.Local.V.SweepHierarchy
public import SKUpper.Definitions.Response

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def SweepLagPrices (D : Trial) (K : Constants D.β) (i : ℕ) (path : List Core)
    (π : ProbabilityMeasure Level) (r J : ℝ) (bound : Core → ℝ)
    (choice : ℕ → SweepLagChoice) : Prop :=
  1 ≤ J ∧ (2 * sweepLagLength D K i 0)⁻¹ ≤ J ∧
  ∀ j ≤ sweepLastLag D K i,
    let A := choice j
    A.On D K i j path π ∧ SweepClockOn D K i (.resolved j) π ∧
    (if A.depth + 2 = path.length then
      bound A.ancestor / (bandScale D.N D.ρ * r)
    else bound A.ancestor / sweepLagLength D K i j) ≤ J

def sweepTermSquare (D : Trial) (K : Constants D.β) (i : ℕ) (term : SweepLagTerm)
    (projected : Bool) (π : Measure Level) (z : Sample D) : ℝ :=
  ∫ q, sweepDotSquare D projected q z (sweepDirection D K i term q z) ∂π

def SweepPinFailure (D : Trial) (π : ProbabilityMeasure Level) (r b : ℝ) : Set (Sample D) :=
  {z | b^2 < pinEnergy D r π z ∨ b^2 < |windowScore D π z - windowSelf D π z|^2}

end SKUpper
