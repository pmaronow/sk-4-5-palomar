module
public import SKUpper.Definitions.Response

@[expose] public section

noncomputable section

open MeasureTheory Set
namespace SKUpper

def windowCoreLevel (πminus πplus : ProbabilityMeasure Level) (l : Level) : Prop :=
  (∀ q ∈ (πminus : Measure Level).support, q ≤ l) ∧
  (∀ q ∈ (πplus : Measure Level).support, l ≤ q)

def windowDisplacement (D : Trial) (l q : Level) (z : Sample D) : ℝ :=
  let scale := (Real.sqrt (D.N : ℝ))⁻¹
  ‖scale • spinMean D l z.1 - scale • spinMean D q z.1‖ ^ 2

def windowFlankDistance (D : Trial) (π : Measure Level) (l : Level) (z : Sample D) : ℝ :=
  ∫ q, windowDisplacement D l q z ∂π

end SKUpper
