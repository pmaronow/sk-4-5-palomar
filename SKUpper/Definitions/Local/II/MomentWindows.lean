module
public import SKUpper.Definitions.Local.II.MomentData

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def projectedWindowScore (D : Trial) (q : Level) (π : Measure Level) : Sample D → ℝ :=
  physicalProjection D q (fun z => ∫ w, 2 * spinScore D w z - expectedSelfOverlap D w ∂π)

def windowMean (D : Trial) (π : Measure Level) : ℝ :=
  ∫ w, expectedSelfOverlap D w ∂π

end SKUpper
