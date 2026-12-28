module
public import SX.Long.Statements.Common

@[expose] public section
open MeasureTheory SKUpper

namespace SKSharp.Long
noncomputable section
open UpperFlank

def GenerationStatement : Prop :=
  Inputs (Across fun d t =>
    Integrable d.linear d.π ∧ Integrable d.quadratic d.π ∧ Integrable d.remaining d.π ∧
      LongSignedPrices d.D d.η d.A d.H d.B (4*t) 0 d.π d.linear d.quadratic d.remaining)

end
end SKSharp.Long
