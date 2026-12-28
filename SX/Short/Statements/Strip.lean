module
public import SX.Short.Tests.Strip

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

def ShortStripListStatement : Prop := ShortStripProbeStatement
def ShortStripScaleStatement : Prop := ShortDirectionProbeStatement

end
end SKSharp
