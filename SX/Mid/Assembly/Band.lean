module
public import SX.Mid.Statements.Band

@[expose] public section

open MeasureTheory SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

theorem midBand_of_parts (keep : MidRestrictionStatement)
    (meanRange : MidMeanRangeStatement) (cells : MidRegularCellsStatement) :
    MidBandStatement := by
  intro D i far Creg hfar hreg trial cut
  have s := keep D i far trial.clock cut
  have hs : ∀ᵐ q ∂(freeMeasure D).restrict (nativeLongKeep D i far),
      q ∈ hardNear D i far ∩ freeSupport D :=
    s.supported.mono fun q hq => (s.point q hq).1.1
  exact ⟨s, meanRange D i far _ trial.moment.1 trial.time.2.2 hs,
    cells D i far Creg hfar hreg trial s⟩

end
end SKSharp
