module
public import SX.EarlyShort.Statements.Band
public import UActualClock

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

theorem esBandOfParts (line : ESLineStatement) (cut : ESRestrictionStatement)
    (retain : ESRetentionStatement) : ESBandStatement := by
  intro n β ρ hn hρ ht O hO μ hp D A hEarly top i far U hv
  have hN : D.N = n := hO.1
  have hTime : D.ρ = ρ := hO.2.2.1
  have hStart : hardStart O.N ≤ O.ρ := by rwa [hO.1,hO.2.2.1]
  obtain ⟨clock,mass⟩ := trialCenterClock O D hStart (hN.symm ▸ hn) (hTime.symm ▸ ht) hp
  obtain ⟨hWidth,hFine⟩ := line n β ρ hn hρ O hO μ hp hEarly (bandValue D.s i) hv
  obtain ⟨hTrim,hBase,hLine,hNear⟩ := cut O D top i far U
  obtain ⟨hInterior,hMem⟩ := retain O D top i far U clock mass hBase hNear
  exact ⟨clock,mass,hWidth,hTrim,hLine.trans hFine,hInterior,hMem⟩

end
end SKSharp
