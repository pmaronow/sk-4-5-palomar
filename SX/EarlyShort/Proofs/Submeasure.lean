module
public import SX.EarlyShort.Statements.Rank
public import UNativeLongKeep

namespace SKSharp.EarlyShort.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank

public theorem Submeasure : SKSharp.ESSubmeasureStatement := by
  unfold SKSharp.ESSubmeasureStatement
  intro O D top i far U b ζ hζ
  have hI : ζ ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior) :=
    hζ.trans b.interior
  have hFree : ζ ≤ freeMeasure D := hI.trans Measure.restrict_le_self
  have hBand : ζ ≤ (freeMeasure D).restrict (cdfBand D i) :=
    hI.trans (Measure.restrict_mono (fun _ h => h.1.1) le_rfl)
  have hS : MeasurableSet (hardNear D i far ∩ physicalInterior) :=
    (hardNear_measurable b.clock i far).inter (measurable_subtype_coe measurableSet_Ioo)
  have hSae : ∀ᵐ q ∂ζ, q ∈ hardNear D i far ∩ physicalInterior :=
    ae_mono hI (ae_restrict_mem hS)
  have hsupp : ∀ᵐ q ∂ζ, q ∈ (freeMeasure D).support :=
    ae_mono hFree Measure.support_mem_ae
  have hret : ∀ᵐ q ∂ζ, q ∈ closedBand D top (D.ρ/hardStart D.N) (bandValue D.s i) ∧
      BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard U :=
    ae_mono hζ b.retained
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  exact
    { finite := isFiniteMeasure_of_le (freeMeasure D) hFree
      density := hζ.trans b.density
      band := hBand
      near := hSae.mono fun q hq => hq.1
      carrier := (hsupp.and hSae).mono fun q hq => ⟨hq.1, hq.2.2, hq.2.1.1.2.1⟩
      closed := hret.mono fun q hq => hq.1
      good := hret.mono fun q hq => hq.2 }

end SKSharp.EarlyShort.Proofs
