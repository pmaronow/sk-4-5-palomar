module
public import SX.EarlyShort.Statements.Band

namespace SKSharp.EarlyShort.Proofs

open MeasureTheory Set SKUpper

public theorem Retention : SKSharp.ESRetentionStatement := by
  intro O D top i far U A η clock mass hBase hNear
  refine ⟨SKSharp.UpperFlank.nearInterior_measure_dom clock mass hNear, ?_⟩
  have hCDF : Continuous (fun q : Level => cdf D q) := mass.2.2.2.1
  have hClosed : ∀ᵐ q ∂η, q ∈ SKSharp.UpperFlank.closedBand D top A (bandValue D.s i) :=
    (SKSharp.UpperFlank.baseBand_ae O D top A i hCDF).filter_mono (ae_mono hBase)
  have hLe : η ≤ SKSharp.UpperFlank.coarseRetainedBand O D top A
      (SKSharp.UpperFlank.width (radius D.N) A) i U :=
    Measure.restrict_le_self
  have hScalar := (SKSharp.UpperFlank.coarseRetainedBand_ae clock).filter_mono (ae_mono hLe)
  filter_upwards [hClosed, hScalar] with q h1 h2
  exact ⟨h1, h2⟩

end SKSharp.EarlyShort.Proofs
