module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper SKSharp.UpperFlank

private theorem retained_le_cdf (O D : Trial) (top A W : ℝ) (i : ℕ) (s : Finset (ℝ×ℝ)) :
    coarseRetainedBand O D top A W i s ≤ (freeMeasure D).restrict (cdfBand D i) :=
  coarseRetainedBand_le.trans (Measure.restrict_le_self.trans (baseBand_le O D top A i).2)

private theorem retained_le_free (O D : Trial) (top A W : ℝ) (i : ℕ) (s : Finset (ℝ×ℝ)) :
    coarseRetainedBand O D top A W i s ≤ freeMeasure D :=
  (retained_le_cdf O D top A W i s).trans Measure.restrict_le_self

public theorem Original : SKSharp.EL.OriginalStatement := by
  intro β K x
  have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hν₁ := retained_le_cdf x.O x.D x.top x.A x.W x.i x.U
  have hν₂ := retained_le_free x.O x.D x.top x.A x.W x.i x.U

  have hcdf : x.original ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    Measure.restrict_le_self.trans hν₁

  have hnear : x.original ≤ (freeMeasure x.D).restrict (hardNear x.D x.i K.far) :=
    Measure.restrict_mono le_rfl hν₂
  have hinterior : x.original ≤
      (freeMeasure x.D).restrict (hardNear x.D x.i K.far ∩ physicalInterior) :=
    nearInterior_measure_dom x.site.clock x.site.transport hnear

  have hreg : ((freeMeasure x.D).restrict (cdfBand x.D x.i)).real univ ≤ 2 * x.v :=
    x.regular.2.2.2.2.1
  have hmass : x.original.real univ ≤ 2 * x.v := by
    have hu : x.original univ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) univ :=
      hcdf univ
    exact (ENNReal.toReal_mono
      (measure_ne_top ((freeMeasure x.D).restrict (cdfBand x.D x.i)) univ) hu).trans hreg
  exact ⟨hinterior, hcdf, hmass⟩

end SKSharp.EarlyLong.Proofs
