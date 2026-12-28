module
public import SX.EarlyShort.Statements.Band

namespace SKSharp.EarlyShort.Proofs

open MeasureTheory Set SKUpper

public theorem Restriction : SKSharp.ESRestrictionStatement := by
  intro O D top i far U r A W v η

  have hη : η = (UpperFlank.coarseRetainedBand O D top A W i U).restrict
      (hardNear D i far) := rfl

  have hcoarse : η ≤ UpperFlank.coarseRetainedBand O D top A W i U := by
    rw [hη]
    exact MeasureTheory.Measure.restrict_le_self

  have htrim : UpperFlank.coarseRetainedBand O D top A W i U ≤
      UpperFlank.trimmedMeasure (UpperFlank.baseBand O D top A i) W
        (W / UpperFlank.flankFactor A v) :=
    UpperFlank.coarseRetainedBand_le

  have hbase : UpperFlank.trimmedMeasure (UpperFlank.baseBand O D top A i) W
      (W / UpperFlank.flankFactor A v) ≤ UpperFlank.baseBand O D top A i :=
    MeasureTheory.Measure.restrict_le_self
  have hbaseFine := (UpperFlank.baseBand_le O D top A i).1
  have hbaseFree := (UpperFlank.baseBand_le O D top A i).2

  have hpre : UpperFlank.coarseRetainedBand O D top A W i U ≤
      (freeMeasure D).restrict (cdfBand D i) :=
    htrim.trans (hbase.trans hbaseFree)

  have hnear : η ≤ (freeMeasure D).restrict (hardNear D i far) := by
    rw [hη]
    calc (UpperFlank.coarseRetainedBand O D top A W i U).restrict (hardNear D i far)
        ≤ ((freeMeasure D).restrict (cdfBand D i)).restrict (hardNear D i far) :=
          MeasureTheory.Measure.restrict_mono le_rfl hpre
      _ = (freeMeasure D).restrict (hardNear D i far) :=
          MeasureTheory.Measure.restrict_restrict_of_subset (fun q hq => hq.1)
  refine ⟨?_, ?_, ?_, hnear⟩
  · exact hcoarse.trans htrim
  · exact hcoarse.trans (htrim.trans hbase)
  · exact hcoarse.trans (htrim.trans (hbase.trans hbaseFine))

end SKSharp.EarlyShort.Proofs
