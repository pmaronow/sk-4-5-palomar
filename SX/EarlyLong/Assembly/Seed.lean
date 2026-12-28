module
public import SX.EarlyLong.Statements.Seed

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank

theorem meanSign_of_parts (readout : SeedReadoutStatement) (expansion : SeedExpansionStatement) :
    MeanSignTestStatement := by
  intro norm exp s q hq P hP
  have hx := expansion exp.2.2.2.1 s q hq (readout exp.2.2.1 s q hq)
  have h := norm.1 s.D s.m s.hm s.size s.time (WeakClock.of_upper s.clock) s.transport
  have hn := (h.2.2.2.2.2.2.2.2 q hq.2).2.2.2
  unfold earlyCorrectedMean Site.error Site.thermal
  linarith only [hn,hx,hP]

theorem thermal_of_parts (ordered : OrderedTraceStatement) (parity : SeedParityStatement)
    (binary : SeedBinaryStatement) (trace : SeedTraceStatement)
    (predictor : SeedPredictorStatement) (band : SeedBandStatement) :
    ThermalStatement := by
  intro β hβ R far _ hf
  obtain ⟨C,hC,hPoint⟩ := binary parity β hβ
  obtain ⟨T,hT,hMom⟩ := closedMomentInputs.thermal.2 β (zero_lt_one.trans hβ)
  let c := max 1 (max T (C * (2 + far) * T))
  have hc : 1 ≤ c := le_max_left _ _
  have ht : T ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcoeff : C * (2 + far) * T ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨c,hc,Eventually.of_forall fun _ x _ => ?_⟩
  have hp := predictor β R far x
  have hm := trace ordered x.s x.η
    (x.dom.trans (Measure.restrict_mono (fun _ h => h.2) le_rfl)) 5
  have hThermal : AEStronglyMeasurable x.s.thermal x.η := hm.sub hp
  have hTrace := (hMom x.s.D x.temp x.cmp.1).2 _ (Geometry.bandValue_pos x.s.D x.i)
  have h := band β R far hf x C (T*x.s.L^T) hC hThermal (hPoint x.s x.temp) hTrace
  refine ⟨⟨h.1,h.2.trans ?_⟩,hp⟩
  have hL : 1 ≤ x.s.L := upperLogSize_ge_one _
  apply div_le_div_of_nonneg_right _ (Energy.clockMass_pos x.s.D x.s.time.1).le
  rw [← mul_assoc]
  exact mul_le_mul hcoeff (Real.rpow_le_rpow_of_exponent_le hL ht)
    (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hc)

theorem seed_of_leaves (expand : ExpandStatement) (errors : JointErrorsStatement)
    (readout : SeedReadoutStatement) (expansion : SeedExpansionStatement)
    (mask : SeedMaskStatement) (binary : SeedBinaryStatement) (trace : SeedTraceStatement)
    (predictor : SeedPredictorStatement) (band : SeedBandStatement) : SeedStatement :=
  ⟨meanSign_of_parts readout expansion, mask,
    thermal_of_parts expand.2.2.2.2 errors.2.2.2.2.1 binary trace predictor band⟩

end
end SKSharp.EL
