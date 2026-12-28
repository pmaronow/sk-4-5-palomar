module
public import SKUpper.Statements.II.RestartInnovationParts
public import QuantitativePaper.VectorNoisePathTrajectoryStability
public import QuantitativePaper.VectorNoiseRestartConditional

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper FourPapersCommon
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

def jointRestartNoiseState {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ)
    (q : Level) (z : VectorNoiseInitialData n) (r : ℝ) : Field n :=
  vectorNoiseStatePath (vectorTimeShiftDriftData d (q : ℝ).toNNReal) σ 1 z r

theorem measurable_jointRestartNoiseState {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ) :
    Measurable (fun u : ℝ × (Level × VectorNoiseInitialData n) =>
      jointRestartNoiseState d σ u.2.1 u.2.2 u.1) := by
  let G (a : Level × VectorNoiseInitialData n) (r : ℝ) (x : Field n) :=
    vectorContinuousNoiseDrift (vectorTimeShiftDriftData d (a.1 : ℝ).toNNReal) σ a.2 r x
  have hb (a : Level × VectorNoiseInitialData n) : IsBoundedVectorDrift (G a) d.bound d.spatialLip :=
    bounded_vectorContinuousNoiseDrift (vectorTimeShiftDriftData d (a.1 : ℝ).toNNReal) σ a.2
  have hg : Measurable (fun z : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
      G z.2 z.1.1 z.1.2) := by
    let q (z : (ℝ × Field n) × (Level × VectorNoiseInitialData n)) :=
      (z.2.1 : ℝ).toNNReal + z.1.1.toNNReal
    let p (z : (ℝ × Field n) × (Level × VectorNoiseInitialData n)) := z.2.2.1.1
    let X (z : (ℝ × Field n) × (Level × VectorNoiseInitialData n)) :=
      z.2.2.1.2 + z.1.2 + σ • vectorContinuousNoise z.2.2.2 z.1.1
    have hq : Measurable q :=
      ((continuous_real_toNNReal.comp continuous_subtype_val).measurable.comp (measurable_fst.comp
        measurable_snd)).add (continuous_real_toNNReal.measurable.comp measurable_fst.fst)
    have hp : Measurable p := measurable_snd.snd.fst.fst
    have hx : Measurable X := (measurable_snd.snd.fst.snd.add measurable_fst.snd).add
      ((continuous_vectorContinuousNoise.measurable.comp (measurable_fst.fst.prodMk
        measurable_snd.snd.snd)).const_smul σ)
    exact d.measurable.comp (hq.prodMk (hp.prodMk hx))
  have hPic := VectorIntegralPicard.measurable_uncurry_solution_compProj
    (show 0 ≤ (1 : ℝ) from zero_le_one) (0 : Field n) G hb hg
  have hV : Measurable (fun u : ℝ × (Level × VectorNoiseInitialData n) =>
      σ • vectorContinuousNoise u.2.2.2 u.1) :=
    (continuous_vectorContinuousNoise.measurable.comp (measurable_fst.prodMk measurable_snd.snd.snd)).const_smul σ
  exact (measurable_snd.snd.fst.snd.add hPic).add hV

theorem jointRestartNoiseState_eq {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ)
    (q : Level) (z : VectorNoiseInitialData n) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (vectorRestartHorizon q : ℝ)) :
    jointRestartNoiseState d σ q z r = vectorNoiseRestartStatePath d σ q z r := by
  have hH : vectorRestartHorizon q ≤ 1 := by
    simpa only [vectorRestartHorizon, Real.toNNReal_one] using
      Real.toNNReal_le_toNNReal (show 1 - (q : ℝ) ≤ (1 : ℝ) by linarith [q.property.1])
  exact (vectorNoiseStatePath_horizon_eq (vectorTimeShiftDriftData d (q : ℝ).toNNReal)
    σ (vectorRestartHorizon q) 1 hH z r hr).symm

end SKUpper
