module
public import SKUpper.Assemblies.II.RestartPureDyadicMesh
public import SKUpper.Assemblies.II.RestartStoppedStateFactor
public import QuantitativePaper.VectorNoiseRestartConditional

@[expose] public section
noncomputable section

open MeasureTheory Set QuantitativePaper
open scoped NNReal

namespace SKUpper

theorem pureDyadicRestartState_agrees_with_native (D : Trial) (n : ℕ)
    (a : Level) (g : Couplings D.N × ℝ) (x : Field D.N)
    (w : VectorDisorderBrownianSample D.N) (r : ℝ≥0) (hr : r ≤ vectorRestartHorizon a) :
    let G := pinRoundedTrial D restartPureDyadicMesh n
    vectorNoiseRestartStatePath
      (vectorMeasureDriftData (n := D.N) G.profile.val G.β (oldTime G) (oldTimeBound G))
      (Real.sqrt (fieldSpeed G.β G.ρ)) a
      ((g, x), stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)) r =
    vectorRestartState (Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex n)) D.β
      (oldTime D) (oldTimeBound D) a g x r w := by
  let ν := Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex n)
  let d := vectorMeasureDriftData (n := D.N) ν D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let V := vectorCanonicalBrownianPath w.2
  have hσ : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    simp only [fieldSpeed, oldTime, sub_sub_cancel, mul_comm]
  have hrh : (r : ℝ) ≤ ((elapsedWienerHorizon a : Level) : ℝ) := by
    change (r : ℝ) ≤ 1 - (a : ℝ)
    have hh : ((vectorRestartHorizon a : ℝ≥0) : ℝ) = 1 - (a : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)
    rw [← hh]
    exact hr
  change vectorNoiseRestartStatePath d (Real.sqrt (fieldSpeed D.β D.ρ)) a
    ((g, x), stopRestartWienerPath (elapsedWienerHorizon a) V) r = _
  rw [hσ]
  change vectorNoiseRestartStatePath d σ a
    ((g, x), stopRestartWienerPath (elapsedWienerHorizon a) V) r = _
  calc
    _ = vectorNoiseRestartStatePath d σ a ((g, x), V) r :=
      vectorNoiseStatePath_stop_of_le (vectorTimeShiftDriftData d (a : ℝ).toNNReal)
        σ (vectorRestartHorizon a) g x V (elapsedWienerHorizon a) ⟨r.coe_nonneg, hr⟩ hrh
    _ = _ := vectorNoiseRestartStatePath_canonical d σ a g x w r hr

end SKUpper
