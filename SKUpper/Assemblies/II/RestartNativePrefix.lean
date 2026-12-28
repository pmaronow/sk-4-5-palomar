module
public import SKUpper.Assemblies.II.RestartActualObservedPrefix

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper Set
open scoped NNReal

namespace SKUpper

private theorem stopRestartWienerPath_stop {n : ℕ} (s h : Level) (hsh : s ≤ h)
    (V : VectorWienerPath n) :
    stopRestartWienerPath s (stopRestartWienerPath h V) = stopRestartWienerPath s V := by
  funext i
  ext t
  have hth : min t s ≤ h := (min_le_right t s).trans hsh
  simp only [stopRestartWienerPath, ContinuousMap.comp_apply, ContinuousMap.coe_mk, min_eq_left hth]

theorem measurable_nativeStoppedWienerPrefix {n : ℕ} (s h : Level) (hsh : s ≤ h) :
    Measurable[vectorBrownianFiltration n (s : ℝ).toNNReal, restartWienerPrefix s]
      (fun w : VectorDisorderBrownianSample n => stopRestartWienerPath h
        (vectorCanonicalBrownianPath w.2)) := by
  apply Measurable.of_comap_le
  rw [restartWienerPrefix, MeasurableSpace.comap_comp]
  have he : (fun w : VectorDisorderBrownianSample n =>
      stopRestartWienerPath s (stopRestartWienerPath h (vectorCanonicalBrownianPath w.2))) =
      fun w => stopRestartWienerPath s (vectorCanonicalBrownianPath w.2) :=
    funext fun w => stopRestartWienerPath_stop s h hsh _
  change MeasurableSpace.comap _ inferInstance ≤ vectorBrownianFiltration n (s : ℝ).toNNReal
  rw [show stopRestartWienerPath s ∘ (fun w : VectorDisorderBrownianSample n =>
      stopRestartWienerPath h (vectorCanonicalBrownianPath w.2)) = _ from he]
  apply Measurable.comap_le
  let : MeasurableSpace (VectorDisorderBrownianSample n) := vectorBrownianFiltration n (s : ℝ).toNNReal
  apply Measurable.of_eval
  intro i
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro t
  have hts : ((min t s : Level) : ℝ).toNNReal ≤ (s : ℝ).toNNReal :=
    Real.toNNReal_mono (show ((min t s : Level) : ℝ) ≤ (s : ℝ) from min_le_right t s)
  have had := stronglyAdapted_disorderVectorBrownian n ((min t s : Level) : ℝ).toNNReal
  have hm := (had.mono ((vectorBrownianFiltration n).mono hts)).measurable
  exact (EuclideanSpace.proj i).measurable.comp hm

theorem hasLaw_nativeStoppedWiener {n : ℕ} (h : Level) :
    HasLaw (fun w : VectorDisorderBrownianSample n =>
      stopRestartWienerPath h (vectorCanonicalBrownianPath w.2))
      ((vectorWienerMeasure n).map (stopRestartWienerPath h)) (vectorDisorderBrownianMeasure n) :=
  (hasLaw_map (P := vectorWienerMeasure n) (measurable_stopRestartWienerPath h).aemeasurable).comp
    (hasLaw_vectorCanonicalBrownianPath.comp (hasLaw_vectorBrownian_samples_with_disorder n))

end SKUpper
