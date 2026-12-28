module
public import SKUpper.Assemblies.II.RestartNativePrefix
public import SKUpper.Assemblies.II.RestartPhysicalCompletedRectangle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem vectorContinuousNoise_stop_through {n : ℕ} (V : VectorWienerPath n)
    (h : Level) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (h : ℝ)) :
    vectorContinuousNoise (stopRestartWienerPath h V) r = vectorContinuousNoise V r := by
  have hp : projIcc (0 : ℝ) 1 zero_le_one r ≤ h := by
    change (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) ≤ h
    rw [projIcc_of_mem _ ⟨hr0, hr.trans h.property.2⟩]
    exact hr
  have h0 : (0 : Level) ≤ h := h.property.1
  ext i
  simp only [vectorContinuousNoise, PiLp.toLp_apply, stopRestartWienerPath,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, min_eq_left hp, min_eq_left h0]

theorem fiberInnovation_eq_actual {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) (ω : Ω) :
    vectorContinuousNoise (X.stoppedWiener a ω) ((q : ℝ) - (a : ℝ)) =
      X.innovation a q ω := by
  let r := ((q : ℝ) - (a : ℝ)).toNNReal
  have hr : (r : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hR : r ≤ 1 := by
    rw [← NNReal.coe_le_coe, hr, NNReal.coe_one]
    linarith [q.property.2, a.property.1]
  have hR' : (r : ℝ) ≤ (elapsedWienerHorizon a : ℝ) := by
    rw [hr]
    exact sub_le_sub_right q.property.2 _
  have htime : (a : ℝ).toNNReal + r = (q : ℝ).toNNReal := by
    dsimp only [r]
    rw [← Real.toNNReal_add a.property.1 (sub_nonneg.mpr haq)]
    congr 1
    ring
  rw [← hr, ElapsedExperiment.stoppedWiener,
    vectorContinuousNoise_stop_through _ _ r.coe_nonneg hR',
    vectorContinuousNoise_future _ _ _ hR, htime, ElapsedExperiment.innovation, max_eq_right haq]

theorem fiberInnovation_eq_native {n : ℕ} {a q : Level} (haq : a ≤ q)
    (ω : VectorDisorderBrownianSample n) :
    vectorContinuousNoise
      (stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath ω.2))
      ((q : ℝ) - (a : ℝ)) = disorderVectorBrownian (((q : ℝ) - (a : ℝ)).toNNReal) ω := by
  let r := ((q : ℝ) - (a : ℝ)).toNNReal
  have hr : (r : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hR : r ≤ 1 := by
    rw [← NNReal.coe_le_coe, hr, NNReal.coe_one]
    linarith [q.property.2, a.property.1]
  have hR' : (r : ℝ) ≤ (elapsedWienerHorizon a : ℝ) := by
    rw [hr]
    exact sub_le_sub_right q.property.2 _
  rw [← hr, vectorContinuousNoise_stop_through _ _ r.coe_nonneg hR', Real.toNNReal_coe]
  exact vectorContinuousNoise_canonical ω r hR

theorem memLp_raw_of_completion {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : Measurable f)
    (h : MemLp (fun x : NullMeasurableSpace Ω P => f x) 2 P.completion) :
    MemLp f 2 P := by
  let I : NullMeasurableSpace Ω P → Ω := fun x => x
  have hm : Measurable I := fun _ hA => hA.nullMeasurableSet
  have hmap : P.completion.map I = P := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hm hA]
    rfl
  rw [← hmap]
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hm.aemeasurable).2 h

end SKUpper
