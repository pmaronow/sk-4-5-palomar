module
public import SKUpper.Assemblies.II.RestartNativePrefix
public import SKUpper.Assemblies.II.RestartEntryFiberPairing
public import SKUpper.Assemblies.II.RestartPhysicalCompletedRectangle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem setIntegral_actual_rawPast_eq_of_native_fiber {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a q : Level) (haq : a ≤ q)
    (hX : X.IsCompatible a)
    (hI : Indep (MeasurableSpace.comap (fun ω r => X.innovation a r ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (f g : Ω × VectorWienerPath D.N → ℝ)
    (hf : @Measurable _ _ (X.entry.prod inferInstance) inferInstance f)
    (hg : @Measurable _ _ (X.entry.prod inferInstance) inferInstance g)
    {K : ℝ} (hfK : ∀ z, ‖f z‖ ≤ K) (hgK : ∀ z, ‖g z‖ ≤ K)
    (hpair : ∀ z B, MeasurableSet[vectorBrownianFiltration D.N
        (((q : ℝ) - (a : ℝ)).toNNReal)] B →
      (∫ w in B, f (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N) =
      ∫ w in B, g (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    (∫ ω in A, f (ω, X.stoppedWiener a ω) ∂(X.law : Measure Ω)) =
      ∫ ω in A, g (ω, X.stoppedWiener a ω) ∂(X.law : Measure Ω) := by
  let P : Measure Ω := X.law
  let h := elapsedWienerHorizon a
  let s := elapsedPrefixHorizon a q haq
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let ν := (vectorWienerMeasure D.N).map (stopRestartWienerPath h)
  let μ := @Measure.map Ω Ω m X.entry id P
  let V (w : VectorDisorderBrownianSample D.N) :=
    stopRestartWienerPath h (vectorCanonicalBrownianPath w.2)
  let : @IsFiniteMeasure Ω X.entry μ := @Measure.isFiniteMeasure_map Ω Ω X.entry m P inferInstance id
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hsh : s ≤ h := by
    change (q : ℝ) - (a : ℝ) ≤ 1 - (a : ℝ)
    exact sub_le_sub_right q.property.2 _
  have hlaw := @hasLaw_entry_and_stoppedWiener D Ω Ω m X.entry X a hX hI id
    (@measurable_id Ω X.entry)
  have hfi : @Integrable ℝ _ _ (Ω × VectorWienerPath D.N) (X.entry.prod mW) f
      (@Measure.prod Ω _ X.entry mW μ ν) :=
    (integrable_const K).mono' hf.aestronglyMeasurable (.of_forall hfK)
  have hgi : @Integrable ℝ _ _ (Ω × VectorWienerPath D.N) (X.entry.prod mW) g
      (@Measure.prod Ω _ X.entry mW μ ν) :=
    (integrable_const K).mono' hg.aestronglyMeasurable (.of_forall hgK)
  refine @setIntegral_eq_on_entry_noise_join_of_fiber Ω Ω (VectorWienerPath D.N)
    m X.entry mW P μ ν inferInstance inferInstance id (X.stoppedWiener a) hlaw f g hfi hgi
    (restartWienerPrefix s) (restartWienerPrefix_le s) ?_ A ?_
  · intro z B hB
    have hBM : MeasurableSet[mW] B := restartWienerPrefix_le s _ hB
    have hraw : MeasurableSet[vectorBrownianFiltration D.N ((q : ℝ) - (a : ℝ)).toNNReal]
        (V ⁻¹' B) := measurable_nativeStoppedWienerPrefix s h hsh hB
    have hV := hasLaw_nativeStoppedWiener (n := D.N) h
    have hs_f : Measurable (fun w => f (z, w)) :=
      hf.comp (@measurable_prodMk_left Ω _ X.entry mW z)
    have hs_g : Measurable (fun w => g (z, w)) :=
      hg.comp (@measurable_prodMk_left Ω _ X.entry mW z)
    have transfer (k : VectorWienerPath D.N → ℝ) (hk : Measurable k) :
        (∫ w in B, k w ∂ν) =
          ∫ w in V ⁻¹' B, k (V w) ∂vectorDisorderBrownianMeasure D.N := by
      dsimp only [ν]
      rw [← hV.map_eq]
      exact setIntegral_map hBM hk.aestronglyMeasurable hV.aemeasurable
    exact (transfer _ hs_f).trans ((hpair z _ hraw).trans (transfer _ hs_g).symm)
  · rw [MeasurableSpace.comap_id]
    exact observedElapsedPrefix_le_entry_join_stoppedWiener X a q haq hX _ hA

theorem setIntegral_actual_rawPast_eq_of_integrable_native_fiber {D : Trial} {Ω : Type}
    [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω) (a q : Level) (haq : a ≤ q)
    (hX : X.IsCompatible a)
    (hI : Indep (MeasurableSpace.comap (fun ω r => X.innovation a r ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (f g : Ω × VectorWienerPath D.N → ℝ)
    (hf : @Measurable _ _ (X.entry.prod inferInstance) inferInstance f)
    (hg : @Measurable _ _ (X.entry.prod inferInstance) inferInstance g)
    (hfI : Integrable (fun ω => f (ω, X.stoppedWiener a ω)) (X.law : Measure Ω))
    (hgI : Integrable (fun ω => g (ω, X.stoppedWiener a ω)) (X.law : Measure Ω))
    (hpair : ∀ z B, MeasurableSet[vectorBrownianFiltration D.N
        (((q : ℝ) - (a : ℝ)).toNNReal)] B →
      (∫ w in B, f (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N) =
      ∫ w in B, g (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) ∂vectorDisorderBrownianMeasure D.N)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    (∫ ω in A, f (ω, X.stoppedWiener a ω) ∂(X.law : Measure Ω)) =
      ∫ ω in A, g (ω, X.stoppedWiener a ω) ∂(X.law : Measure Ω) := by
  let P : Measure Ω := X.law
  let h := elapsedWienerHorizon a
  let s := elapsedPrefixHorizon a q haq
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let : MeasurableSpace (Ω × VectorWienerPath D.N) := X.entry.prod mW
  let ν := (vectorWienerMeasure D.N).map (stopRestartWienerPath h)
  let μ := @Measure.map Ω Ω m X.entry id P
  let V (w : VectorDisorderBrownianSample D.N) :=
    stopRestartWienerPath h (vectorCanonicalBrownianPath w.2)
  let : @IsFiniteMeasure Ω X.entry μ := @Measure.isFiniteMeasure_map Ω Ω X.entry m P inferInstance id
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hsh : s ≤ h := by
    change (q : ℝ) - (a : ℝ) ≤ 1 - (a : ℝ)
    exact sub_le_sub_right q.property.2 _
  have hlaw := @hasLaw_entry_and_stoppedWiener D Ω Ω m X.entry X a hX hI id
    (@measurable_id Ω X.entry)
  have hfi : @Integrable ℝ _ _ (Ω × VectorWienerPath D.N) (X.entry.prod mW) f
      (@Measure.prod Ω _ X.entry mW μ ν) :=
    (hlaw.map_eq ▸
      (integrable_map_measure hf.aestronglyMeasurable hlaw.aemeasurable).mpr hfI)
  have hgi : @Integrable ℝ _ _ (Ω × VectorWienerPath D.N) (X.entry.prod mW) g
      (@Measure.prod Ω _ X.entry mW μ ν) :=
    (hlaw.map_eq ▸
      (integrable_map_measure hg.aestronglyMeasurable hlaw.aemeasurable).mpr hgI)
  refine @setIntegral_eq_on_entry_noise_join_of_fiber Ω Ω (VectorWienerPath D.N)
    m X.entry mW P μ ν inferInstance inferInstance id (X.stoppedWiener a) hlaw f g hfi hgi
    (restartWienerPrefix s) (restartWienerPrefix_le s) ?_ A ?_
  · intro z B hB
    have hBM : MeasurableSet[mW] B := restartWienerPrefix_le s _ hB
    have hraw : MeasurableSet[vectorBrownianFiltration D.N ((q : ℝ) - (a : ℝ)).toNNReal]
        (V ⁻¹' B) := measurable_nativeStoppedWienerPrefix s h hsh hB
    have hV := hasLaw_nativeStoppedWiener (n := D.N) h
    have hs_f : Measurable (fun w => f (z, w)) :=
      hf.comp (@measurable_prodMk_left Ω _ X.entry mW z)
    have hs_g : Measurable (fun w => g (z, w)) :=
      hg.comp (@measurable_prodMk_left Ω _ X.entry mW z)
    have transfer (k : VectorWienerPath D.N → ℝ) (hk : Measurable k) :
        (∫ w in B, k w ∂ν) =
          ∫ w in V ⁻¹' B, k (V w) ∂vectorDisorderBrownianMeasure D.N := by
      dsimp only [ν]
      rw [← hV.map_eq]
      exact setIntegral_map hBM hk.aestronglyMeasurable hV.aemeasurable
    exact (transfer _ hs_f).trans ((hpair z _ hraw).trans (transfer _ hs_g).symm)
  · rw [MeasurableSpace.comap_id]
    exact observedElapsedPrefix_le_entry_join_stoppedWiener X a q haq hX _ hA

end SKUpper
