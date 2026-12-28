module
public import SKUpper.Assemblies.II.RestartActualFiberTransfer
public import SKUpper.Assemblies.II.RestartPureDyadicStateAgreement
public import SKUpper.Assemblies.II.RestartNativeCellMartingale
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal BigOperators Topology

namespace SKUpper

set_option maxHeartbeats 1300000

def restartFiberEvent {D : Trial} {Ω : Type} (E : Ω → Configuration D.N → Bool)
    (z : Ω) (σ : Configuration D.N) : ℝ :=
  if E z σ then 1 else 0

def restartFiberField {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (a q : Level) (z : Ω × VectorWienerPath D.N) :
    Field D.N :=
  let G := pinRoundedTrial D restartPureDyadicMesh j
  vectorNoiseRestartStatePath (vectorMeasureDriftData (n := D.N) G.profile.val G.β
    (oldTime G) (oldTimeBound G)) (Real.sqrt (fieldSpeed G.β G.ρ)) a
    (X.restartEnteringState a z.1, z.2) ((q : ℝ) - (a : ℝ))

def restartFiberProbability {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ)
    (E : Ω → Configuration D.N → Bool) (a q : Level) (z : Ω × VectorWienerPath D.N) : ℝ :=
  let G := pinRoundedTrial D restartPureDyadicMesh j
  ∫ σ, restartFiberEvent (D := D) E z.1 σ
    ∂pinRestartSpin G (X.restartEnteringState a z.1).1 q (restartFiberField (D := D) X j a q z)

theorem restartFiberEvent_bound {D : Trial} {Ω : Type}
    (E : Ω → Configuration D.N → Bool) (z : Ω) (σ : Configuration D.N) :
    ‖restartFiberEvent (D := D) E z σ‖ ≤ 1 := by
  unfold restartFiberEvent
  split <;> norm_num

theorem restartFiberProbability_bound {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ)
    (E : Ω → Configuration D.N → Bool) (a q : Level) (z : Ω × VectorWienerPath D.N) :
    ‖restartFiberProbability X j E a q z‖ ≤ 1 := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let κ := cavityVectorEndpointSpinKernel G.profile.val G.β (oldTime G) (oldTimeBound G) q
    ((X.restartEnteringState a z.1).1, restartFiberField (D := D) X j a q z)
  change ‖∫ σ, restartFiberEvent (D := D) E z.1 σ ∂κ‖ ≤ 1
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := κ)
      (.of_forall (restartFiberEvent_bound (D := D) E z.1))

private theorem restartFiberProbability_sum {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ)
    (E : Ω → Configuration D.N → Bool) (a q : Level) (z : Ω × VectorWienerPath D.N) :
    restartFiberProbability X j E a q z =
      ∑ σ : Configuration D.N,
        if E z.1 σ then
          (pinRestartSpin (pinRoundedTrial D restartPureDyadicMesh j)
            (X.restartEnteringState a z.1).1 q (restartFiberField (D := D) X j a q z)).real {σ}
        else 0 := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let κ := cavityVectorEndpointSpinKernel G.profile.val G.β (oldTime G) (oldTimeBound G) q
    ((X.restartEnteringState a z.1).1, restartFiberField (D := D) X j a q z)
  change (∫ σ, restartFiberEvent (D := D) E z.1 σ ∂κ) = _
  rw [integral_fintype ((integrable_const (1 : ℝ)).mono'
    (measurable_of_finite _).aestronglyMeasurable (.of_forall (restartFiberEvent_bound (D := D) E z.1)))]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : E z.1 σ <;> simp [restartFiberEvent, h, κ, G, pinRestartSpin] <;> rfl

theorem restartFiberProbability_measurable {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (E : Ω → Configuration D.N → Bool)
    (a q : Level) (hX : X.IsCompatible a) (hE : X.Event E) :
    @Measurable _ _ (X.entry.prod inferInstance) inferInstance
      (restartFiberProbability X j E a q) := by
  let G := pinRoundedTrial D restartPureDyadicMesh j
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let mF := X.entry.prod mW
  let g (z : Ω × VectorWienerPath D.N) := X.restartEnteringState a z.1
  have hg : Measurable[mF] g :=
    (measurable_restartEnteringState X a hX).comp (@measurable_fst Ω _ X.entry mW)
  have hf : Measurable[mF] (restartFiberField (D := D) X j a q) :=
    (measurable_uncurry_vectorNoiseRestartStatePath
      (vectorMeasureDriftData (n := D.N) G.profile.val G.β (oldTime G) (oldTimeBound G))
      (Real.sqrt (fieldSpeed G.β G.ρ)) a).comp
      (measurable_const.prodMk (hg.prodMk (@measurable_snd Ω _ X.entry mW)))
  rw [funext (restartFiberProbability_sum X j E a q)]
  apply Finset.measurable_sum
  intro σ _
  have he := (hE σ).comp (@measurable_fst Ω _ X.entry mW)
  have hκ := (cavityVectorEndpointSpinKernel G.profile.val G.β (oldTime G) (oldTimeBound G) q
    (n := D.N)).measurable_coe (measurableSet_singleton σ)
  exact Measurable.ite (he (measurableSet_singleton true))
    ((ENNReal.measurable_toReal.comp hκ).comp (hg.fst.prodMk hf)) measurable_const

theorem restartFiberProbability_eq_actual {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (E : Ω → Configuration D.N → Bool)
    (a q : Level) (haq : a ≤ q) (ω : Ω) :
    restartFiberProbability X j E a q (ω, X.stoppedWiener a ω) =
      X.restartedEventProbability (pinRoundedTrial D restartPureDyadicMesh j) rfl a q E ω := by
  rw [restartFiberProbability_sum]
  let G := pinRoundedTrial D restartPureDyadicMesh j
  have h := pinRestartField_eq_with_stoppedWiener G (X.restartEnteringState a ω).1
    (X.restartEnteringState a ω).2 (X.sample ω).1.2 a q haq
  have hField : restartFiberField (D := D) X j a q (ω, X.stoppedWiener a ω) =
      pinRestartField G (X.restartEnteringState a ω).1 a q
        (X.restartEnteringState a ω).2 (X.sample ω).1.2 := h.symm
  rw [hField]
  rfl

theorem restartFiberProbability_eq_native {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (E : Ω → Configuration D.N → Bool)
    (a q : Level) (haq : a ≤ q) (z : Ω) (w : VectorDisorderBrownianSample D.N) :
    restartFiberProbability X j E a q
      (z, stopRestartWienerPath (elapsedWienerHorizon a) (vectorCanonicalBrownianPath w.2)) =
      nativeGridSpinPrediction D.profile.val j D.β (oldTime D) (oldTimeBound D) a
        (X.restartEnteringState a z).1 (X.restartEnteringState a z).2
        (restartFiberEvent (D := D) E z) q w := by
  let r := ((q : ℝ) - (a : ℝ)).toNNReal
  have he : (r : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hr : r ≤ vectorRestartHorizon a := Real.toNNReal_le_toNNReal (sub_le_sub_right q.property.2 _)
  have h := pureDyadicRestartState_agrees_with_native D j a (X.restartEnteringState a z).1
    (X.restartEnteringState a z).2 w r hr
  unfold restartFiberProbability nativeGridSpinPrediction
  dsimp only
  congr 2
  unfold restartFiberField
  rw [← he, Real.toNNReal_coe]
  exact h

theorem restartedEventProbability_actual_raw_pair {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (j : ℕ) (E : Ω → Configuration D.N → Bool)
    (a q r : Level) (haq : a ≤ q) (hqr : q ≤ r) (hX : X.IsCompatible a) (hE : X.Event E)
    (hρ : 0 < D.ρ)
    (hI : Indep (MeasurableSpace.comap (fun ω t => X.innovation a t ω) inferInstance)
      X.entry (X.law : Measure Ω))
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    (∫ ω in A, X.restartedEventProbability (pinRoundedTrial D restartPureDyadicMesh j)
      rfl a q E ω ∂(X.law : Measure Ω)) =
    ∫ ω in A, X.restartedEventProbability (pinRoundedTrial D restartPureDyadicMesh j)
      rfl a r E ω ∂(X.law : Measure Ω) := by
  let P := vectorDisorderBrownianMeasure D.N
  have hn := setIntegral_actual_rawPast_eq_of_native_fiber X a q haq hX hI
    (restartFiberProbability X j E a q) (restartFiberProbability X j E a r)
    (restartFiberProbability_measurable X j E a q hX hE)
    (restartFiberProbability_measurable X j E a r hX hE)
    (restartFiberProbability_bound X j E a q) (restartFiberProbability_bound X j E a r)
    (fun z B hB => ?_) hA
  · simp_rw [restartFiberProbability_eq_actual X j E a q haq,
      restartFiberProbability_eq_actual X j E a r (haq.trans hqr)] at hn
    exact hn
  · simp_rw [restartFiberProbability_eq_native X j E a q haq,
      restartFiberProbability_eq_native X j E a r (haq.trans hqr)]
    let Z : VectorDisorderBrownianSample D.N → ℝ := B.indicator (fun _ => 1)
    have hZ : Measurable[vectorBrownianFiltration D.N ((q : ℝ) - (a : ℝ)).toNNReal] Z :=
      measurable_const.indicator hB
    have hZb (w : VectorDisorderBrownianSample D.N) : ‖Z w‖ ≤ (1 : ℝ≥0) := by
      by_cases hw : w ∈ B <;> simp [Z, hw]
    have ht : oldTime D < 1 := by unfold oldTime; linarith
    have h := nativeGridSpinPrediction_pair D.profile.val j D.β (oldTime D) D.positiveBeta.ne' ht
      a (X.restartEnteringState a z).1 (X.restartEnteringState a z).2
      (restartFiberEvent (D := D) E z) haq hqr Z hZ 1 hZb
    let v := restartFiberEvent (D := D) E z
    let C := nativeGridSpinPrediction D.profile.val j D.β (oldTime D) (oldTimeBound D) a
      (X.restartEnteringState a z).1 (X.restartEnteringState a z).2 v
    have hind (u : Level) : (fun w => Z w * C u w) = B.indicator (C u) := by
      funext w
      by_cases hw : w ∈ B <;> simp [Z, hw]
    change (∫ w, Z w * C q w ∂P) = ∫ w, Z w * C r w ∂P at h
    have hBm := (vectorBrownianFiltration D.N).le _ B hB
    rw [hind q, hind r, integral_indicator hBm, integral_indicator hBm] at h
    exact h

end SKUpper
