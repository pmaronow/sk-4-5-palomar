module
public import ShortThermalCompactThree
public import ShortThermalFork
public import HeatCompletedPath

@[expose] public section

open Set Multiset MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper SKUpper
open SKSharp.Heat CompactShape
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ}

abbrev trialCompleted (D : Trial) (ht : 0 < D.ρ) : AnisotropicSpinModel D.N :=
  standardSKAnisotropicModel D.N D.β (oldTime D) D.positiveBeta.ne' (by unfold oldTime; linarith)

abbrev trialNativeLaw (D : Trial) (ht : 0 < D.ρ) :=
  anisotropicMeasureSpinPathLaw (trialCompleted D ht) D.profile.val D.s

theorem trialNativeLaw_compression (D : Trial) (ht : 0 < D.ρ) :
    (trialNativeLaw D ht).map standardSKMarkedCompression = physicalLaw D :=
  standardSKAnisotropicMarkedLaw D.positiveSize D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne'
    (by unfold oldTime; linarith)

theorem trialCompletedState_path (D : Trial) (ht : 0 < D.ρ) (q : Level) (z : AnisotropicDisorderBrownianSample D.N) :
    completedState D.β (oldTime D) (anisotropicNativeObservation (trialCompleted D ht) D.profile.val q z) =
      (standardSKDisorderCompression z.1,vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q:ℝ).toNNReal (standardSKSampleCompression z)) := by
  unfold completedState anisotropicNativeObservation
  congr 1
  rw [← completed_noiseMap D.β (oldTime D) D.positiveBeta.ne'
    (show oldTime D < 1 by unfold oldTime; linarith)]
  change anisotropicNoiseMap (trialCompleted D ht) (anisotropicInverseNoiseMap (trialCompleted D ht)
    (anisotropicMeasureState (trialCompleted D ht) D.profile.val q z)) = _
  rw [anisotropicNoiseMap_inverseNoise, standardSKAnisotropicMeasureState _ _ _ _ _ q q.property]

theorem nativeTerminal_ae_eq_trialKernel (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      anisotropicObservationTerminalSpinKernel (trialCompleted D ht) D.profile.val q
          (anisotropicNativeObservation (trialCompleted D ht) D.profile.val q z.1) =
        terminalKernel D q (standardSKMarkedCompression z) := by
  have h := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) q
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  filter_upwards [hMP.quasiMeasurePreserving.ae h] with z hz
  rw [completed_endpoint_spin, Kernel.comap_apply, trialCompletedState_path]
  exact hz.symm

theorem forkComp_eq_trialComp (D : Trial) (ht : 0 < D.ρ) (q : Level)
    {Ω : Type*} [MeasurableSpace Ω]
    (K : Kernel (AnisotropicObservationState D.N) Ω) (L : Kernel (Sample D) Ω)
    (hL : ∀ᵐ z ∂trialNativeLaw D ht,
      K (anisotropicNativeObservation (trialCompleted D ht) D.profile.val q z.1) =
        L (standardSKMarkedCompression z)) :
    K ∘ₘ (anisotropicObservationTransition (trialCompleted D ht) D.profile.val 0 q ∘ₘ
        anisotropicObservationInitialLaw (trialCompleted D ht) D.profile.val D.s) =
      L ∘ₘ physicalLaw D := by
  let S := trialCompleted D ht
  let μ := D.profile.val
  let Ψ := anisotropicNativeObservation S μ q
  let m := anisotropicMeasureSampleLaw S μ D.s
  let P := trialNativeLaw D ht
  let C := standardSKMarkedCompression (n := D.N)
  have hΨ : Measurable Ψ := measurable_anisotropicNativeObservation S μ q
  have hMP := measurePreserving_anisotropicMeasureSpinPathLaw_fst S μ D.s
  change K ∘ₘ (anisotropicObservationTransition S μ 0 q ∘ₘ anisotropicObservationInitialLaw S μ D.s) =
    L ∘ₘ physicalLaw D
  rw [← anisotropicNativeObservation_law, ← trialNativeLaw_compression D ht]
  change K ∘ₘ m.map Ψ = L ∘ₘ P.map C
  ext A hA
  rw [Measure.bind_apply hA K.aemeasurable, Measure.bind_apply hA L.aemeasurable,
    lintegral_map (K.measurable_coe hA) hΨ,
    lintegral_map (L.measurable_coe hA) measurable_standardSKMarkedCompression, ← show P.map Prod.fst = m from hMP.map_eq]
  have hM : Measurable (fun z => K (Ψ z) A) := (K.measurable_coe hA).comp hΨ
  rw [lintegral_map hM measurable_fst]
  apply lintegral_congr_ae
  filter_upwards [hL] with z hz
  exact congrArg (fun ν : Measure Ω => ν A) hz

def pairStarShape : CompactShape Unit :=
  .fork (.cons (.leaf (() ::ₘ 0)) (.cons (.leaf (() ::ₘ 0)) .nil))

def pairStarRead (σ : Outcome (Configuration n) pairStarShape) : Configuration n × Configuration n :=
  (σ.1,σ.2.1)

theorem pairStarRead_measurable {n : ℕ} : Measurable (pairStarRead (n := n)) :=
  measurable_fst.prodMk measurable_snd.fst

set_option backward.isDefEq.respectTransparency false in
theorem pairStar_map_eq_replica (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    (spinLaw (trialCompleted D ht) D.profile.val D.s pairStarShape (q,((),((),())))).map pairStarRead =
      (replicaLaw D q).map Prod.snd := by
  let S := trialCompleted D ht
  let μ := D.profile.val
  let K := anisotropicObservationTerminalSpinKernel S μ q
  let L := terminalKernel D q
  let I := anisotropicObservationInitialLaw S μ D.s
  let T := anisotropicObservationTransition S μ 0 q
  let U := Kernel.const (AnisotropicObservationState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel L :=
    vectorConditionalTerminalSpinKernel_markov μ D.β (oldTime D) D.s (oldTimeBound D) q
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability μ D.β (oldTime D) D.s (oldTimeBound D)
  change (((K ×ₖ (K ×ₖ U)) ∘ₖ T) ∘ₘ I).map pairStarRead =
    ((physicalLaw D) ⊗ₘ (L ×ₖ L)).map Prod.snd
  change (((K ×ₖ (K ×ₖ U)) ∘ₖ T) ∘ₘ I).map (Prod.map id Prod.fst) = _
  rw [← Measure.comp_assoc, Measure.map_comp _ _ (measurable_id.prodMap measurable_fst),
    ← Kernel.map_prod_map _ _ measurable_id measurable_fst, Kernel.map_id,
    show (K ×ₖ U).map Prod.fst = K by rw [← Kernel.fst_eq, Kernel.fst_prod],
    ← Measure.snd, Measure.snd_compProd]
  apply forkComp_eq_trialComp D ht q
  filter_upwards [nativeTerminal_ae_eq_trialKernel D ht q] with z hz
  rw [Kernel.prod_apply, Kernel.prod_apply]
  change K (anisotropicNativeObservation S μ q z.1) = L (standardSKMarkedCompression z) at hz
  rw [hz]

end
end SKSharp.Thermal
