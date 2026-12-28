module
public import EnergyDetachedResponse
public import EnergySpineVector
public import ShortThermalArmKernel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

open Heat Thermal

set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false

abbrev rawTerminalState (D : Trial) (p : Level) : Kernel (VectorState D.N) (Configuration D.N) :=
  cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) p

def rawActiveArmState (D : Trial) (p : Level) : Option Level → Kernel (VectorState D.N) (SpinPair D)
  | none => (rawTerminalState D p).map (fun σ => (σ,σ))
  | some u => (rawTerminalState D u ×ₖ rawTerminalState D u) ∘ₖ vectorTrialTransition D p u

def rawActiveArm (D : Trial) (p : Level) (U : Option Level) : Kernel (Sample D) (SpinPair D) :=
  (rawActiveArmState D p U).comap (vectorTrialObservation D p ∘ Prod.fst)
    ((vectorTrialObservation_measurable D p).comp measurable_fst)

theorem rawActiveArm_markov (D : Trial) (p : Level) (U : Option Level) :
    IsMarkovKernel (rawActiveArm D p U) := by
  suffices IsMarkovKernel (rawActiveArmState D p U) by
    let _ := this
    unfold rawActiveArm
    infer_instance
  cases U with
  | none => exact Kernel.IsMarkovKernel.map _ (measurable_id.prodMk measurable_id)
  | some u =>
    let _ : IsMarkovKernel (vectorTrialTransition D p u) :=
      isMarkovKernel_independentNoiseKernel _ _
        (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) p u)
    rw [rawActiveArmState]
    infer_instance

theorem rawActiveArmState_completed (D : Trial) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    nativeArm D hρ p U = (rawActiveArmState D p U).comap (completedState D.β (oldTime D))
      (completedState_measurable D.β (oldTime D)) := by
  have ht : oldTime D < 1 := oldTime_strict D hρ
  have hT (q : Level) : nativeTerminal D hρ q =
      (rawTerminalState D q).comap (completedState D.β (oldTime D))
        (completedState_measurable D.β (oldTime D)) :=
    completed_endpoint_spin D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht q
  cases U with
  | none =>
    rw [nativeArm, rawActiveArmState, hT]
    exact (Kernel.comap_map_comm (rawTerminalState D p)
      (completedState_measurable D.β (oldTime D))
      (g := fun σ : Configuration D.N => (σ,σ)) (measurable_id.prodMk measurable_id)).symm
  | some u =>
    rw [nativeArm, rawActiveArmState, hT, ← Kernel.comap_prod]
    exact comap_comp_from_map _ _ _ _
      (completed_transition_map D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht p u (hU u rfl))

theorem rawActiveArm_completed (D : Trial) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    nativeArm D hρ p U (trialState D hρ p z) =
      rawActiveArm D p U (standardSKMarkedCompression z) := by
  rw [rawActiveArmState_completed D hρ p U hU, Kernel.comap_apply, trialCompletedState_path,
    rawActiveArm, Kernel.comap_apply]
  rfl

theorem raw_eq_of_completed (D : Trial) (hρ : 0 < D.ρ)
    (f g : Sample D → ℝ) (hf : Measurable f) (hg : AEStronglyMeasurable g (physicalLaw D))
    (h : (f ∘ standardSKMarkedCompression) =ᵐ[trialNativeLaw D hρ]
      (g ∘ standardSKMarkedCompression)) : f =ᵐ[physicalLaw D] g := by
  let C := standardSKMarkedCompression (n := D.N)
  let P := trialNativeLaw D hρ
  have hMP : MeasurePreserving C P (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression, trialNativeLaw_compression D hρ⟩
  have hm : ∀ᵐ z ∂P, f (C z) = (hg.mk g) (C z) :=
    h.trans (hMP.quasiMeasurePreserving.ae hg.ae_eq_mk)
  have he := (ae_map_iff hMP.measurable.aemeasurable
    (measurableSet_eq_fun hf hg.stronglyMeasurable_mk.measurable)).2 hm
  rw [hMP.map_eq] at he
  exact (show f =ᵐ[physicalLaw D] hg.mk g from he).trans hg.ae_eq_mk.symm

theorem rawActiveArm_old_mean (D : Trial) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) (i : Fin D.N) :
    ∀ᵐ ω ∂physicalLaw D,
      (∫ σ, Paper.spinSign (σ.1 i) ∂rawActiveArm D p U ω) = meanComponent D p i ω := by
  let F := fun σ : SpinPair D => Paper.spinSign (σ.1 i)
  let G := fun ω => ∫ σ, F σ ∂rawActiveArm D p U ω
  have hm : Measurable G := (measurable_of_finite F).stronglyMeasurable.integral_kernel.measurable
  apply raw_eq_of_completed D hρ G (meanComponent D p i) hm (meanComponent_measurable D p i).aestronglyMeasurable
  filter_upwards [nativeArm_coordinate_marginals D hρ p U hU i] with z hz
  change (∫ σ, F σ ∂rawActiveArm D p U (standardSKMarkedCompression z)) = _
  rw [← rawActiveArm_completed D hρ p U hU]
  exact hz.1

theorem rawActiveArm_new_mean (D : Trial) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) (i : Fin D.N) :
    ∀ᵐ ω ∂physicalLaw D,
      (∫ σ, Paper.spinSign (σ.2 i) ∂rawActiveArm D p U ω) = meanComponent D p i ω := by
  let F := fun σ : SpinPair D => Paper.spinSign (σ.2 i)
  let G := fun ω => ∫ σ, F σ ∂rawActiveArm D p U ω
  have hm : Measurable G := (measurable_of_finite F).stronglyMeasurable.integral_kernel.measurable
  apply raw_eq_of_completed D hρ G (meanComponent D p i) hm (meanComponent_measurable D p i).aestronglyMeasurable
  filter_upwards [nativeArm_coordinate_marginals D hρ p U hU i] with z hz
  change (∫ σ, F σ ∂rawActiveArm D p U (standardSKMarkedCompression z)) = _
  rw [← rawActiveArm_completed D hρ p U hU]
  exact hz.2

theorem rawActiveArm_old_unitMean (D : Trial) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    ∀ᵐ ω ∂Path.law D, (∫ σ, Path.unitSpin D σ.1 ∂rawActiveArm D p U ω) = Path.x D p ω := by
  let _ := rawActiveArm_markov D p U
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [ae_all_iff.mpr (rawActiveArm_old_mean D hρ p U hU)] with ω hw
  apply PiLp.ext
  intro i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D.N) i).integral_comp_comm
    (μ := rawActiveArm D p U ω) (φ := fun σ => Path.unitSpin D σ.1) Integrable.of_finite
  change (∫ σ, (Path.unitSpin D σ.1) i ∂rawActiveArm D p U ω) =
    (∫ σ, Path.unitSpin D σ.1 ∂rawActiveArm D p U ω) i at h
  rw [← h]
  change (∫ σ, (Real.sqrt (D.N:ℝ))⁻¹ * Paper.spinSign (σ.1 i) ∂rawActiveArm D p U ω) =
    (Real.sqrt (D.N:ℝ))⁻¹ * meanComponent D p i ω
  rw [integral_const_mul,hw i]

def rawArmMatrix (D : Trial) (p : Level) (U : Option Level) (ω : Path.Point D) : RealMatrix D.N :=
  match U with
  | none => covarianceMatrix D p ω
  | some u => covarianceDifference D p u ω

theorem rawArmMatrix_order (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    ∀ᵐ ω ∂Path.law D, (rawArmMatrix D p U ω).PosSemidef ∧
      (covarianceMatrix D p ω-rawArmMatrix D p U ω).PosSemidef := by
  cases U with
  | none =>
    filter_upwards [covarianceMatrix_ae_posSemidef D hN hρ] with ω hω
    simpa only [rawArmMatrix,sub_self] using
      (show (covarianceMatrix D p ω).PosSemidef ∧ (0 : RealMatrix D.N).PosSemidef from ⟨hω p,Matrix.PosSemidef.zero⟩)
  | some u => exact covarianceDifference_order D hN hρ (hU u rfl)

end
end SKSharp.Energy
