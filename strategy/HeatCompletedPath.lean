module
public import HeatGridTreeLaw
public import QuantitativeFollowup.StandardSKAnisotropicLaw
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper QuantitativeFollowup

variable {n : ℕ}

theorem completed_noiseMap (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (x : Field n) :
    anisotropicNoiseMap (standardSKAnisotropicModel n β t hβ ht) x =
      Real.sqrt ((1-t)*β^2) • x := by
  ext i
  rfl

theorem completed_whitenedDrift (μ : Paper.ParisiMeasure) (β t : ℝ)
    (hβ : β≠0) (ht : t<1) (g : AnisotropicDisorder n) (r : ℝ≥0)
    (p : Couplings n×ℝ) (y : Field n) :
    Real.sqrt ((1-t)*β^2) •
      (anisotropicWhitenedDriftData (standardSKAnisotropicModel n β t hβ ht) μ g).drift r p y =
      (vectorMeasureDriftData μ β t ht.le).drift r
        (standardSKDisorderCompression g) (Real.sqrt ((1-t)*β^2) • y) := by
  have hnn : 0≤(1-t)*β^2 := mul_nonneg (by linarith) (sq_nonneg β)
  dsimp only [anisotropicWhitenedDriftData,anisotropicWhitenedDrift]
  rw [anisotropicDisorderInjection_apply,←anisotropicParameterPoint_field,
    completed_noiseMap,standardSKAnisotropicMeasureMagnetization,completed_noiseMap]
  change _=((1-t)*β^2*Paper.parisiCDF μ r) • _
  simp only [smul_smul]
  congr 1
  rw [show Real.sqrt ((1-t)*β^2)*(Paper.parisiCDF μ r*Real.sqrt ((1-t)*β^2)) =
    (Real.sqrt ((1-t)*β^2)*Real.sqrt ((1-t)*β^2))*Paper.parisiCDF μ r by ring,
    Real.mul_self_sqrt hnn]

theorem completed_restart (μ : Paper.ParisiMeasure) (β t : ℝ)
    (hβ : β≠0) (ht : t<1) (q : Paper.Overlap)
    (g : AnisotropicDisorder n) (x : Field n) (W : VectorWienerPath n)
    (r : ℝ) (hr : r∈Icc (0:ℝ) (vectorRestartHorizon q)) :
    Real.sqrt ((1-t)*β^2) •
      anisotropicRestartNoiseStatePath (standardSKAnisotropicModel n β t hβ ht) μ q ((g,x),W) r =
      vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht.le)
        (Real.sqrt ((1-t)*β^2)) q
        ((standardSKDisorderCompression g,Real.sqrt ((1-t)*β^2) • x),W) r := by
  let σ:=Real.sqrt ((1-t)*β^2)
  let D:=standardSKAnisotropicModel n β t hβ ht
  let da:=vectorTimeShiftDriftData (anisotropicWhitenedDriftData D μ g) (q:ℝ).toNNReal
  let dv : VectorAdditiveDriftData n:=vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht.le) (q:ℝ).toNNReal
  let X : ℝ→Field n:=fun u=>σ • vectorNoiseStatePath da 1 (vectorRestartHorizon q) ((0,x),W) u
  have hX : Continuous X := (continuous_vectorNoiseStatePath da 1 _ _).const_smul σ
  have he (u : ℝ) (hu : u∈Icc (0:ℝ) (vectorRestartHorizon q)) :
      X u=σ • x+σ • vectorContinuousNoise W u+
        ∫v in 0..u,dv.drift v.toNNReal (standardSKDisorderCompression g) (X v) := by
    have hh:=vectorNoiseStatePath_equation da 1 (vectorRestartHorizon q) ((0,x),W) u hu
    dsimp only [X]
    rw [hh,one_smul,smul_add,smul_add,←intervalIntegral.integral_smul]
    congr 1
    apply intervalIntegral.integral_congr
    intro v hv
    exact completed_whitenedDrift μ β t hβ ht g ((q:ℝ).toNNReal+v.toNNReal) 0 _
  exact vectorNoiseStatePath_unique dv σ (vectorRestartHorizon q)
    ((standardSKDisorderCompression g,σ • x),W) X hX he r hr

def completedState (β t : ℝ) (z : AnisotropicObservationState n) : VectorState n :=
  (standardSKDisorderCompression z.1,Real.sqrt ((1-t)*β^2) • z.2)

theorem completedState_measurable (β t : ℝ) : Measurable (completedState (n:=n) β t) := by
  unfold completedState
  exact (measurable_standardSKDisorderCompression.comp measurable_fst).prodMk (by fun_prop)

def vectorObserveAdvance (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t≤1) (q r : ClockLevel)
    (z : VectorState n × VectorWienerPath n) : VectorState n :=
  (z.1.1,vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht) (Real.sqrt ((1-t)*β^2))
      q z ((r:ℝ)-(q:ℝ)))

theorem vectorObserveAdvance_measurable (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t≤1) (q r : ClockLevel) :
    Measurable (vectorObserveAdvance (n:=n) μ β t ht q r) :=
  measurable_fst.fst.prodMk
    ((measurable_uncurry_vectorNoiseRestartStatePath _ _ q).comp (measurable_const.prodMk measurable_id))

theorem completed_transition_map (μ : Paper.ParisiMeasure) (β t : ℝ) (hβ : β≠0) (ht : t<1)
    (q r : ClockLevel) (hqr : q ≤ r) :
    (anisotropicObservationTransition (standardSKAnisotropicModel n β t hβ ht) μ q r).map (completedState β t) =
      (independentNoiseKernel (vectorWienerMeasure n) (vectorObserveAdvance μ β t ht.le q r)).comap
        (completedState β t) (completedState_measurable β t) := by
  ext z A hA
  rw [Kernel.map_apply _ (completedState_measurable β t),Kernel.comap_apply,anisotropicObservationTransition_apply,
    independentNoiseKernel_apply _ _ (vectorObserveAdvance_measurable μ β t ht.le q r)]
  let U (W : VectorWienerPath n) :=
    anisotropicObservationNoiseAdvance (standardSKAnisotropicModel n β t hβ ht) μ q r (z,W)
  have hU : Measurable U :=
    (measurable_anisotropicObservationNoiseAdvance _ _ _ _).comp (measurable_const.prodMk measurable_id)
  change (((vectorWienerMeasure n).map U).map (completedState β t)) A = _
  rw [Measure.map_map (completedState_measurable β t) hU]
  have hH : (r:ℝ)-(q:ℝ) ∈ Icc (0:ℝ) (vectorRestartHorizon q) := by
    rw [vectorRestartHorizon,Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)]
    exact ⟨sub_nonneg.mpr hqr,sub_le_sub_right r.property.2 _⟩
  congr 2
  funext W
  exact Prod.ext rfl (completed_restart μ β t hβ ht q z.1 z.2 W _ hH)

theorem completed_terminal_comap (β t : ℝ) (hβ : β≠0) (ht : t<1) :
    CompactShape.terminal (standardSKAnisotropicModel n β t hβ ht) =
      (terminalSpinKernel (fun p : VectorState n=>vectorTerminalExponent n β t p.1 p.2)
        (measurable_vectorTerminalExponent_state n β t)).comap (completedState β t) (completedState_measurable β t) := by
  ext z A hA
  simp only [CompactShape.terminal,Kernel.comap_apply,anisotropicObservationParameter,anisotropicUnitInput,
    ContinuousLinearMap.comp_apply]
  rw [anisotropicDisorderInjection_apply,← anisotropicParameterPoint_field,standardSKAnisotropicTerminalLaw,
    completed_noiseMap]
  rfl

theorem comap_comp_from_map {U V S : Type*} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace S]
    {f : U → V} (hf : Measurable f) (K : Kernel U U) (L : Kernel V V) (T : Kernel V S)
    (h : K.map f = L.comap f hf) :
    (T.comap f hf) ∘ₖ K = (T ∘ₖ L).comap f hf := by
  rw [← Kernel.comp_map _ _ hf,h,← Kernel.comp_deterministic_eq_comap,
    ← Kernel.comp_deterministic_eq_comap,Kernel.comp_assoc]

theorem completed_endpoint_spin (μ : Paper.ParisiMeasure) (β t : ℝ) (hβ : β≠0) (ht : t<1)
    (q : ClockLevel) :
    anisotropicObservationTerminalSpinKernel (standardSKAnisotropicModel n β t hβ ht) μ q =
      (cavityVectorEndpointSpinKernel μ β t ht.le q).comap (completedState β t) (completedState_measurable β t) := by
  change (CompactShape.terminal (standardSKAnisotropicModel n β t hβ ht) ∘ₖ
    anisotropicObservationTransition (standardSKAnisotropicModel n β t hβ ht) μ q 1) = _
  rw [completed_terminal_comap,comap_comp_from_map _ _ _ _ (completed_transition_map μ β t hβ ht q 1 q.property.2)]
  rfl

end
end SKSharp.Heat
