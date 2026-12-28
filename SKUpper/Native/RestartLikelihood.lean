module
public import SKUpper.Definitions.RetainedPathDensity
public import HexagonPaper.EdgeLikelihoodPathKernelEndpoint
import FourPapersCommon.BrownianClockRescaling

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory
open FourPapersCommon QuantitativePaper QuantitativeFollowup HexagonPaper
open scoped NNReal

namespace SKUpper

def retainedAnisotropicPath {m : ℕ} (g : AnisotropicDisorder m)
    (P : RetainedRowPath m) : C(Level, AnisotropicParameter m) :=
  ⟨fun q => anisotropicDisorderInjection m g +
    anisotropicFieldInjection m (WithLp.toLp 2 (P q)), continuous_const.add
      ((anisotropicFieldInjection m).continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp P.continuous))⟩

theorem measurable_retainedAnisotropicPath {m : ℕ} (g : AnisotropicDisorder m) :
    Measurable (retainedAnisotropicPath g) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro q
  exact measurable_const.add ((anisotropicFieldInjection m).measurable.comp
    ((WithLp.measurable_toLp 2 _).comp (ContinuousMap.measurable_eval q)))

private def nativeElapsedClock (a b : Level) : C(Level, ℝ≥0) :=
  ⟨fun q => (((max a (min b q) : Level) : ℝ) - a).toNNReal,
    continuous_real_toNNReal.comp
      ((continuous_subtype_val.comp (continuous_const.max (continuous_const.min continuous_id))).sub
        continuous_const)⟩

private def varianceClock (a b : Level) (v : ℝ) : C(Level, ℝ≥0) :=
  ⟨fun q => (v * (((max a (min b q) : Level) : ℝ) - a)).toNNReal,
    continuous_real_toNNReal.comp (continuous_const.mul
      ((continuous_subtype_val.comp (continuous_const.max (continuous_const.min continuous_id))).sub
        continuous_const))⟩

private theorem varianceClock_div (a b : Level) {v : ℝ} (hv : 0 < v) (q : Level) :
    varianceClock a b v q / ((Real.sqrt v)^2).toNNReal = nativeElapsedClock a b q := by
  change (v * _).toNNReal / ((Real.sqrt v)^2).toNNReal = _
  rw [Real.sq_sqrt hv.le, Real.toNNReal_mul hv.le, mul_comm,
    mul_div_cancel_right₀ _ (Real.toNNReal_pos.mpr hv).ne']
  rfl

private def collectPath {m : ℕ} (x : Fin m → ℝ) (paths : Fin m → C(Level, ℝ)) :
    RetainedRowPath m :=
  ⟨fun q i => x i + paths i q,
    continuous_pi (fun i => continuous_const.add (paths i).continuous)⟩

private theorem measurable_collectPath {m : ℕ} (x : Fin m → ℝ) :
    Measurable (collectPath x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro q
  exact Measurable.of_eval (fun i => measurable_const.add
    ((ContinuousMap.measurable_eval q).comp (measurable_pi_apply i)))

theorem observedRowPath_map_nativeReference {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m)
    (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (a b : Level) (x : Field m) :
    ((vectorBrownianMeasure m).map
      (observedRowPath R hR a b (fun i => anisotropicNoiseMap D x i))).map
          (retainedAnisotropicPath g) =
      edgeReferencePathKernel D a b (g, x) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let retimed (i : Fin m) := clockBrownianPath (varianceClock a b (D.variance i))
  let scaled (i : Fin m) := rescaledClockBrownianPath (Real.sqrt (D.variance i))
    (varianceClock a b (D.variance i))
  let lift := retainedAnisotropicPath g ∘ collectPath x₀
  have hLift : Measurable lift :=
    (measurable_retainedAnisotropicPath g).comp (measurable_collectPath x₀)
  have hRetimed : ∀ i, Measurable (retimed i) := fun i => measurable_clockBrownianPath _
  have hScaled : ∀ i, Measurable (scaled i) := fun i => measurable_rescaledClockBrownianPath _ _
  have hLaw (i : Fin m) :
      Paper.canonicalBrownianMeasure.map (retimed i) =
        Paper.canonicalBrownianMeasure.map (scaled i) :=
    clockBrownianPath_rescaling_law _ (Real.sqrt_ne_zero'.mpr (D.variance_pos i)) _
  have hP :
      (vectorBrownianMeasure m).map (fun w => fun i => retimed i (w i)) =
        (vectorBrownianMeasure m).map (fun w => fun i => scaled i (w i)) := by
    change (Measure.pi _).map _ = (Measure.pi _).map _
    rw [Measure.pi_map_pi (fun i => (hRetimed i).aemeasurable),
      Measure.pi_map_pi (fun i => (hScaled i).aemeasurable)]
    exact congrArg Measure.pi (funext hLaw)
  have hRtm : Measurable (fun w : VectorBrownianSample m => fun i => retimed i (w i)) :=
    Measurable.of_eval (fun i => (hRetimed i).comp (measurable_pi_apply i))
  have hScl : Measurable (fun w : VectorBrownianSample m => fun i => scaled i (w i)) :=
    Measurable.of_eval (fun i => (hScaled i).comp (measurable_pi_apply i))
  have hObs (w : VectorBrownianSample m) :
      observedRowPath R hR a b x₀ w = collectPath x₀ (fun i => retimed i (w i)) := by
    ext q i
    change x₀ i + Paper.canonicalBrownian
      (R.clock i (max a (min b q)) - R.clock i a).toNNReal (w i) = _
    rw [hclock, hclock, ← mul_sub]
    rfl
  have hReference (w : VectorDisorderBrownianSample m) :
      edgeStoppedReferencePath D g a b x w = lift (fun i => scaled i (w.2 i)) := by
    ext q j
    have hElapsed : ((edgeStopOverlap b q : Level) : ℝ) - (a : ℝ) =
        min (q : ℝ) (b : ℝ) - (a : ℝ) := rfl
    have hClamped :
        (min (q : ℝ) (b : ℝ) - (a : ℝ)).toNNReal = nativeElapsedClock a b q := by
      change (min (q : ℝ) (b : ℝ) - a).toNNReal =
        (max (a : ℝ) (min (b : ℝ) (q : ℝ)) - a).toNNReal
      by_cases h : (a : ℝ) ≤ min (b : ℝ) (q : ℝ)
      · rw [max_eq_right h, min_comm]
      · rw [max_eq_left (le_of_not_ge h), sub_self, Real.toNNReal_zero, min_comm,
          Real.toNNReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    change (anisotropicDisorderInjection m g + anisotropicUnitInput D x +
      anisotropicUnitInput D (disorderVectorBrownian
        (((edgeStopOverlap b q : Level) : ℝ) - a).toNNReal w)) j =
      (anisotropicDisorderInjection m g + anisotropicFieldInjection m
        (WithLp.toLp 2 (fun i => x₀ i + scaled i (w.2 i) q))) j
    rw [hElapsed, hClamped]
    cases j with
    | inl j =>
      simp [anisotropicDisorderInjection, anisotropicUnitInput, anisotropicFieldInjection]
    | inr i =>
      have hDisorder : anisotropicDisorderInjection m g (Sum.inr i) = 0 := rfl
      have hField (u : Field m) : anisotropicFieldInjection m u (Sum.inr i) = u i := rfl
      simp only [PiLp.add_apply, hDisorder, zero_add, anisotropicUnitInput,
        ContinuousLinearMap.comp_apply, hField, anisotropicNoiseMap_apply,
        disorderVectorBrownian, vectorBrownian_apply]
      change Real.sqrt (D.variance i) * x i +
          Real.sqrt (D.variance i) * Paper.canonicalBrownian (nativeElapsedClock a b q) (w.2 i) =
        Real.sqrt (D.variance i) * x i +
          Real.sqrt (D.variance i) *
            Paper.canonicalBrownian
              (varianceClock a b (D.variance i) q / ((Real.sqrt (D.variance i))^2).toNNReal) (w.2 i)
      rw [varianceClock_div a b (D.variance_pos i)]
  rw [edgeReferencePathKernel_apply]
  change ((vectorBrownianMeasure m).map
      (observedRowPath R hR a b x₀)).map _ =
    (vectorDisorderBrownianMeasure m).map (edgeStoppedReferencePath D g a b x)
  rw [funext hObs, funext hReference]
  change ((vectorBrownianMeasure m).map (collectPath x₀ ∘ _)).map
    (retainedAnisotropicPath g) =
      (vectorDisorderBrownianMeasure m).map (lift ∘ (fun w => fun i => scaled i (w i)) ∘ Prod.snd)
  rw [← Measure.map_map (measurable_collectPath x₀) hRtm,
    Measure.map_map (measurable_retainedAnisotropicPath g) (measurable_collectPath x₀),
    hP]
  calc
    _ = (vectorBrownianMeasure m).map (lift ∘ (fun w => fun i => scaled i (w i))) :=
      Measure.map_map hLift hScl
    _ = ((vectorDisorderBrownianMeasure m).map Prod.snd).map
        (lift ∘ (fun w => fun i => scaled i (w i))) := by
      rw [(hasLaw_vectorBrownian_samples_with_disorder m).map_eq]
    _ = _ := Measure.map_map (hLift.comp hScl) measurable_snd

private theorem retainedAnisotropicPath_apply {m : ℕ} (g : AnisotropicDisorder m)
    (P : RetainedRowPath m) (q : Level) :
    retainedAnisotropicPath g P q = anisotropicParameterPoint g (WithLp.toLp 2 (P q)) := by
  ext j
  cases j <;> simp [retainedAnisotropicPath, anisotropicDisorderInjection,
    anisotropicFieldInjection, anisotropicParameterPoint]

theorem freshEdge_map_nativePath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m)
    (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (gR : Couplings m)
    (hU : ∀ (q : Level) (y : Fin m → ℝ), rowPotential R gR q y =
      anisotropicMeasureTailPotential D R.μ q (anisotropicParameterPoint g (WithLp.toLp 2 y)))
    (a b : Level) (hab : a < b) (x : Field m) :
    ((freshEdge R gR a b (fun i => anisotropicNoiseMap D x i)).map
      (observedRowPath R hR a b (fun i => anisotropicNoiseMap D x i))).map
        (retainedAnisotropicPath g) =
      edgePhysicalPathKernel D R.μ a b (g, x) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let F := retainedAnisotropicPath g ∘ observedRowPath R hR a b x₀
  let A := edgePrintedLikelihood D R.μ R.s a b
  have hF : Measurable F :=
    (measurable_retainedAnisotropicPath g).comp (measurable_observedRowPath R hR a b x₀)
  have hfloor : R.s ∈ Icc (0 : ℝ) 1 := ⟨hR.1.1.le, hR.1.2.le⟩
  have hA : Measurable A := by
    have eq : edgeStoppedLikelihood D R.μ a b = A := funext
      (edgeStoppedLikelihood_eq_printed_free_endpoints D R.μ R.s hfloor hR.2.1 a b hab)
    rw [← eq]
    exact measurable_edgeStoppedLikelihood_path D R.μ a b
  have hdensity (P : RetainedRowPath m) :
      retainedPathDensity R gR a b P = A (retainedAnisotropicPath g P) := by
    dsimp only [A]
    simp only [retainedPathDensity, retainedPathLogDensity, ite_eq_right hab.ne,
      edgePrintedLikelihood, edgeLeftCDF, retainedAnisotropicPath_apply, hU]
  change ((freshEdge R gR a b x₀).map (observedRowPath R hR a b x₀)).map
    (retainedAnisotropicPath g) = _
  rw [Measure.map_map (measurable_retainedAnisotropicPath g)
    (measurable_observedRowPath R hR a b x₀),
    freshEdge_eq_retainedPathDensity R hR gR a b x₀ hab.le]
  simp_rw [hdensity]
  change ((vectorBrownianMeasure m).withDensity (fun w => A (F w))).map F = _
  rw [map_withDensity_pullback _ _ hF _ hA]
  have href : (vectorBrownianMeasure m).map F = edgeReferencePathKernel D a b (g, x) := by
    rw [← Measure.map_map (measurable_retainedAnisotropicPath g)
      (measurable_observedRowPath R hR a b x₀)]
    exact observedRowPath_map_nativeReference R hR D hclock g a b x
  rw [href, edgePhysicalPathKernel_apply, edgeReferencePathKernel_apply]
  exact (edge_continuous_path_likelihood_printed D R.μ R.s hfloor hR.2.1 g a b hab x).symm

theorem edgeEndpoint_eq_nativeTransition_map {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (D : AnisotropicSpinModel m) (hclock : ∀ i q, R.clock i q = D.variance i * (q : ℝ))
    (g : AnisotropicDisorder m) (gR : Couplings m)
    (hU : ∀ (q : Level) (y : Fin m → ℝ), rowPotential R gR q y =
      anisotropicMeasureTailPotential D R.μ q (anisotropicParameterPoint g (WithLp.toLp 2 y)))
    (a b : Level) (hab : a < b) (x : Field m) :
    edgeEndpoint R gR a b (fun i => anisotropicNoiseMap D x i) =
      (anisotropicObservationTransition D R.μ a b (g, x)).map
        (fun z i => anisotropicNoiseMap D z.2 i) := by
  let x₀ : Fin m → ℝ := fun i => anisotropicNoiseMap D x i
  let takeField : AnisotropicObservationState m → (Fin m → ℝ) :=
    fun z i => anisotropicNoiseMap D z.2 i
  let readEnd : C(Level, AnisotropicParameter m) → (Fin m → ℝ) :=
    takeField ∘ edgePathEndpoint D b
  have hTake : Measurable takeField := Measurable.of_eval (fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap D).measurable.comp measurable_snd))
  have hRead : Measurable readEnd := hTake.comp (measurable_edgePathEndpoint D b)
  have hObs := measurable_observedRowPath R hR a b x₀
  have hPath := freshEdge_map_nativePath R hR D hclock g gR hU a b hab x
  have hMap := congrArg (fun P : Measure C(Level, AnisotropicParameter m) => P.map readEnd) hPath
  have hNative := congrArg (fun (K : Kernel (AnisotropicObservationState m)
      (AnisotropicObservationState m)) => K (g, x))
    (edgePhysicalPathKernel_endpoint_native D R.μ a b hab.le)
  rw [Kernel.map_apply _ (measurable_edgePathEndpoint D b)] at hNative
  have hleft (w : VectorBrownianSample m) :
      readEnd (retainedAnisotropicPath g (observedRowPath R hR a b x₀ w)) = edgeField R a x₀ w b := by
    let P := observedRowPath R hR a b x₀ w
    change (fun i => anisotropicNoiseMap D
        (anisotropicInverseNoiseMap D
          (edgeParameterFieldProjection m (retainedAnisotropicPath g P b))) i) =
      edgeField R a x₀ w b
    rw [anisotropicNoiseMap_inverseNoise, retainedAnisotropicPath_apply]
    have hProj (y : Fin m → ℝ) :
        edgeParameterFieldProjection m (anisotropicParameterPoint g (WithLp.toLp 2 y)) =
          WithLp.toLp 2 y := rfl
    rw [hProj]
    change observedSegment R a b x₀ w b = _
    simp only [observedSegment, min_self, max_eq_right hab.le]
  rw [Measure.map_map hRead (measurable_retainedAnisotropicPath g),
    Measure.map_map (hRead.comp (measurable_retainedAnisotropicPath g)) hObs] at hMap
  change (freshEdge R gR a b x₀).map
    (fun w => readEnd (retainedAnisotropicPath g (observedRowPath R hR a b x₀ w))) = _ at hMap
  simp_rw [hleft] at hMap
  rw [← Measure.map_map hTake (measurable_edgePathEndpoint D b), hNative] at hMap
  exact hMap

end SKUpper
