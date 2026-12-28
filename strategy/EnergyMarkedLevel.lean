module
public import EnergyMarkedFinite
public import QuantitativePaper.VectorMeasureHessianAdaptation

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

private def markedHessianInsert (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (z : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n)) :
    Paper.Overlap × VectorParameter n :=
  (z.1,(z.2.1.1,vectorMeasureState μ β t ht (z.1:ℝ).toNNReal z.2.1))

private theorem measurable_markedHessianInsert (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (markedHessianInsert (n := n) μ β t ht) := by
  let Ω := Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n)
  have hq : Measurable (fun z : Ω => (z.1:ℝ).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hp : Measurable (fun z : Ω => z.2.1) := measurable_fst.comp measurable_snd
  let Y : Ω → ℝ≥0 × VectorDisorderBrownianSample n := fun z => ((z.1:ℝ).toNNReal,z.2.1)
  have hY : Measurable Y := hq.prodMk hp
  have hX₀ : Measurable (Function.uncurry (vectorMeasureState (n := n) μ β t ht) ∘ Y) :=
    (measurable_uncurry_vectorMeasureState μ β t ht).comp hY
  have hX : Measurable (fun z : Ω => vectorMeasureState μ β t ht (z.1:ℝ).toNNReal z.2.1) := by
    simpa only [Function.uncurry,Function.comp_def,Y] using hX₀
  exact measurable_fst.prodMk ((measurable_fst.comp hp).prodMk hX)

def measureMarkedEnergy (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  quadratic (vectorMeasureHessian μ β t q p.1.1
    (vectorMeasureState μ β t ht (q:ℝ).toNNReal p.1))
    (spinVector p.2 - vectorMeasureSpinMean μ β t ht q p.1)

theorem measurable_uncurry_measureMarkedEnergy (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      measureMarkedEnergy μ β t ht x.1 x.2) := by
  let Ω := Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n)
  let H := fun x : Ω => vectorMeasureHessian μ β t x.1 x.2.1.1
    (vectorMeasureState μ β t ht (x.1:ℝ).toNNReal x.2.1)
  let v := fun x : Ω => spinVector x.2.2 - vectorMeasureSpinMean μ β t ht x.1 x.2.1
  let F := fun z : Paper.Overlap × VectorParameter n => vectorMeasureHessian μ β t z.1 z.2.1 z.2.2
  have hF : Measurable F := (continuous_vectorMeasureHessian μ β t ht).measurable
  have hH₀ : Measurable (F ∘ markedHessianInsert μ β t ht) :=
    hF.comp (measurable_markedHessianInsert μ β t ht)
  have hH : Measurable H := by simpa only [Function.comp_def,F,H,markedHessianInsert] using hH₀
  have hSpin : Measurable (fun x : Ω => spinVector x.2.2) :=
    (measurable_of_finite spinVector).comp (measurable_snd.comp measurable_snd)
  let G : Ω → Paper.Overlap × VectorDisorderBrownianSample n := fun x => (x.1,x.2.1)
  have hG : Measurable G := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hMean₀ : Measurable (Function.uncurry (vectorMeasureSpinMean (n := n) μ β t ht) ∘ G) :=
    (measurable_uncurry_vectorMeasureSpinMean μ β t ht).comp hG
  have hMean : Measurable (fun x : Ω => vectorMeasureSpinMean μ β t ht x.1 x.2.1) := by
    simpa only [Function.uncurry,Function.comp_def,G] using hMean₀
  have hv : Measurable v := hSpin.sub hMean
  let Q := fun p : (Field n →L[ℝ] Field n) × Field n => quadratic p.1 p.2
  have hQ : Measurable Q := continuous_quadratic.measurable
  have h := hQ.comp (hH.prodMk hv)
  simpa only [Function.comp_def,Q,H,v,measureMarkedEnergy] using h

theorem measureMarkedEnergy_nonneg (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) :
    0 ≤ measureMarkedEnergy μ β t ht q p :=
  vectorMeasureHessianQuadratic_nonneg μ β t ht q
    (spinVector p.2 - vectorMeasureSpinMean μ β t ht q p.1) p.1

theorem measureMarkedEnergy_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖measureMarkedEnergy μ β t ht q p‖ ≤ 4*(n:ℝ)^2 :=
  norm_quadratic_spin _ _ _ (norm_vectorMeasureHessian_le μ β t ht q p.1.1 _)
    ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mpr
      (norm_sq_le_dimension_of_components _ (vectorMeasureSpinMean_component_bound μ β t ht q p.1)))

theorem tendsto_finiteMarkedEnergy (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) :
    Tendsto (fun j => finiteMarkedEnergy (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) β t ht
      (Paper.parisiGridRound (vectorDyadicIndex j) q) p) atTop (𝓝 (measureMarkedEnergy μ β t ht q p)) := by
  let H := fun j => vectorDyadicMovingHessian μ β t ht q j p.1
  let H₀ := vectorMeasureHessian μ β t q p.1.1
    (vectorMeasureState μ β t ht (q:ℝ).toNNReal p.1)
  let v := fun j => spinVector p.2 - vectorDyadicSpinMean μ β t ht q j p.1
  let v₀ := spinVector p.2 - vectorMeasureSpinMean μ β t ht q p.1
  have hH : Tendsto H atTop (𝓝 H₀) := tendsto_vectorDyadicMovingHessian μ β t ht q p.1
  have hmean := tendsto_vectorDyadicSpinMean μ β t ht q p.1
  have hv : Tendsto v atTop (𝓝 v₀) :=
    (tendsto_const_nhds (f := atTop) (x := spinVector p.2)).sub hmean
  let Q := fun p : (Field n →L[ℝ] Field n) × Field n => quadratic p.1 p.2
  let Z := fun j : ℕ => (H j,v j)
  have hQ : Continuous Q := continuous_quadratic
  have hZ : Tendsto Z atTop (𝓝 (H₀,v₀)) := hH.prodMk_nhds hv
  have h : Tendsto (Q ∘ Z) atTop (𝓝 (Q (H₀,v₀))) := (hQ.tendsto _).comp hZ
  simpa only [Function.comp_def,Q,Z,H,v,H₀,v₀,measureMarkedEnergy,finiteMarkedEnergy,
    vectorDyadicMovingHessian,vectorDyadicSpinMean,vectorDyadicTailGradient,
    vectorDyadicState,vectorDyadicTime] using h

end
end SKSharp.Energy
