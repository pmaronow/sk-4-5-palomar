module
public import ShortThermalF2
public import ShortThermalTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

theorem abs_product_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤
      √(∫ ω, f ω^2 ∂μ) * √(∫ ω, g ω^2 ∂μ) := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [abs_mul, Real.norm_eq_abs, sq_abs] using
    nonnegative_Cauchy hf.norm hg.norm (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun _ => norm_nonneg _)

private instance : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

theorem weightedPlantedScore_measurable (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hi : Integrable f (freeMeasure D)) :
    Measurable (weightedPlantedScore D f) := by
  rw [weightedPlantedScore_affine D hN ht hi]
  exact ((measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
    (oldTimeBound D) f hf).const_mul 2).sub_const _

theorem weightedPlantedScore_memLp (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hi : Integrable f (freeMeasure D))
    (r : ℝ≥0∞) :
    MemLp (fun ω : Path.Point D => weightedPlantedScore D f ω) r (Path.law D) := by
  let g := freeScore D f
  let c := ∫ q, f q * expectedSelfOverlap D q ∂freeMeasure D
  let b := (3/2:ℝ) * ∫ q, |f q| ∂freeMeasure D
  have hm : Measurable (fun ω : Path.Point D => weightedPlantedScore D f ω) :=
    fun _ hs => (weightedPlantedScore_measurable D hN ht hf hi hs).nullMeasurableSet
  apply MemLp.of_bound hm.aestronglyMeasurable (2*b+‖c‖)
  filter_upwards with ω
  have hG : ‖g ω‖ ≤ b :=
    vectorMeasureWeightedOverlapScore_integrable_kernel_bound D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D) f hi ω
  rw [weightedPlantedScore_affine D hN ht hi]
  change ‖2 * g ω - c‖ ≤ _
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rwa [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), mul_le_mul_iff_right₀ (by norm_num)]

theorem plantedPairing_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v K : ℝ} {f : Level → ℝ} (hf : Measurable f) (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    (hzero : ∀ q ∉ cutoffBand v, f q = 0)
    {Z : Path.Point D → ℝ} (hZ : MemLp Z 2 (Path.law D))
    (hZ0 : (∫ ω, Z ω ∂Path.law D) = 0) :
    |∫ ω, Z ω * weightedPlantedScore D f ω ∂Path.law D| ≤
      2*K * √(∫ ω, Z ω ^ 2 ∂Path.law D) * √(bandScoreEnergy D v) := by
  let J := physicalLaw D
  let P := Path.law D
  let X := weightedPlantedScore D f
  let c := ∫ z, X z ∂J
  let Y := fun z : Path.Point D => X z - c
  have hfi : Integrable f (freeMeasure D) := Integrable.of_bound hf.aestronglyMeasurable K
    (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hb q)
  have hm := weightedPlantedScore_measurable D hN ht hf hfi
  have hX := weightedPlantedScore_memLp D hN ht hf hfi 2
  have hY : MemLp Y 2 P := hX.sub (memLp_const _)
  have he : (∫ ω, Y ω ^ 2 ∂P) = variance X J :=
    (integralCompletion J ((hm.sub_const c).pow_const 2)).trans
      (variance_eq_integral hm.aemeasurable).symm
  have hz : (∫ ω, Z ω * Y ω ∂P) = ∫ ω, Z ω * X ω ∂P := by
    unfold Y
    simp only [mul_sub]
    have hi : Integrable (fun ω => Z ω * X ω) P := hZ.integrable_mul hX
    rw [integral_sub hi ((hZ.integrable (by norm_num)).mul_const c),
      integral_mul_const, hZ0, zero_mul, sub_zero]
  have hV := plantedScore_variance_band D hN ht hf hK hb hzero
  rw [← hz]
  refine (abs_product_integral hZ hY).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [show 4*K^2*bandScoreEnergy D v = (2*K)^2 * bandScoreEnergy D v by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) hK)]
  ring

theorem plantedPairing_projection_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v K : ℝ} {f : Level → ℝ} (hf : Measurable f) (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    (hzero : ∀ q ∉ cutoffBand v, f q = 0) {p t : Level} (hpt : p ≤ t) :
    |∫ ω, ((Path.law D)[longitudinalResidual D p | Path.past D t] ω) *
         weightedPlantedScore D f ω ∂Path.law D| ≤
      2*K * √(longitudinal D p) * √(bandScoreEnergy D v) := by
  have hZ := (directionMemLp hN ht p p 2).condExp (m := Path.past D t) (by norm_num)
  have hzeroZ : (∫ ω, (Path.law D)[longitudinalResidual D p | Path.past D t] ω ∂Path.law D) = 0 :=
    (integral_condExp (Path.pastLe hN ht t)).trans (longitudinalResidual_meanZero hN ht p)
  refine (plantedPairing_bound D hN ht hf hK hb hzero hZ hzeroZ).trans ?_
  rw [projectionSquare_eq hN ht hpt, ← longitudinal_eq_native D p]
  gcongr
  exact sub_le_self _ (residualVariance_nonneg D p t)

theorem plantedPairing_longitudinal_bound (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v K : ℝ} {f : Level → ℝ} (hf : Measurable f) (hK : 0 ≤ K) (hb : ∀ q, |f q| ≤ K)
    (hzero : ∀ q ∉ cutoffBand v, f q = 0) (p : Level) :
    |∫ ω, longitudinalResidual D p ω * weightedPlantedScore D f ω ∂Path.law D| ≤
      2*K * √(longitudinal D p) * √(bandScoreEnergy D v) := by
  rw [← longitudinal_eq_native D p]
  exact plantedPairing_bound D hN ht hf hK hb hzero (directionMemLp hN ht p p 2)
    (longitudinalResidual_meanZero hN ht p)

end
end SKSharp.Thermal
