module
public import ShortThermalActualReassembly

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def twigCovariance (D : Trial) (p t q : Level) : ℝ :=
  ∫ ω, (direction D p p ω-direction D p t ω)*planted D q ω ∂Path.law D

theorem laterTwig_eq_covariance (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p t q : Level} (hpt : p ≤ t) : laterTwig D p t q = twigCovariance D p t q := by
  apply integral_congr_ae
  filter_upwards [directionProjection hN ht hpt] with ω hω
  change (Path.law D)[longitudinalResidual D p | Path.past D t] ω * planted D q ω =
    (longitudinalResidual D p ω-direction D p t ω)*planted D q ω
  rw [← hω,sub_sub_cancel]

private theorem twigIntegrand_bound (D : Trial) (p t q : Level) (ω : Path.Point D) :
    ‖(direction D p p ω-direction D p t ω)*planted D q ω‖ ≤ 16 := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  have h := (abs_sub _ _).trans (add_le_add (directionBound D p p ω) (directionBound D p t ω))
  exact (mul_le_mul h (planted_abs_le D q ω) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem twigCovariance_continuous (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Continuous (fun z : (Level × Level) × Level => twigCovariance D z.1.1 z.1.2 z.2) := by
  let F (z : (Level × Level) × Level) (ω : Path.Point D) :=
    (direction D z.1.1 z.1.1 ω-direction D z.1.1 z.1.2 ω)*planted D z.2 ω
  apply continuous_of_dominated (μ := Path.law D) (F := F) (bound := fun _ => 16)
  · intro z
    have h₁ := directionMeasurable hN ht z.1.1 z.1.1
    have h₂ := directionMeasurable hN ht z.1.1 z.1.2
    have hp : Measurable (fun ω : Path.Point D => (z.2,ω)) := measurable_const.prodMk measurable_id
    have h₃ := (planted_joint_measurable D hN ht).comp hp
    exact ((h₁.sub h₂).mul h₃).aestronglyMeasurable
  · exact fun z => .of_forall (twigIntegrand_bound D z.1.1 z.1.2 z.2)
  · exact integrable_const _
  · filter_upwards with ω
    have h₁ := (direction_continuous D ω).comp
      (continuous_fst.fst.prodMk continuous_fst.fst : Continuous
        (fun z : (Level × Level) × Level => (z.1.1,z.1.1)))
    have h₂ := (direction_continuous D ω).comp (continuous_fst : Continuous
      (fun z : (Level × Level) × Level => z.1))
    have h₃ := (planted_continuous_levels D ω).comp (continuous_snd : Continuous
      (fun z : (Level × Level) × Level => z.2))
    exact (h₁.sub h₂).mul h₃

theorem twigCovariance_abs_le (D : Trial) (p t q : Level) : |twigCovariance D p t q| ≤ 16 := by
  have h := norm_integral_le_of_norm_le_const (μ:=Path.law D) (.of_forall (twigIntegrand_bound D p t q))
  simpa only [twigCovariance,Real.norm_eq_abs,probReal_univ,mul_one] using h

def thermalTwigField (D : Trial) (β : ℝ) (p : Level) : ℝ :=
  (1/2:ℝ)*(∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q*laterTwig D p t q
    ∂freeMeasure D ∂freeMeasure D)

theorem thermalTwigField_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) :
    Measurable (thermalTwigField D β) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun z : (Level × Level) × Level => twigScalarWeight D β z.1.1 z.1.2 z.2 *
    twigCovariance D z.1.1 z.1.2 z.2
  have hF : Measurable F := by
    unfold F
    have h₁ : Measurable (fun z : (Level × Level) × Level => twigScalarWeight D β z.1.1 z.1.2 z.2) := by
      change Measurable ((fun z : Level × Level × Level =>
        coefficientD β (imageProfile D) z.1 z.2.1 z.2.2) ∘
          (fun z : (Level × Level) × Level => (varianceMap D z.1.1,varianceMap D z.1.2,varianceMap D z.2)))
      exact (coefficientD_joint_measurable β hβ (imageProfile D)).comp
        (measureTriple_clock (varianceMap D) hφ.measurable)
    exact h₁.mul (twigCovariance_continuous D hN ht).measurable
  have h₁ := measure_tail_measurable ν Prod.snd measurable_snd F hF
  have h₂ := (measure_tail_measurable ν id measurable_id _ h₁).const_mul (1/2:ℝ)
  convert h₂ using 1
  funext p
  unfold thermalTwigField
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht'
  exact setIntegral_congr_fun measurableSet_Ioi fun q _ => by
    simp only [F,laterTwig_eq_covariance D hN ht ht'.le]

theorem thermalTwigField_abs_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (p : Level) :
    |thermalTwigField D β p| ≤ 8*signedTripleConstant β := by
  unfold thermalTwigField
  rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  have hK := signedTripleConstant_nonneg β
  refine (mul_le_mul_of_nonneg_left (freeTail_abs_le D p (show 0 ≤ 16*signedTripleConstant β by positivity)
    (fun t hpt => ?_)) (by norm_num)).trans_eq (by ring)
  apply freeTail_abs_le D t (by positivity)
  intro q htq
  rw [laterTwig_eq_covariance D hN ht hpt.le,abs_mul]
  have hD := coefficientD_abs_le β hβ (imageProfile D) (hφ hpt.le) (hφ htq.le)
  change |twigScalarWeight D β p t q| ≤ signedTripleConstant β*(varianceMap D p:ℝ) at hD
  exact (mul_le_mul (hD.trans (mul_le_of_le_one_right hK (varianceMap D p).property.2))
    (twigCovariance_abs_le D p t q) (abs_nonneg _) hK).trans_eq (mul_comm _ _)

end
end SKSharp.Thermal
