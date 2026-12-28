module
public import WeakClock
public import ShortThermalRetainedCollapse
public import ShortThermalRetainedScalarRegularity
public import ShortThermalScalarStarTable
public import ShortThermalAdmissible

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def retainedEntry (D : Trial) (p : Level) : C(Paper.Overlap,ℝ) → ℝ :=
  fun W => parisiPhysicalRestartEndpoint (thermalBeta D) (imageProfile D) 0 (varianceMap D p)
    (varianceMap D p).property.1 (0,W)

def retainedLaw (D : Trial) (p : Level) : Measure ℝ := canonicalWienerMeasure.map (retainedEntry D p)

theorem retainedEntry_measurable (D : Trial) (h : WeakClock D) (p : Level) :
    Measurable (retainedEntry D p) :=
  (measurable_parisiPhysicalRestartEndpoint (thermalBeta D) (thermalBeta_pos D h).ne' (imageProfile D)
    0 (varianceMap D p) (varianceMap D p).property.1).comp (measurable_const.prodMk measurable_id)

theorem retainedLaw_probability (D : Trial) (h : WeakClock D) (p : Level) :
    IsProbabilityMeasure (retainedLaw D p) := by
  constructor
  rw [retainedLaw,Measure.map_apply (retainedEntry_measurable D h p) MeasurableSet.univ,preimage_univ,measure_univ]

theorem compactTransition_retainedLaw (D : Trial) (h : WeakClock D) (p : Level)
    {F : ℝ → ℝ} (hF : Measurable F) :
    compactTransition (thermalBeta D) (imageProfile D) 0 (varianceMap D p) F 0 = ∫ x, F x ∂retainedLaw D p := by
  rw [retainedLaw,integral_map (retainedEntry_measurable D h p).aemeasurable hF.aestronglyMeasurable,
    compactTransition_of_le _ _ (varianceMap D p).property.1]
  rfl

theorem retainedLaw_path (D : Trial) (h : WeakClock D) (p : Level) {F : ℝ → ℝ}
    (hF : Measurable F) {B : ℝ} (hFb : ∀ x, ‖F x‖ ≤ B) :
    (∫ x, F x ∂retainedLaw D p) = ∫ ω, F (scalarField (thermalBeta D) (imageProfile D) (varianceMap D p) ω)
      ∂canonicalBrownianMeasure := by
  rw [← compactTransition_retainedLaw D h p hF,scalarTransition_root_expectation _ (thermalBeta_pos D h).ne' _ _ hF hFb]
  simp_rw [← scalarField_eq_optimalStateReal (thermalBeta D) (thermalBeta_pos D h).ne' (imageProfile D) (varianceMap D p)]

def retainedMag (D : Trial) (p : Level) : ℝ → ℝ :=
  singleScalarArm (thermalBeta D) (imageProfile D) (varianceMap D p)

def retainedDouble (D : Trial) (p : Level) (U : Option Level) : ℝ → ℝ :=
  doubleScalarArm (thermalBeta D) (imageProfile D) (varianceMap D p) (U.map (varianceMap D))

def retainedScalarConstant (D : Trial) (p : Level) : ℝ :=
  (∫ x, (retainedMag D p x)^2 ∂retainedLaw D p)^2

def retainedC₂ (D : Trial) (p : Level) (U V : Option Level) : ℝ :=
  scalarCenteredRead (retainedLaw D p) (retainedScalarConstant D p)
    (fun x => retainedDouble D p U x * retainedDouble D p V x)

def retainedC₁ (D : Trial) (p : Level) (U : Option Level) : ℝ :=
  scalarCenteredRead (retainedLaw D p) (retainedScalarConstant D p)
    (fun x => retainedDouble D p U x * (retainedMag D p x)^2)

def retainedC₀ (D : Trial) (p : Level) : ℝ :=
  scalarCenteredRead (retainedLaw D p) (retainedScalarConstant D p)
    (fun x => (retainedMag D p x)^2 * (retainedMag D p x)^2)

theorem retainedMag_measurable (D : Trial) (p : Level) : Measurable (retainedMag D p) :=
  ((continuous_scalarMagnetization (thermalBeta D) (imageProfile D)).comp (continuous_const.prodMk continuous_id)).measurable

theorem retainedMag_bound (D : Trial) (p : Level) (x : ℝ) : ‖retainedMag D p x‖ ≤ 1 :=
  scalarMagnetization_bound _ _ _ x

theorem retainedDouble_none (D : Trial) (p : Level) (x : ℝ) : retainedDouble D p none x = 1 := rfl

theorem retainedDouble_some (D : Trial) (p u : Level) (x : ℝ) :
    retainedDouble D p (some u) x =
      scalarFutureVariance (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u) x := rfl

theorem retainedDouble_joint_measurable (D : Trial) (h : WeakClock D) (p : Level) :
    Measurable (fun z : Level × ℝ => retainedDouble D p (some z.1) z.2) := by
  let β := thermalBeta D
  let μ := imageProfile D
  let a := varianceMap D p
  let F (z : Level × Level × ℝ) := scalarFutureVariance β μ z.1 z.2.1 z.2.2
  have hF : Continuous F := continuous_conditionalMoment β μ (MvPolynomial.X 0^2)
  have hφ := (CompactRow.trialVarianceClock_properties D h).2.1.monotone.measurable
  let X : Level × ℝ → Level × Level × ℝ := fun z => (a,varianceMap D z.1,z.2)
  have hX : Measurable X := measurable_const.prodMk ((hφ.comp measurable_fst).prodMk measurable_snd)
  change Measurable (F ∘ X)
  exact hF.measurable.comp hX

theorem retainedDouble_measurable (D : Trial) (h : WeakClock D) (p : Level) (U : Option Level) :
    Measurable (retainedDouble D p U) := by
  cases U with
  | none => exact measurable_const
  | some u =>
    let P : ℝ → Level×ℝ := fun x => (u,x)
    change Measurable ((fun z : Level×ℝ => retainedDouble D p (some z.1) z.2) ∘ P)
    exact (retainedDouble_joint_measurable D h p).comp (measurable_const.prodMk measurable_id : Measurable P)

theorem retainedDouble_bound (D : Trial) (p : Level) (U : Option Level) (x : ℝ) : ‖retainedDouble D p U x‖ ≤ 1 := by
  cases U with
  | none => simp [retainedDouble_none]
  | some u =>
    rw [retainedDouble_some]
    unfold scalarFutureVariance conditionalMoment
    refine (norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (C := 1) (.of_forall fun W => ?_)).trans_eq (by simp)
    simp only [polynomialJetField,map_pow,MvPolynomial.eval_X,zero_add,parisiSpatialJet_one,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (magField_bound _ _ _ _)

theorem retainedScalarPartnerMass (D : Trial) (h : WeakClock D) (p : Level) (x : ℝ) :
    activeArmScalarMass ((freeMeasure D).restrict (Ioi p)) (cdf D p) (retainedMag D p) (retainedDouble D p) x =
      Paper.parisiHessian (thermalBeta D) (imageProfile D) (varianceMap D p,x) := by
  unfold activeArmScalarMass signedArm
  simp only [retainedDouble_none,retainedDouble_some]
  have he := scalar_hessian_physicalTail D (CompactRow.trialVarianceClock_properties D h).2.1
    (thermalBeta D) (thermalBeta_pos D h).ne' p x
  rw [he]
  change (1 - ∫ u in Ioi p, scalarFutureVariance (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u) x
      ∂freeMeasure D) - cdf D p*(retainedMag D p x)^2 = _
  unfold retainedMag singleScalarArm SKSharp.Scalar.scalarMagnetization
  ring

theorem retainedC₁_section (D : Trial) (h : WeakClock D) (p : Level) : SectionBounded (retainedC₁ D p) := by
  let _ := retainedLaw_probability D h p
  let m := retainedMag D p
  let S := retainedDouble D p
  let k := retainedScalarConstant D p
  let f : Level × ℝ → ℝ := fun z => S (some z.1) z.2 * (m z.2)^2
  have hf : Measurable f := (retainedDouble_joint_measurable D h p).mul
    (((retainedMag_measurable D p).comp measurable_snd).pow_const 2)
  refine ⟨hf.stronglyMeasurable.integral_prod_right'.measurable.sub measurable_const,1+‖k‖,fun U => ?_⟩
  have hfb (x : ℝ) : ‖S U x * (m x)^2‖ ≤ 1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (retainedMag_bound D p x))).trans
      (retainedDouble_bound D p U x)
  apply (norm_sub_le _ _).trans
  apply add_le_add_left
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := retainedLaw D p) (.of_forall hfb)

theorem retainedC₂_section (D : Trial) (h : WeakClock D) (p : Level) : TwoSectionsBounded (retainedC₂ D p) := by
  let _ := retainedLaw_probability D h p
  exact scalarCenteredProduct_sections (retainedLaw D p) (retainedScalarConstant D p) (retainedDouble D p)
    (retainedDouble_measurable D h p none) (retainedDouble_joint_measurable D h p) (retainedDouble_bound D p)

theorem retainedActiveLong_native (D : Trial) (h : WeakClock D) (p : Level) (U : Option Level) :
    retainedActiveLong ((freeMeasure D).restrict (Ioi p)) (cdf D p) (retainedC₂ D p) (retainedC₁ D p)
      (retainedC₀ D p) U =
      ∫ x, Paper.parisiHessian (thermalBeta D) (imageProfile D) (varianceMap D p,x)*
        (retainedDouble D p U x-2*(retainedMag D p x)^2) ∂retainedLaw D p := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ := retainedLaw_probability D h p
  have hn : ((freeMeasure D).restrict (Ioi p)).real univ = 1-cdf D p := by
    rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,freeMeasure_tailMass]
  have he := signedRootActiveCancellation ((freeMeasure D).restrict (Ioi p)) (retainedLaw D p)
    (cdf D p) (retainedScalarConstant D p) (retainedMag D p) (retainedDouble D p) hn
    (retainedMag_measurable D p) (retainedMag_bound D p) (retainedDouble_measurable D h p none)
    (retainedDouble_joint_measurable D h p) (retainedDouble_bound D p) U
  simp_rw [retainedScalarPartnerMass D h p] at he
  have hC₁ : (fun V => scalarCenteredRead (retainedLaw D p) (retainedScalarConstant D p)
      (fun x => (retainedMag D p x)^2*retainedDouble D p V x)) = retainedC₁ D p := by
    funext V
    unfold retainedC₁
    congr 1
    exact funext fun _ => mul_comm _ _
  rw [hC₁] at he
  change (signedArm ((freeMeasure D).restrict (Ioi p)) (retainedC₂ D p U)-cdf D p*retainedC₁ D p U) -
    (2*signedArm ((freeMeasure D).restrict (Ioi p)) (retainedC₁ D p)-2*cdf D p*retainedC₀ D p) = _ at he
  convert he using 1
  unfold retainedActiveLong
  ring

theorem retainedTraceCoeff_native (D : Trial) (h : WeakClock D) (p : Level) (U : Option Level) :
    retainedC₁ D p U - retainedC₀ D p =
      ∫ x, (retainedMag D p x)^2*(retainedDouble D p U x-(retainedMag D p x)^2) ∂retainedLaw D p := by
  let _ := retainedLaw_probability D h p
  let m := retainedMag D p
  let S := retainedDouble D p
  have hm := (retainedMag_measurable D p).pow_const 2
  have hmb (x) : ‖(m x)^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (retainedMag_bound D p x)
  have h₁ : Integrable (fun x => S U x * (m x)^2) (retainedLaw D p) := by
    apply bounded_integrable _ ((retainedDouble_measurable D h p U).mul hm) (B := 1)
    intro x
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hmb x)).trans (retainedDouble_bound D p U x)
  have h₂ : Integrable (fun x => (m x)^2*(m x)^2) (retainedLaw D p) := by
    apply bounded_integrable _ (hm.mul hm) (B := 1)
    intro x
    rw [Pi.mul_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hmb x)).trans (hmb x)
  exact traceRootActiveCancellation (retainedLaw D p) (retainedScalarConstant D p) m (S U) h₁ h₂

end
end SKSharp.Thermal
