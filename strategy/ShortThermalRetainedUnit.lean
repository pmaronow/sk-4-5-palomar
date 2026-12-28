module
public import WeakClock
public import ShortThermalRetainedExact
public import ShortThermalDiagonalBalance

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Scalar
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def retainedScalarLong (D : Trial) (p : Level) (U : Option Level) : ℝ :=
  ∫ x, Paper.parisiHessian (thermalBeta D) (imageProfile D) (varianceMap D p,x)*
    (retainedDouble D p U x-2*(retainedMag D p x)^2) ∂retainedLaw D p

theorem retainedScalarLong_section (D : Trial) (h : WeakClock D) (p : Level) :
    SectionBounded (retainedScalarLong D p) := by
  let ν := (freeMeasure D).restrict (Ioi p)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have h₁ := retainedC₁_section D h p
  have h₂ := (retainedC₂_section D h p).signedSection ν
  have hconst : ∀ x : ℝ, SectionBounded (fun _ : Option Level => x) := fun x =>
    ⟨measurable_const,‖x‖,fun _ => le_rfl⟩
  have he := (((h₂.sub (h₁.const_mul (cdf D p))).sub (hconst (2*signedArm ν (retainedC₁ D p)))).add
    (hconst (2*cdf D p*retainedC₀ D p)))
  change SectionBounded (fun U => retainedActiveLong ν (cdf D p) (retainedC₂ D p) (retainedC₁ D p)
    (retainedC₀ D p) U) at he
  have hEq : (fun U => retainedActiveLong ν (cdf D p) (retainedC₂ D p) (retainedC₁ D p)
    (retainedC₀ D p) U) = retainedScalarLong D p := funext (retainedActiveLong_native D h p)
  exact hEq ▸ he

theorem retainedScalarLong_read (D : Trial) (h : WeakClock D) (p : Level) (U : Option Level) :
    retainedScalarLong D p U =
      match U with
      | none => coefficientSameOld (thermalBeta D) (imageProfile D) (varianceMap D p)
      | some u => coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u) := by
  let q := varianceMap D p
  let β := thermalBeta D
  let μ := imageProfile D
  let m := retainedMag D p
  let F := fun x => Paper.parisiHessian β μ (q,x) * (retainedDouble D p U x-2*(m x)^2)
  have hH : Measurable (fun x => Paper.parisiHessian β μ (q,x)) :=
    (continuous_parisiHessian_all β μ).measurable.comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((q:ℝ),x)))
  have hF : Measurable F := hH.mul ((retainedDouble_measurable D h p U).sub (((retainedMag_measurable D p).pow_const 2).const_mul 2))
  have hFb (x : ℝ) : ‖F x‖ ≤ 3 := by
    have hm : ‖m x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (retainedMag_bound D p x)
    have hs := retainedDouble_bound D p U x
    have hdiff : ‖retainedDouble D p U x-2*(m x)^2‖ ≤ 3 := (norm_sub_le _ _).trans (by
      rw [norm_mul,norm_pow,Real.norm_ofNat]
      linarith only [hm,hs])
    unfold F
    rw [norm_mul]
    exact (mul_le_mul (norm_parisiHessian_le_one_all β μ _) hdiff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change (∫ x, F x ∂retainedLaw D p) = _
  rw [retainedLaw_path D h p hF hFb]
  cases U <;> rfl

theorem retainedTraceCoeff_read (D : Trial) (h : WeakClock D) (p : Level) (U : Option Level) :
    retainedC₁ D p U - retainedC₀ D p =
      match U with
      | none => scalarTraceCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p)
      | some u => scalarBranchTraceCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u) := by
  let m := retainedMag D p
  let S := retainedDouble D p
  let F := fun x => (m x)^2*(S U x-(m x)^2)
  have hm := (retainedMag_measurable D p).pow_const 2
  have hF : Measurable F := hm.mul ((retainedDouble_measurable D h p U).sub hm)
  have hFb (x : ℝ) : ‖F x‖ ≤ 2 := by
    have hm : ‖m x‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (retainedMag_bound D p x)
    have hs := retainedDouble_bound D p U x
    have hdiff : ‖S U x-(m x)^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow]; linarith only [hm,hs])
    unfold F
    rw [norm_mul,norm_pow]
    exact (mul_le_mul hm hdiff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [retainedTraceCoeff_native D h p U]
  change (∫ x, F x ∂retainedLaw D p) = _
  rw [retainedLaw_path D h p hF hFb]
  cases U <;> rfl

theorem retainedLong_unit_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p : Level} (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    retainedLong D p (fun _ => 1) U = longitudinal D p - match U with
      | none => 0
      | some u => residualVariance D p u := by
  unfold retainedLong
  rw [retainedClip_eq p U hU]
  simp only [one_mul]
  cases U with
  | none => simpa only [sub_zero] using armLongitudinalRead_old D hN ht p
  | some u => exact armLongitudinalRead_fresh D hN ht (hU u rfl)

theorem retainedSignedTrace_unit_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {p : Level} (U : Option Level)
    (hU : ∀ u ∈ U, p ≤ u) :
    signedArm ((freeMeasure D).restrict (Ioi p)) (retainedTrace D p (fun _ => 1) U) =
      match U with
      | none => meanHessianCovariance D p
      | some u => branchHessianCovariance D p u := by
  rw [retainedTrace_signed D hN ht p U measurable_const zero_le_one (.of_forall fun _ => norm_one.le),retainedClip_eq p U hU]
  simp only [one_mul]
  cases U with
  | none =>
    simp_rw [integral_const_mul,armCovariance_matrix,sub_zero]
    unfold meanHessianCovariance
    ring
  | some u =>
    simp_rw [integral_const_mul,armCovariance_matrix]
    unfold branchHessianCovariance
    ring

theorem retainedLocalPrice_unit (D : Trial) (h : WeakClock D) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) :
    retainedLocalPrice D p (fun _ => 1) =
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p) (cdf D p)*longitudinal D p +
      (∫ u in Ioi p, coefficientSameFuture (thermalBeta D) (imageProfile D) (varianceMap D p) (varianceMap D u)*
        residualVariance D p u ∂freeMeasure D) + sameLevelTrace D (thermalBeta D) p := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let ν := (freeMeasure D).restrict (Ioi p)
  let a := cdf D p
  let j := longitudinal D p
  let β := thermalBeta D
  let μ := imageProfile D
  let q := varianceMap D p
  let C := retainedScalarLong D p
  let L := retainedLong D p (fun _ => 1)
  let T := retainedTrace D p (fun _ => 1)
  let e := retainedC₁ D p
  let k := retainedC₀ D p
  have hL := retainedLong_section D hN ht p (H := fun _ => 1) measurable_const zero_le_one
    (.of_forall fun _ => norm_one.le)
  have hT := retainedTrace_section D hN ht p (H := fun _ => 1) measurable_const zero_le_one
    (.of_forall fun _ => norm_one.le)
  have hC : SectionBounded C := retainedScalarLong_section D h p
  have he : SectionBounded e := retainedC₁_section D h p
  have hc : ∀ c : ℝ, SectionBounded (fun _ : Option Level => c) := fun c => ⟨measurable_const,‖c‖,fun _ => le_rfl⟩
  have hT₀ (U : Option Level) := retainedTrace_signed D hN ht p U
    (H := fun _ => 1) measurable_const zero_le_one (.of_forall fun _ => norm_one.le)
  unfold retainedLocalPrice
  simp_rw [← retainedTraceCoeff_native D h p,← hT₀]
  change signedArm ν (fun U => C U*L U+(e U-k)*signedArm ν (T U)) = _
  rw [signedArm_add_section ν (hC.mul hL) ((he.sub (hc k)).mul (hT.signedSection ν))]
  have hTrace : signedArm ν (fun U => (e U-k)*signedArm ν (T U)) = sameLevelTrace D β p := by
    unfold signedArm sameLevelTrace
    change (retainedC₁ D p none-retainedC₀ D p)*signedArm ν (T none) -
      (∫ u in Ioi p, (e (some u)-k)*signedArm ν (T (some u)) ∂freeMeasure D) = _
    rw [retainedTraceCoeff_read D h p none,
      show signedArm ν (T none) = _ from retainedSignedTrace_unit_read D hN ht (p := p) none (by simp)]
    apply congrArg (scalarTraceCoefficient β μ q * meanHessianCovariance D p - ·)
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : ∀ v ∈ (some u : Option Level), p ≤ v := fun _ hv => (Option.some.inj hv) ▸ hu.le
    change (retainedC₁ D p (some u)-retainedC₀ D p)*signedArm ν (T (some u)) = _
    rw [retainedTraceCoeff_read D h p (some u),retainedSignedTrace_unit_read D hN ht (some u) hu']
  rw [hTrace]
  congr 1
  have hl (u : Level) (hu : p < u) : L (some u) = j-residualVariance D p u :=
    retainedLong_unit_read D hN ht (some u) (fun _ hv => (Option.some.inj hv) ▸ hu.le)
  have hj : L none = j := by
    simpa only [sub_zero] using retainedLong_unit_read D hN ht (p := p) none (by simp)
  let R (U : Option Level) := j-L U
  have hR : SectionBounded R := (hc j).sub hL
  have hEq : (fun U => C U * L U) = fun U => C U*j - C U*R U := by
    funext U
    unfold R
    ring
  rw [hEq,signedArm_sub_section ν (hC.mul (hc j)) (hC.mul hR),signedArm_mul_const]
  have hBal : signedArm ν C = scalarDiagonalCoefficient β μ q a := by
    unfold signedArm C
    simp only [retainedScalarLong_read D h p none,retainedScalarLong_read D h p (some _)]
    exact sameLevel_scalar_balance D (CompactRow.trialVarianceClock_properties D h).2.1 β
      (thermalBeta_pos D h).ne' p
  rw [hBal]
  have hRes : signedArm ν (fun U => C U*R U) =
      -(∫ u in Ioi p, coefficientSameFuture β μ q (varianceMap D u)*residualVariance D p u ∂freeMeasure D) := by
    unfold signedArm
    dsimp only
    rw [show R none = 0 by simp only [R,hj,sub_self],mul_zero,zero_sub]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [C,retainedScalarLong_read D h p (some u),R,hl u hu]
    ring
  rw [hRes]
  ring

end
end SKSharp.Thermal
