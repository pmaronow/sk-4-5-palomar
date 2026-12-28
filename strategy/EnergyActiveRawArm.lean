module
public import EnergyActiveRawKernel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

open Heat Thermal

set_option maxHeartbeats 820000

private theorem physical_armCovariance_aestronglyMeasurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (i j : Fin D.N) :
    AEStronglyMeasurable (fun ω : Sample D => armCovariance D p U ω i j) (physicalLaw D) := by
  have hCraw : Measurable (fun ω : Sample D =>
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p ω.1 i j) :=
    (measurable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) p i j).comp measurable_fst
  have hCe : (fun ω : Sample D =>
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p ω.1 i j) =ᵐ[physicalLaw D]
        fun ω => spinCovariance D p ω.1 i j :=
    (covariance_ae_eq_native D hN hρ p).mono fun ω hw => congrFun (congrFun hw.symm i) j
  have hCm := hCraw.aestronglyMeasurable.congr hCe
  cases U with
  | none => simpa only [armCovariance,sub_zero] using hCm
  | some u =>
    have hE := futureCovariance_condExp D hN hρ (hU u rfl) i j
    have h : AEStronglyMeasurable (fun ω => expectedFutureCovariance D p u ω i j) (physicalLaw D) :=
      (integrable_condExp.congr hE).aestronglyMeasurable
    exact hCm.sub h

private def armCrossCharge (D : Trial) (i j : Fin D.N) (σ : SpinPair D) : ℝ :=
  Paper.spinSign (σ.1 i)*Paper.spinSign (σ.2 j)

private def armCrossRead (D : Trial) (p : Level) (U : Option Level) (i j : Fin D.N) (ω : Sample D) : ℝ :=
  ∫ σ, armCrossCharge D i j σ ∂rawActiveArm D p U ω

private def armCrossTarget (D : Trial) (p : Level) (U : Option Level) (i j : Fin D.N) (ω : Sample D) : ℝ :=
  meanComponent D p i ω*meanComponent D p j ω+armCovariance D p U ω i j

private theorem nativeActiveArm_crossTest (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (i j : Fin D.N) :
    (armCrossRead D p U i j ∘ standardSKMarkedCompression) =ᵐ[trialNativeLaw D hρ]
      (armCrossTarget D p U i j ∘ standardSKMarkedCompression) := by
  filter_upwards [nativeArm_product D hρ hN p U hU i j] with z hz
  change (∫ σ, armCrossCharge D i j σ ∂rawActiveArm D p U (standardSKMarkedCompression z)) =
    armCrossTarget D p U i j (standardSKMarkedCompression z)
  rw [← rawActiveArm_completed D hρ p U hU]
  exact hz

private theorem rawActiveArm_cross (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) (i j : Fin D.N) :
    armCrossRead D p U i j =ᵐ[physicalLaw D] armCrossTarget D p U i j := by
  have hM : Measurable (armCrossRead D p U i j) :=
    (measurable_of_finite (armCrossCharge D i j)).stronglyMeasurable.integral_kernel.measurable
  have hm := (meanComponent_measurable D p i).mul (meanComponent_measurable D p j)
  have hg : AEStronglyMeasurable (armCrossTarget D p U i j) (physicalLaw D) :=
    hm.aestronglyMeasurable.add (physical_armCovariance_aestronglyMeasurable D hN hρ p U hU i j)
  exact raw_eq_of_completed D hρ _ _ hM hg (nativeActiveArm_crossTest D hN hρ p U hU i j)

theorem rawActiveArm_covariance (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) :
    ∀ᵐ ω ∂Path.law D, activeCovariance D (rawActiveArm D p U ω) (Path.x D p ω) = rawArmMatrix D p U ω := by
  let _ := rawActiveArm_markov D p U
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [ae_all_iff.mpr (rawActiveArm_old_mean D hρ p U hU),
    ae_all_iff.mpr (rawActiveArm_new_mean D hρ p U hU),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (rawActiveArm_cross D hN hρ p U hU i))]
      with ω hM hM' hC
  ext i j
  let m := fun i => meanComponent D p i ω
  let S := fun (i : Fin D.N) (σ : Configuration D.N) => Paper.spinSign (σ i)
  let Q := rawActiveArm D p U ω
  let c := (Real.sqrt (D.N:ℝ))⁻¹
  have he (σ : SpinPair D) :
      (Path.unitSpin D σ.1 - Path.x D p ω) i * (Path.unitSpin D σ.2 - Path.x D p ω) j =
        c^2*(S i σ.1*S j σ.2 - (m i*S j σ.2 + m j*S i σ.1) + m i*m j) := by
    change (c*S i σ.1-c*m i)*(c*S j σ.2-c*m j) = _
    ring
  simp only [activeCovariance,Matrix.of_apply]
  simp_rw [he,integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  change c^2*((∫ σ, S i σ.1*S j σ.2 ∂Q) -
    (∫ σ, m i*S j σ.2 + m j*S i σ.1 ∂Q) + ∫ _, m i*m j ∂Q) = _
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul, integral_const]
  change c^2*((∫ σ, S i σ.1*S j σ.2 ∂Q) -
    (m i*(∫ σ, S j σ.2 ∂Q)+m j*(∫ σ, S i σ.1 ∂Q)) + Q.real Set.univ*(m i*m j)) = _
  change (∀ k, (∫ σ, S k σ.1 ∂Q) = m k) at hM
  change (∀ k, (∫ σ, S k σ.2 ∂Q) = m k) at hM'
  change (∀ k l, (∫ σ, S k σ.1*S l σ.2 ∂Q) = m k*m l+armCovariance D p U ω k l) at hC
  rw [hC i j, hM i, hM' j, probReal_univ, one_mul]
  have hc : c^2 = (D.N:ℝ)⁻¹ := by unfold c; rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hc]
  cases U <;>
    simp only [rawArmMatrix,covarianceMatrix,covarianceDifference,armCovariance,sub_zero,
      Matrix.smul_apply,Matrix.sub_apply,Matrix.of_apply,smul_eq_mul] <;> ring

end
end SKSharp.Energy
