module
public import QuantitativeFollowup.FollowupCavityCppZeroResponseFutureAgreementScalar
public import FourPapersCommon.MixedFiniteDiffusionLaw
public import Targets.Section4Stationarity

@[expose] public section

open Set MeasureTheory ProbabilityTheory SpinGlass SpinGlass.Targets
open FourPapersCommon OverlapPaper QuantitativeFollowup
open scoped NNReal

namespace SKSharp.TwoCopy
noncomputable section

set_option maxHeartbeats 1500000

private theorem pairedSecondMean_scalarDepth {k : ℕ} (s : RSBScheme k)
    (β : ℝ) (p : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (x y : Fin 1 → ℝ) :
    pairedSecondMean (s.m (k+1-p)) (β^2*(s.q (k+2-p)-s.q (k+1-p)))
      (fun _ z => parisiF s β p (z 0)) (fun _ z => f (z 0)) x y =
      ∫ z, f z ∂cavityScalarDepthKernel s β p (y 0) := by
  let m := s.m (k+1-p)
  let v := β^2*(s.q (k+2-p)-s.q (k+1-p))
  let T (z : ℝ) := y 0+Real.sqrt v*z
  let E (z : ℝ) := Real.exp (m*parisiF s β p (T z))
  have hT : Measurable T := by unfold T; fun_prop
  have hE : Measurable E := ((parisiF_measurable s β p).comp hT).const_mul m |>.exp
  have htilt : (fun z => m*cavityScalarFinite s β p (T z)) =
      fun z => m*parisiF s β p (T z)+m*Real.log 2 := by
    funext z
    rw [cavityScalarFinite]
    ring
  rw [cavityScalarDepthKernel_apply]
  change _ = ∫ z, f z ∂((gaussianReal 0 1).tilted (fun z => m*cavityScalarFinite s β p (T z))).map T
  rw [htilt, tilted_add_const_eq, integral_map hT.aemeasurable hf.aestronglyMeasurable,
    integral_tilted]
  have hden := integral_piGauss_eval (0 : Fin 1) E hE.aestronglyMeasurable
  have hweight (z : Fin 1 → ℝ) :
      tiltWeightPi 1 m v (fun w => parisiF s β p (w 0)) y z =
        E (z 0)/(∫ w, E w ∂gaussianReal 0 1) := by
    unfold tiltWeightPi
    change (if m = 0 then 1 else E (z 0)/(∫ w, E (w 0) ∂piGauss 1)) = _
    rw [hden]
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
      have hEone (w : ℝ) : E w = 1 := by simp only [E, hm, zero_mul, Real.exp_zero]
      simp_rw [hEone]
      simp
    · rw [ite_eq_right hm]
  unfold pairedSecondMean pairedTiltMean
  change (∫ z, f (T (z 0)) * tiltWeightPi 1 m v (fun w => parisiF s β p (w 0)) y z ∂piGauss 1) =
    ∫ z, (E z/(∫ w, E w ∂gaussianReal 0 1)) • f (T z) ∂gaussianReal 0 1
  simp_rw [hweight]
  simpa only [smul_eq_mul,mul_comm] using
    integral_piGauss_eval (0 : Fin 1)
      (fun z => f (T z) * (E z/(∫ w, E w ∂gaussianReal 0 1)))
      (((hf.comp hT).mul (hE.div_const _)).aestronglyMeasurable)

private theorem varianceQ_zero_eq_kernel {k : ℕ} (s : RSBScheme k) (β : ℝ)
    {r : ℕ} (hr0 : 1 ≤ r) (hr : r ≤ k+1) {j : ℕ} (hj : j ≤ r-1)
    (x y : Fin 1 → ℝ) :
    section4VarianceQ s β r (s.m (r-1)) j 0 x y =
      sourceKernelExpectation (fun i => cavityScalarDepthKernel s β (k+2-r+i)) (j+1)
        (fun z => (parisiFDeriv s β (k+2-r) z)^2) (y 0) := by
  have hv : (0:ℝ) ∈ Icc 0 (β^2*(s.q r-s.q (r-1))) :=
    ⟨le_rfl, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (s.q_mono' r (by omega) (r-1) (by omega)))⟩
  have hf : Measurable (fun z => (parisiFDeriv s β (k+2-r) z)^2) :=
    (parisiF_C2_props s β (k+2-r)).2.1.pow_const 2
  induction j generalizing y with
  | zero =>
      simp only [section4VarianceQ, sub_zero, parisiStep_zero_var, stepD1_parisiF_zero_variance,
        sourceKernelExpectation, Nat.add_zero]
      simpa only [show k+1-(k+2-r)=r-1 by omega, Nat.sub_sub_self (show r≤k+2 by omega)]
        using pairedSecondMean_scalarDepth s β (k+2-r) _ hf x y
  | succ j ih =>
      rw [section4VarianceQ, sourceKernelExpectation]
      dsimp only
      rw [section4Cascade_baseline s β hr0 hr hv (j := j) (by omega)]
      simp only [pairedSecondMean]
      rw [funext (ih (by omega))]
      have he := pairedSecondMean_scalarDepth s β (k+2-r+(j+1))
        (sourceKernelExpectation (fun i => cavityScalarDepthKernel s β (k+2-r+i)) (j+1)
          (fun z => (parisiFDeriv s β (k+2-r) z)^2))
        (sourceKernelExpectation_measurable _ _ hf _) x y
      simpa only [pairedSecondMean, show k+1-(k+2-r+(j+1))=k+2-(k+2-r+2+j) by omega,
        show k+2-(k+2-r+(j+1))=k+2-(k+2-r+2+j)+1 by omega,
        show k+2-r+1+j=k+2-r+(j+1) by omega] using he

theorem schemeResponse {k : ℕ} (s : RSBScheme k) {β u : ℝ} (hβ : 0 < β)
    {r : ℕ} (hr0 : 1 ≤ r) (hr : r ≤ k+1) (hq : s.q r = u) :
    section4TVarianceQ s β 0 r (s.m (r-1)) (β^2*(s.q r-u)) =
      FRSB.Gamma β (Paper.parisiSchemeMeasure s) u := by
  rw [← hq, sub_self, mul_zero, section4TVarianceQ,
    varianceQ_zero_eq_kernel s β hr0 hr le_rfl, show r-1+1=r by omega]
  let ξ := AdmissibleEvenMixture.quadratic (β^2) (sq_pos_of_pos hβ)
  let μ := Paper.parisiSchemeMeasure s
  let f (z : ℝ) := (Paper.parisiGradient β μ (s.q r,z))^2
  have hf : Measurable f := (((Paper.continuous_parisiGradient β μ).comp
    (continuous_const.prodMk continuous_id)).pow 2).measurable
  have hb (z : ℝ) : |f z| ≤ 1 := by
    dsimp only [f]
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    simpa only [Real.norm_eq_abs] using Paper.norm_parisiGradient_le_one β μ (s.q r,z)
  have htest : (fun z => (parisiFDeriv s β (k+2-r) z)^2) = f := by
    funext z
    dsimp only [f,μ]
    rw [← cavityFutureAgreement_scalar_gradient_node s β hβ (k+2-r) (by omega),
      Nat.sub_sub_self (show r≤k+2 by omega)]
  rw [htest, sourceKernelExpectation_congr_kernels _
    (fun i => mixedSchemeScalarStep ξ s (0+r-1-i)) r
    (fun i hi => by
      rw [cavityFutureAgreement_scalar_depth_kernel s β hβ (k+2-r+i) (by omega)]
      congr 1
      omega),
    scalar_reverse_endpoint_mean ξ s 0 r (by omega) f hf 1 zero_le_one hb,
    ← mixedState_schemeEndpoint_law ξ 0 s (by omega),
    integral_map (measurable_mixedState ξ 0 μ ⟨s.q_nonneg (by omega),s.q_le_one (by omega)⟩).aemeasurable
      hf.aestronglyMeasurable]
  unfold FRSB.Gamma
  apply integral_congr_ae
  exact .of_forall fun ω => by
    simp only [f, μ, FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one,
      FRSB.optimalStateReal_eq_selected β hβ.ne', mixedState, ξ, mixedBeta,
      AdmissibleEvenMixture.quadratic_variance, Real.sqrt_sq hβ.le,
      mixedMeasure_quadratic, AdmissibleEvenMixture.quadratic_clock]

end
end SKSharp.TwoCopy
