module
public import SKUpper.Assemblies.II.MarkedLimitObservableAdapterV2
public import QuantitativePaper.VectorMeanProductMovingTime
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import FourPapersCommon.JointDerivativeContinuity

@[expose] public section
noncomputable section

open Filter MeasureTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal ContDiff

namespace SKUpper

set_option maxHeartbeats 1000000 in

private theorem continuous_vectorMeasureHessian_profile
    (N : ℕ) (β t : ℝ) (ht : t ≤ 1) :
    Continuous (fun z : (Paper.ParisiMeasure × Level × (Couplings N × ℝ)) × Field N =>
      vectorMeasureHessian z.1.1 β t z.1.2.1 z.1.2.2 z.2) := by
  let G : (Paper.ParisiMeasure × Level × (Couplings N × ℝ)) × Field N → Field N :=
    fun z => vectorMeasureGradient z.1.1 β t z.1.2.1 z.1.2.2 z.2
  have hG : Continuous G := by
    apply SeqContinuous.continuous
    intro zs z hz
    let params : (Paper.ParisiMeasure × Level × (Couplings N × ℝ)) × Field N →
        Level × VectorParameter N := fun v => (v.1.2.1, (v.1.2.2, v.2))
    have hparams_cont : Continuous params :=
      continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd)
    have hprofiles : Tendsto (fun k => (zs k).1.1) atTop (𝓝 z.1.1) :=
      (continuous_fst.fst.tendsto z).comp hz
    have hu := tendstoUniformly_vectorMeasureGradient_of_weak (n := N) β t ht hprofiles
    have hh := hu.tendsto_comp (continuous_vectorMeasureGradient z.1.1 β t ht).continuousAt
      ((hparams_cont.tendsto z).comp hz)
    simpa only [G, params, Function.comp_def] using hh
  have hsG (a : Paper.ParisiMeasure × Level × (Couplings N × ℝ)) :
      ContDiff ℝ ∞ (fun x => G (a,x)) :=
    contDiff_vectorMeasureGradient a.1 β t ht a.2.1 a.2.2
  have hbG (a : Paper.ParisiMeasure × Level × (Couplings N × ℝ)) (x : Field N) :
      ‖iteratedFDeriv ℝ 2 (fun y => G (a,y)) x‖ ≤ vectorSpatialJetBound N 3 := by
    have he := funext (vectorMeasureGradient_eq_gradient a.1 β t ht a.2.1 a.2.2)
    change ‖iteratedFDeriv ℝ 2 (vectorMeasureGradient a.1 β t a.2.1 a.2.2) x‖ ≤ _
    rw [he, norm_iteratedFDeriv_gradient]
    exact norm_vectorMeasureTailPotential_jet_le_uniform a.1 β t ht a.2.1 a.2.2 3 (by omega) x
  have hcD := continuous_fderiv_family_of_uniform_secondJet G hG hsG
    (vectorSpatialJetBound N 3) (vectorSpatialJetBound_nonneg N 3) hbG
  convert hcD using 1
  funext z
  exact (hasFDerivAt_vectorMeasureGradient z.1.1 β t ht z.1.2.1 z.1.2.2 z.2).fderiv.symm

def MarkedLimitRestartSpinWeightStabilityStatementV2 : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (profiles : ℕ → Profile D.s), Tendsto (fun n => (profiles n).val) atTop (𝓝 D.profile.val) →
    ∀ (w : VectorDisorderBrownianSample D.N) (q : Level) (levels : ℕ → Level),
      Tendsto levels atTop (𝓝 q) → ∀ σ : Configuration D.N,
      Tendsto (fun n => restartSpinWeight (atProfile D (profiles n)) (levels n) w σ)
        atTop (𝓝 (restartSpinWeight D q w σ))

theorem markedLimitMovingObservableStability_of_restartSpinWeights :
    MarkedLimitRestartSpinWeightStabilityStatementV2 → MarkedLimitMovingObservableStabilityStatementV2 := by
  intro hweights D hN hρ profiles hprofiles w q levels hlevels
  have hstate := tendsto_vectorMeasureState_of_weak_and_time D.β (oldTime D) (oldTimeBound D)
    hprofiles hlevels w
  have hmean := tendsto_vectorMeasureSpinMean_of_weak_and_time D.β (oldTime D) (oldTimeBound D)
    hprofiles hlevels w
  have hmean_i (i : Fin D.N) := ((EuclideanSpace.proj i).continuous.tendsto _).comp hmean
  have hhess := ((continuous_vectorMeasureHessian_profile D.N D.β (oldTime D) (oldTimeBound D)).tendsto
    ((D.profile.val,q,w.1), _)).comp (hprofiles.prodMk_nhds (hlevels.prodMk_nhds
      tendsto_const_nhds) |>.prodMk_nhds hstate)
  have hhess_ij (i j : Fin D.N) := ((EuclideanSpace.proj i).continuous.tendsto _).comp
    ((((ContinuousLinearMap.apply ℝ (Field D.N)) (EuclideanSpace.single j 1)).continuous.tendsto _).comp hhess)
  have hcov_ij (i j : Fin D.N) :
      Tendsto (fun n => spinCovariance (atProfile D (profiles n)) (levels n) w i j)
        atTop (𝓝 (spinCovariance D q w i j)) := by
    unfold spinCovariance
    exact (tendsto_finsetSum _ fun σ _ =>
      (hweights D hN hρ profiles hprofiles w q levels hlevels σ).const_mul
        (Paper.spinSign (σ i) * Paper.spinSign (σ j))).sub ((hmean_i i).mul (hmean_i j))
  exact hstate.prodMk_nhds ((tendsto_pi_nhds.mpr hmean_i).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hhess_ij i))).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hcov_ij i)))))

set_option maxHeartbeats 1000000 in

private theorem tendsto_cavityVectorEndpointSpinKernel_singleton {N : ℕ}
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    {profiles : ℕ → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure}
    (hprofiles : Tendsto profiles atTop (𝓝 μ))
    {levels : ℕ → Level} {q : Level} (hlevels : Tendsto levels atTop (𝓝 q))
    (p : Couplings N × ℝ) {xs : ℕ → Field N} {x : Field N} (hx : Tendsto xs atTop (𝓝 x))
    (σ : Configuration N) :
    Tendsto (fun n => (cavityVectorEndpointSpinKernel (profiles n) β t ht.le (levels n)
      (p,xs n)).real {σ}) atTop (𝓝 ((cavityVectorEndpointSpinKernel μ β t ht.le q (p,x)).real {σ})) := by
  classical
  let η := Real.sqrt ((1-t)*β^2)
  have hη : η ≠ 0 := (Real.sqrt_pos.2 (mul_pos (sub_pos.mpr ht) (sq_pos_of_ne_zero hβ))).ne'
  let A := standardSKOffDiagonalModel N β t hβ ht
  let g : AnisotropicDisorder N := WithLp.toLp 2 (fun e =>
    (standardSKCouplingEquiv N e).elim p.1 (fun _ => 0))
  let p₀ : Couplings N × ℝ := (p.1, 0)
  have hg : standardSKOffDiagonalCompression g = p₀ := by
    apply Prod.ext
    · funext e
      change (standardSKCouplingEquiv N ⟨e.1, e.2.le⟩).elim p.1 (fun _ => 0) = p.1 e
      simp [standardSKCouplingEquiv, e.2]
    · rfl
  let restart (ν : Paper.ParisiMeasure) (a : Level) (y : Field N) (W : VectorWienerPath N) :=
    vectorNoiseRestartStatePath (vectorMeasureDriftData ν β t ht.le) η a ((p₀,y),W) (1-(a:ℝ))
  have hpath (ν : Paper.ParisiMeasure) (a : Level) (y : Field N) (W : VectorWienerPath N) :
      restart ν a y W = η • anisotropicRestartNoiseStatePath A ν a ((g,η⁻¹ • y),W) (1-(a:ℝ)) := by
    have hr : 1-(a:ℝ) ∈ Icc (0:ℝ) (vectorRestartHorizon a) := by
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)]
      exact ⟨sub_nonneg.mpr a.property.2, le_rfl⟩
    have hs := standardSKOffDiagonalRestartNoiseState ν β t hβ ht a g (η⁻¹ • y) W _ hr
    change η • anisotropicRestartNoiseStatePath A ν a ((g,η⁻¹ • y),W) (1-(a:ℝ)) =
      vectorNoiseRestartStatePath (vectorMeasureDriftData ν β t ht.le) η a
        ((standardSKOffDiagonalCompression g, η • (η⁻¹ • y)), W) (1-(a:ℝ)) at hs
    rw [hg, smul_smul, mul_inv_cancel₀ hη, one_smul] at hs
    exact hs.symm
  let test : Configuration N → ℝ := ({σ} : Set (Configuration N)).indicator (fun _ => 1)
  let F : VectorState N → ℝ := fun v => terminalMean (vectorTerminalExponent N β t v.1 v.2) test
  have hF : Continuous F := continuous_vectorTerminalMean_joint β t test
  have htest (τ : Configuration N) : |test τ| ≤ 1 := by
    by_cases h : τ = σ <;> simp [test, h]
  have hatom (ν : Paper.ParisiMeasure) (a : Level) (y : Field N) :
      (cavityVectorEndpointSpinKernel ν β t ht.le a (p,y)).real {σ} =
        ∫ W, F (p₀, restart ν a y W) ∂vectorWienerMeasure N := by
    rw [cavityVectorEndpointSpinKernel_removeDiagonal]
    simpa only [test, F, restart, η, integral_indicator_const _ (measurableSet_singleton σ),
      smul_eq_mul, mul_one] using cavityVectorEndpointSpinKernel_mean ν β t ht.le a test (p₀,y)
  simp_rw [hatom]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · refine .of_forall fun n => ?_
    have hpair : Measurable (fun W : VectorWienerPath N => ((p₀, xs n), W)) :=
      measurable_const.prodMk measurable_id
    have hcomp := hF.measurable.comp ((measurable_cavityVectorEndpointAdvance (n := N)
      (profiles n) β t ht.le (levels n)).comp hpair)
    simpa only [restart, η, cavityVectorEndpointAdvance, Function.comp_def] using hcomp.aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun W => by
      rw [Real.norm_eq_abs]
      exact terminalMean_bound _ _ 1 htest
  · exact integrable_const _
  · exact .of_forall fun W => by
      simp_rw [hpath]
      have hduration : Tendsto (fun n => 1-(levels n:ℝ)) atTop (𝓝 (1-(q:ℝ))) :=
        tendsto_const_nhds.sub ((continuous_subtype_val.tendsto q).comp hlevels)
      have hrestart := tendsto_anisotropicRestartNoiseStatePath_profile_level A hprofiles g hlevels
        (hx.const_smul η⁻¹) W hduration
        (fun n => ⟨sub_nonneg.mpr (levels n).property.2,le_rfl⟩) ⟨sub_nonneg.mpr q.property.2,le_rfl⟩
      exact (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hrestart.const_smul η))

theorem markedLimitRestartSpinWeightStabilityV2 : MarkedLimitRestartSpinWeightStabilityStatementV2 := by
  intro D _ hρ profiles hprofiles w q levels hlevels σ
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hstate := tendsto_vectorMeasureState_of_weak_and_time D.β (oldTime D) (oldTimeBound D)
    hprofiles hlevels w
  exact tendsto_cavityVectorEndpointSpinKernel_singleton D.β (oldTime D) D.positiveBeta.ne' ht
    hprofiles hlevels w.1 hstate σ

theorem markedLimitMovingMarkedGridV2 : MarkedLimitMovingMarkedGridStatement :=
  markedLimitMovingMarkedGridV2_of_deps <|
    markedLimitMovingGridObservables_of_stability <|
      markedLimitMovingObservableStability_of_restartSpinWeights markedLimitRestartSpinWeightStabilityV2

end SKUpper
