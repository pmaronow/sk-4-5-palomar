module
public import SKUpper.Statements.II.SpinCovarianceProcessParts

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace SKUpper

private def restartZeroFieldPath (D : Trial)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N)
    (q : Level) (W : QuantitativePaper.VectorWienerPath D.N) :
    QuantitativePaper.Field D.N :=
  QuantitativePaper.vectorNoiseRestartStatePath
    (QuantitativePaper.vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1-oldTime D)*D.β^2)) q
    (((z.1.1, 0), QuantitativePaper.vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z), W) (1-(q:ℝ))

private theorem continuous_restartZeroFieldPath (D : Trial) (hρ : 0 < D.ρ)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N)
    (W : QuantitativePaper.VectorWienerPath D.N) :
    Continuous (fun q : Level => restartZeroFieldPath D z q W) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let t := oldTime D
  have ht : t < 1 := by dsimp [t, oldTime]; linarith
  have hβ : D.β ≠ 0 := ne_of_gt D.positiveBeta
  let M := QuantitativeFollowup.standardSKOffDiagonalModel D.N D.β t hβ ht
  let g : QuantitativeFollowup.AnisotropicDisorder D.N :=
    WithLp.toLp 2 (fun e : QuantitativeFollowup.AnisotropicCouplingIndex D.N =>
      if he : e.1.1 < e.1.2 then z.1.1 ⟨e.1, he⟩ else 0)
  have hg : QuantitativeFollowup.standardSKOffDiagonalCompression g = (z.1.1, 0) := by
    apply Prod.ext
    · ext e
      simp [QuantitativeFollowup.standardSKOffDiagonalCompression,
        QuantitativeFollowup.standardSKOffDiagonalDisorder,
        QuantitativeFollowup.standardSKRawDisorder, g]
      all_goals omega
    · simp [QuantitativeFollowup.standardSKOffDiagonalCompression,
        QuantitativeFollowup.standardSKOffDiagonalDisorder,
        QuantitativeFollowup.standardSKRawDisorder]
  let state : Level → QuantitativePaper.Field D.N := fun u =>
    QuantitativePaper.vectorMeasureState D.profile.val D.β t (oldTimeBound D)
      (u : ℝ).toNNReal z
  let x : Level → QuantitativePaper.Field D.N := fun u =>
    QuantitativeFollowup.anisotropicInverseNoiseMap M (state u)
  have hstate : Continuous state := by
    dsimp [state]
    exact (QuantitativePaper.continuous_vectorMeasureState D.profile.val D.β t
      (oldTimeBound D) z).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)
  have hx : Continuous x :=
    (QuantitativeFollowup.anisotropicInverseNoiseMap M).continuous.comp hstate
  have hq : Tendsto (fun u : Level => u) (𝓝 q) (𝓝 q) := tendsto_id
  have hxq : Tendsto x (𝓝 q) (𝓝 (x q)) := hx.tendsto q
  have hr : Tendsto (fun u : Level => 1-(u:ℝ)) (𝓝 q) (𝓝 (1-(q:ℝ))) :=
    (continuous_const.sub continuous_subtype_val).tendsto q
  have hri : ∀ u : Level, 1-(u:ℝ) ∈ Icc (0:ℝ) (1-(u:ℝ)) := by
    intro u
    exact ⟨sub_nonneg.mpr u.property.2, le_rfl⟩
  have hti : 1-(q:ℝ) ∈ Icc (0:ℝ) (1-(q:ℝ)) :=
    ⟨sub_nonneg.mpr q.property.2, le_rfl⟩
  have ha := QuantitativeFollowup.tendsto_anisotropicRestartNoiseStatePath_level
    M D.profile.val g hq hxq W hr hri hti
  let σ := Real.sqrt ((1-t)*D.β^2)
  have heq (u : Level) :
      σ • QuantitativeFollowup.anisotropicRestartNoiseStatePath M D.profile.val u
          ((g, x u), W) (1-(u:ℝ)) = restartZeroFieldPath D z u W := by
    have hu : (1-(u:ℝ)) ∈ Icc (0:ℝ) (QuantitativePaper.vectorRestartHorizon u) := by
      rw [QuantitativePaper.vectorRestartHorizon,
        Real.coe_toNNReal _ (sub_nonneg.mpr u.property.2)]
      exact ⟨sub_nonneg.mpr u.property.2, le_rfl⟩
    have hp := QuantitativeFollowup.standardSKOffDiagonalRestartNoiseState
      (n := D.N) D.profile.val D.β t hβ ht u g (x u) W (1-(u:ℝ)) hu
    have hcomp : QuantitativeFollowup.standardSKOffDiagonalCompression g = (z.1.1, 0) := hg
    have hscale : σ • x u = state u := by
      calc
        σ • x u = QuantitativeFollowup.anisotropicNoiseMap M (x u) := by
          rw [QuantitativeFollowup.standardSKOffDiagonalNoiseMap]
        _ = state u := QuantitativeFollowup.anisotropicNoiseMap_inverseNoise M (state u)
    rw [hcomp, hscale] at hp
    simpa [restartZeroFieldPath, t, σ, state] using hp
  have hlim := ha.const_smul σ
  have hfun : (fun u : Level => σ •
      QuantitativeFollowup.anisotropicRestartNoiseStatePath M D.profile.val u
        ((g, x u), W) (1-(u:ℝ))) = (fun u => restartZeroFieldPath D z u W) :=
    funext heq
  rw [hfun] at hlim
  change Tendsto (fun u : Level => restartZeroFieldPath D z u W) (𝓝 q)
    (𝓝 (restartZeroFieldPath D z q W))
  simpa only [heq q] using hlim

private theorem restartSpinWeight_eq_integral (D : Trial)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N)
    (σ : QuantitativePaper.Configuration D.N) (q : Level) :
    restartSpinWeight D q z σ =
      ∫ W, QuantitativePaper.terminalMean
        (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
          (z.1.1, 0) (restartZeroFieldPath D z q W))
        (({σ} : Set (QuantitativePaper.Configuration D.N)).indicator (fun _ => (1:ℝ)))
        ∂QuantitativePaper.vectorWienerMeasure D.N := by
  let f : QuantitativePaper.Configuration D.N → ℝ :=
    ({σ} : Set (QuantitativePaper.Configuration D.N)).indicator (fun _ => (1:ℝ))
  have hdiag := QuantitativeFollowup.cavityVectorEndpointSpinKernel_removeDiagonal
    D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
    (QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q:ℝ).toNNReal z)
  have hm := QuantitativeFollowup.cavityVectorEndpointSpinKernel_mean
    D.profile.val D.β (oldTime D) (oldTimeBound D) q f
    ((z.1.1, 0), QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q:ℝ).toNNReal z)
  unfold restartSpinWeight
  change (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
      (oldTime D) (oldTimeBound D) q
      (z.1, QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (q:ℝ).toNNReal z)).real {σ} = _
  rw [hdiag]
  simpa only [f, restartZeroFieldPath,
    integral_indicator_const _ (measurableSet_singleton σ),
    smul_eq_mul, mul_one] using hm

private theorem terminalMean_singleton {n : ℕ}
    (E : QuantitativePaper.Configuration n → ℝ)
    (σ : QuantitativePaper.Configuration n) :
    QuantitativePaper.terminalMean E
      (({σ} : Set (QuantitativePaper.Configuration n)).indicator (fun _ => (1:ℝ))) =
        QuantitativePaper.terminalWeight E σ := by
  unfold QuantitativePaper.terminalMean QuantitativePaper.terminalWeight
  rw [Finset.sum_eq_single σ]
  · simp [Set.indicator]
  · intro τ hτ hne
    simp [Set.indicator, hne]
  · simp

private theorem continuous_vectorTerminalWeight_joint {n : ℕ} (β t : ℝ)
    (σ : QuantitativePaper.Configuration n) :
    Continuous (fun p : QuantitativePaper.VectorState n =>
      QuantitativePaper.terminalWeight
        (QuantitativePaper.vectorTerminalExponent n β t p.1 p.2) σ) := by
  have hE (τ : QuantitativePaper.Configuration n) :
      Continuous (fun p : QuantitativePaper.VectorState n =>
        QuantitativePaper.vectorTerminalExponent n β t p.1 p.2 τ) := by
    have he : (fun p : QuantitativePaper.VectorState n =>
        QuantitativePaper.vectorTerminalExponent n β t p.1 p.2 τ) =
        (fun p => QuantitativePaper.vectorTerminalLinear n β t τ p) := by
      funext p
      exact (QuantitativePaper.vectorTerminalLinear_apply n β t τ p).symm
    rw [he]
    exact (QuantitativePaper.vectorTerminalLinear n β t τ).continuous
  have hnum : Continuous (fun p : QuantitativePaper.VectorState n =>
      Real.exp (QuantitativePaper.vectorTerminalExponent n β t p.1 p.2 σ)) :=
    Real.continuous_exp.comp (hE σ)
  have hden : Continuous (fun p : QuantitativePaper.VectorState n =>
      QuantitativePaper.terminalPartition
        (QuantitativePaper.vectorTerminalExponent n β t p.1 p.2)) := by
    unfold QuantitativePaper.terminalPartition
    apply continuous_finsetSum Finset.univ
    intro τ _
    exact Real.continuous_exp.comp (hE τ)
  change Continuous (fun p : QuantitativePaper.VectorState n =>
    Real.exp (QuantitativePaper.vectorTerminalExponent n β t p.1 p.2 σ) /
      QuantitativePaper.terminalPartition
        (QuantitativePaper.vectorTerminalExponent n β t p.1 p.2))
  exact hnum.div hden (fun p => (QuantitativePaper.terminalPartition_pos _).ne')

private theorem continuous_restartSpinWeight (D : Trial) (hρ : 0 < D.ρ)
    (z : QuantitativePaper.VectorDisorderBrownianSample D.N)
    (σ : QuantitativePaper.Configuration D.N) :
    Continuous (fun q : Level => restartSpinWeight D q z σ) := by
  let f : QuantitativePaper.Configuration D.N → ℝ :=
    ({σ} : Set (QuantitativePaper.Configuration D.N)).indicator (fun _ => (1:ℝ))
  let F : Level → QuantitativePaper.VectorWienerPath D.N → ℝ := fun q W =>
    QuantitativePaper.terminalMean
      (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
        (z.1.1, 0) (restartZeroFieldPath D z q W)) f
  have hFcont (W : QuantitativePaper.VectorWienerPath D.N) : Continuous (fun q => F q W) := by
    have hp := continuous_restartZeroFieldPath D hρ z W
    have harg : Continuous (fun q : Level =>
        (((z.1.1, (0:ℝ)), restartZeroFieldPath D z q W) :
          QuantitativePaper.VectorState D.N)) :=
      continuous_const.prodMk hp
    have hwt := (continuous_vectorTerminalWeight_joint (n := D.N)
      D.β (oldTime D) σ).comp
      harg
    change Continuous (fun q : Level =>
      QuantitativePaper.terminalMean
        (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
          (z.1.1,0) (restartZeroFieldPath D z q W)) f)
    simpa only [f, terminalMean_singleton, Function.comp_def] using hwt
  have hbound (q : Level) (W : QuantitativePaper.VectorWienerPath D.N) : ‖F q W‖ ≤ 1 := by
    have hb := QuantitativePaper.terminalMean_bound
      (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
        (z.1.1,0) (restartZeroFieldPath D z q W)) f 1 (by
      intro τ
      by_cases h : τ = σ <;> simp [f, h])
    change ‖QuantitativePaper.terminalMean
      (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
        (z.1.1,0) (restartZeroFieldPath D z q W)) f‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact hb
  have hFmeas (q : Level) : Measurable (F q) := by
    let d := QuantitativePaper.vectorMeasureDriftData (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D)
    let x := QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q:ℝ).toNNReal z

    have hpair : Measurable (fun W : QuantitativePaper.VectorWienerPath D.N =>
        ((1-(q:ℝ)), ((((z.1.1, (0:ℝ)), x) : QuantitativePaper.VectorState D.N), W))) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun W : QuantitativePaper.VectorWienerPath D.N =>
        QuantitativePaper.vectorNoiseRestartStatePath d
          (Real.sqrt ((1-oldTime D)*D.β^2)) q (((z.1.1,0),x),W) (1-(q:ℝ))) :=
      (QuantitativePaper.measurable_uncurry_vectorNoiseRestartStatePath d
        (Real.sqrt ((1-oldTime D)*D.β^2)) q).comp hpair
    have hwt := (continuous_vectorTerminalWeight_joint (n := D.N)
      D.β (oldTime D) σ).measurable
    have harg : Measurable (fun W : QuantitativePaper.VectorWienerPath D.N =>
        (((z.1.1, (0:ℝ)),
          QuantitativePaper.vectorNoiseRestartStatePath d
            (Real.sqrt ((1-oldTime D)*D.β^2)) q (((z.1.1,0),x),W) (1-(q:ℝ))) :
            QuantitativePaper.VectorState D.N)) := by
      exact measurable_const.prodMk hm
    change Measurable (fun W : QuantitativePaper.VectorWienerPath D.N =>
      QuantitativePaper.terminalMean
        (QuantitativePaper.vectorTerminalExponent D.N D.β (oldTime D)
          (z.1.1,0)
          (QuantitativePaper.vectorNoiseRestartStatePath d
            (Real.sqrt ((1-oldTime D)*D.β^2)) q (((z.1.1,0),x),W) (1-(q:ℝ)))) f)
    simpa only [f, terminalMean_singleton, Function.comp_def] using
      hwt.comp harg
  have hcont : Continuous (fun q : Level =>
      ∫ W, F q W ∂QuantitativePaper.vectorWienerMeasure D.N) := by
    apply continuous_of_dominated (μ := QuantitativePaper.vectorWienerMeasure D.N)
      (bound := fun _ => (1:ℝ))
    · exact fun q => (hFmeas q).aestronglyMeasurable
    · intro q
      exact .of_forall (hbound q)
    · exact integrable_const _
    · exact .of_forall hFcont
  have heq (q : Level) : restartSpinWeight D q z σ =
      ∫ W, F q W ∂QuantitativePaper.vectorWienerMeasure D.N := by
    simpa only [F, f] using restartSpinWeight_eq_integral D z σ q
  simpa only [heq] using hcont

public theorem shiftedRestartSpinContinuity_of_deps : ShiftedRestartSpinContinuityStatement := by
  intro D hρ z σ
  exact continuous_restartSpinWeight D hρ z σ

end SKUpper
end
