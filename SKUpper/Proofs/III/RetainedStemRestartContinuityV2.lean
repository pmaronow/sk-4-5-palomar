module
public import SKUpper.Statements.III.RetainedStemLawV2
public import SKUpper.MarkedAdapters.NativePhysicalTerminalV3
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import FourPapersCommon.ProbabilityIntegralContinuity

public section

noncomputable section

open Set Filter MeasureTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Topology NNReal

namespace SKUpper

set_option maxHeartbeats 1000000

private abbrev StemEntrance (D : Trial) := Level × (Fin D.N → ℝ)

private def stemVectorEndpoint (D : Trial) (g : Couplings D.N)
    (qx : StemEntrance D) (w : VectorWienerPath D.N) : Field D.N :=
  vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) qx.1
    (((g, 0), WithLp.toLp 2 qx.2), w) (1 - (qx.1 : ℝ))

private theorem stemVectorEndpoint_measurable (D : Trial) (g : Couplings D.N)
    (qx : StemEntrance D) : Measurable (stemVectorEndpoint D g qx) := by
  let data (w : VectorWienerPath D.N) : ℝ × VectorNoiseInitialData D.N :=
    (1 - (qx.1 : ℝ), ((g, 0), WithLp.toLp 2 qx.2), w)
  let run (z : ℝ × VectorNoiseInitialData D.N) := vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) qx.1 z.2 z.1
  have hdata : Measurable data := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hrun : Measurable run := measurable_uncurry_vectorNoiseRestartStatePath _ _ qx.1
  exact hrun.comp hdata

private theorem stemVectorEndpoint_continuous (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (w : VectorWienerPath D.N) :
    Continuous (fun qx : StemEntrance D => stemVectorEndpoint D g qx w) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  let R := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let old := Marked.physicalAnisotropicDisorder g
  let enter (qx : StemEntrance D) := anisotropicInverseNoiseMap R (WithLp.toLp 2 qx.2)
  let duration (qx : StemEntrance D) := 1 - (qx.1 : ℝ)
  let restart (qx : StemEntrance D) :=
    anisotropicRestartNoiseStatePath R D.profile.val qx.1 ((old, enter qx), w) (duration qx)
  have hEnter : Continuous enter :=
    (anisotropicInverseNoiseMap R).continuous.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin D.N => ℝ)).comp continuous_snd)
  have hDuration : Continuous duration :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hRestart : Continuous restart := by
    apply continuous_iff_continuousAt.mpr
    intro qx
    exact tendsto_anisotropicRestartNoiseStatePath_level R D.profile.val old
      (continuous_fst.tendsto qx) (hEnter.tendsto qx) w (hDuration.tendsto qx)
      (fun z => ⟨sub_nonneg.mpr z.1.property.2, le_rfl⟩)
      ⟨sub_nonneg.mpr qx.1.property.2, le_rfl⟩
  have hPoint (qx : StemEntrance D) : stemVectorEndpoint D g qx w =
      anisotropicNoiseMap R (restart qx) := by
    have hH : duration qx ∈ Icc (0 : ℝ) (vectorRestartHorizon qx.1) := by
      rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr qx.1.property.2)]
      exact ⟨sub_nonneg.mpr qx.1.property.2, le_rfl⟩
    have h := standardSKOffDiagonalRestartNoiseState D.profile.val D.β (oldTime D)
      D.positiveBeta.ne' ht qx.1 old (enter qx) w (duration qx) hH
    simp only [Marked.physicalAnisotropicDisorder_compression, old] at h
    have he : Real.sqrt ((1 - oldTime D) * D.β ^ 2) • enter qx = WithLp.toLp 2 qx.2 := by
      rw [← standardSKOffDiagonalNoiseMap D.β (oldTime D) D.positiveBeta.ne' ht]
      exact anisotropicNoiseMap_inverseNoise R _
    rw [he] at h
    rw [show anisotropicNoiseMap R (restart qx) =
      Real.sqrt ((1 - oldTime D) * D.β ^ 2) • restart qx from
        standardSKOffDiagonalNoiseMap D.β (oldTime D) D.positiveBeta.ne' ht _]
    exact h.symm
  simp_rw [hPoint]
  exact (anisotropicNoiseMap R).continuous.comp hRestart

private theorem stemExpectation_continuous (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (f : Field D.N → ℝ) (hf : Continuous f)
    (hbound : ∀ y, ‖f y‖ ≤ 1) :
    Continuous (fun qx : StemEntrance D =>
      ∫ w, f (stemVectorEndpoint D g qx w) ∂vectorWienerMeasure D.N) := by
  apply continuous_iff_continuousAt.mpr
  intro qx
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · exact .of_forall fun z =>
      (hf.measurable.comp (stemVectorEndpoint_measurable D g z)).aestronglyMeasurable
  · exact .of_forall fun z => .of_forall fun w => hbound (stemVectorEndpoint D g z w)
  · exact integrable_const _
  · exact .of_forall fun w => (hf.comp (stemVectorEndpoint_continuous D hρ g w)).continuousAt

private theorem stemTerminalPayoff_continuous {n : ℕ} (β t : ℝ)
    (g : Couplings n × ℝ) (f : Configuration n → ℝ) :
    Continuous (fun y : Field n => terminalMean (vectorTerminalExponent n β t g y) f) := by
  let embed (y : Field n) : VectorParameter n := (g, y)
  let eval (z : VectorParameter n) : ℝ :=
    terminalMean (vectorTerminalExponent n β t z.1 z.2) f
  have hEmbed : Continuous embed := continuous_const.prodMk continuous_id
  have hEval : Continuous eval := continuous_vectorTerminalMean_joint β t f
  change Continuous (eval ∘ embed)
  exact hEval.comp hEmbed

private theorem receivingEvent_eq_stemExpectation (D : Trial) (g : Couplings D.N)
    (A : Set (Configuration D.N)) (hA : MeasurableSet A) (qx : StemEntrance D) :
    (receivingSpinKernel D qx.1 g qx.2).real A =
      ∫ w, terminalMean
        (vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (stemVectorEndpoint D g qx w))
        (A.indicator 1) ∂vectorWienerMeasure D.N := by
  calc
    _ = ∫ σ, A.indicator 1 σ ∂receivingSpinKernel D qx.1 g qx.2 :=
      (integral_indicator_one hA).symm
    _ = _ := cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D)
      (oldTimeBound D) qx.1 (A.indicator 1) ((g, 0), WithLp.toLp 2 qx.2)

theorem retainedStemRestartContinuityV2 : RetainedStemRestartContinuityV2Statement := by
  classical
  intro D hρ g A hA
  let event : Configuration D.N → ℝ := A.indicator 1
  let payoff (y : Field D.N) : ℝ :=
    terminalMean (vectorTerminalExponent D.N D.β (oldTime D) (g, 0) y) event
  have hPayoff : Continuous payoff := stemTerminalPayoff_continuous D.β (oldTime D) (g, 0) event
  have hBound (y : Field D.N) : ‖payoff y‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact terminalMean_bound _ event 1 (fun σ => by
      by_cases hσ : σ ∈ A <;> simp [event, hσ])
  have he : (fun qx : StemEntrance D => (receivingSpinKernel D qx.1 g qx.2).real A) =
      (fun qx : StemEntrance D =>
        ∫ w, payoff (stemVectorEndpoint D g qx w) ∂vectorWienerMeasure D.N) :=
    funext (receivingEvent_eq_stemExpectation D g A hA)
  change Continuous (fun qx : StemEntrance D => (receivingSpinKernel D qx.1 g qx.2).real A)
  rw [he]
  exact stemExpectation_continuous D hρ g payoff hPayoff hBound

end SKUpper
