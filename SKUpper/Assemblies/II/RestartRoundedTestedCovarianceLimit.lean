module
public import SKUpper.Assemblies.II.RestartEndpointFreeProbability
public import SKUpper.Assemblies.II.RestartRoundedCovariance

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory QuantitativePaper Set
open scoped ENNReal Topology

namespace SKUpper

def roundedRestartCoordinateCovariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {fixed : Set Level} (M : RetainedMesh fixed)
    (n : ℕ) (a q : Level) (E : Ω → Configuration D.N → Bool) (i : Fin D.N) (ω : Ω) : ℝ :=
  let G := pinRoundedTrial D M n
  let old := (X.sample ω).1.1
  let x : Field D.N := WithLp.toLp 2 (elapsedField D a (X.sample ω))
  let y := pinRestartField G old a q x (X.sample ω).1.2
  pinRestartSpinCoordinateCovariance G old q y (E ω) i

theorem tendsto_setIntegral_roundedRestartCoordinateCovariance
    (L : MarkedLimitShiftedStartingStateStatement) (R : RestartInnovationRestartLimitStatement)
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b q : Level} (hab : a < b) (haq : a ≤ q)
    (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    (hle : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {fixed : Set Level} (M : RetainedMesh fixed) (hM : NestedRightRounding M)
    {qj : ℕ → Level} (hq : Tendsto qj atTop (𝓝 q)) (hqa : ∀ j, a ≤ qj j)
    (i : Fin D.N) (A : Set Ω) (C : Ω → ℝ)
    (hC : C =ᵐ[(X.law : Measure Ω)] X.eventCovariance a q E i) :
    Tendsto (fun n => ∫ ω in A, roundedRestartCoordinateCovariance X M n a (qj n) E i ω
      ∂(X.law : Measure Ω)) atTop (𝓝 (∫ ω in A, C ω ∂(X.law : Measure Ω))) := by
  let P := (X.law : Measure Ω)
  let c := 2 / Real.sqrt D.N
  let F := Ω → Configuration D.N → Bool
  let Aplus : F := restartPositiveSpin i
  let AEplus : F := restartSelectedPositiveSpin E i
  let p (G : F) := X.project a q (X.eventIndicator G)
  let pn (G : F) (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M n) rfl a (qj n) G
  have hAplus : X.Event Aplus := event_restartPositiveSpin X i
  have hAEplus : X.Event AEplus := event_restartSelectedPositiveSpin X E hE i
  have hp (G : F) : MemLp (p G) 2 P :=
    eventProjection_memLp_probability (E := G) X hle
  have hpnMeas (G : F) (hG : X.Event G) (n : ℕ) : Measurable (pn G n) :=
    measurable_restartedEventProbability_of_shifted L X (pinRoundedTrial D M n).profile
      hN hρ (q := qj n) hX hG
  have hpnBound (G : F) (n : ℕ) (ω : Ω) : ‖pn G n ω‖ ≤ 1 :=
    restartedEventProbability_norm_le_one (G := pinRoundedTrial D M n) X rfl a (qj n) G ω
  have hpn (G : F) (hG : X.Event G) (n : ℕ) : MemLp (pn G n) 2 P :=
    MemLp.of_bound (hpnMeas G hG n).aestronglyMeasurable 1 (.of_forall (hpnBound G n))
  have hlim (G : F) (hG : X.Event G) :
      Tendsto (fun n => ∫ ω, (pn G n ω - p G ω)^2 ∂P) atTop (𝓝 0) :=
    restartedEventProbability_square_tendsto_project L R X hN hρ hab haq hX hG hle M hM qj hq hqa
  have h := tendsto_setIntegral_covariance_of_probability_limits P A c (p E) (p Aplus) (p AEplus)
    (pn E) (pn Aplus) (pn AEplus) (hp E) (hp Aplus) (hp AEplus)
    (hpn E hE) (hpn Aplus hAplus) (hpn AEplus hAEplus) (fun n => .of_forall (hpnBound E n))
    (hlim E hE) (hlim Aplus hAplus) (hlim AEplus hAEplus)
  have hNative (n : ℕ) : (∫ ω in A, c * (pn AEplus n ω - pn E n ω * pn Aplus n ω) ∂P) =
      ∫ ω in A, roundedRestartCoordinateCovariance X M n a (qj n) E i ω ∂P := by
    apply integral_congr_ae
    exact .of_forall fun ω =>
      (pinRestartSpinCoordinateCovariance_eq_roundedEventProbability X M n a (qj n) E i ω).symm
  have hFinal : (∫ ω in A, c * (p AEplus ω - p E ω * p Aplus ω) ∂P) = ∫ ω in A, C ω ∂P := by
    have hEq := hC.trans (restart_eventCovariance_eq_probability_covariance X hX hE hle i)
    exact integral_congr_ae (ae_restrict_of_ae hEq.symm)
  exact (h.congr hNative).trans_eq (congrArg nhds hFinal)

end SKUpper
