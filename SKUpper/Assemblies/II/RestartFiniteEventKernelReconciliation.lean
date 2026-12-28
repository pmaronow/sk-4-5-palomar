module
public import SKUpper.Assemblies.II.RestartFiniteEventConcreteCandidate
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Assemblies.II.RestartConstantCovarianceAtState

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 190000

theorem integral_pinRestartTransition_eq_finiteScheme_fresh
    (D : Trial) {k : ℕ} (s : RSBScheme k) (hScheme : Paper.parisiSchemeMeasure s = D.profile.val)
    (q r : Level) (hqr : q < r) (p : Couplings D.N × ℝ) (x : Field D.N)
    (f : Field D.N → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂pinRestartTransition D p q r x) =
      ∫ w, f (vectorRestartState (Paper.parisiSchemeMeasure s) D.β (oldTime D) (oldTimeBound D)
        q p x ((r:ℝ)-(q:ℝ)).toNNReal w) ∂vectorDisorderBrownianMeasure D.N := by
  let R := ((r : ℝ)-(q : ℝ)).toNNReal
  have hR : (R:ℝ) = (r:ℝ)-(q:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hqr.le)
  have hRh : R ≤ vectorRestartHorizon q :=
    Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
  rw [W.K_II_13_1_constantV2_19f1171b5101.integral_pinRestartTransition D q r hqr.le p x f hf,hScheme]
  have h := integral_vectorNoiseRestartStatePath_eq_fresh
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1-oldTime D)*D.β^2)) q p x R hRh f hf
  rw [hR] at h
  exact h

def pinConstantEventCovariance (D : Trial) (selected : Configuration D.N → Bool)
    (i : Fin D.N) (q : Level) (z : VectorState D.N) : ℝ :=
  let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  let v (σ : Configuration D.N) : ℝ := Paper.spinSign (σ i) / Real.sqrt D.N
  let K := pinRestartSpin D z.1 q z.2
  (∫ σ, d σ * v σ ∂K) - (∫ σ, d σ ∂K) * ∫ σ, v σ ∂K

theorem pinConstantEventCovariance_eq_finiteScheme
    (D : Trial) {k : ℕ} (s : RSBScheme k) (hScheme : Paper.parisiSchemeMeasure s = D.profile.val)
    (selected : Configuration D.N → Bool) (i : Fin D.N) (q : Level) (z : VectorState D.N) :
    pinConstantEventCovariance D selected i q z =
      schemeEndpointSpinCovariance s D.β (oldTime D) (oldTimeBound D) q
        (fun σ => Paper.spinSign (σ i) / Real.sqrt D.N)
        (fun σ => if selected σ then 1 else 0) z := by
  simp only [pinConstantEventCovariance, schemeEndpointSpinCovariance, pinRestartSpin, hScheme]
  simp_rw [mul_comm]

theorem measurable_pinConstantEventCovariance (D : Trial)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) (i : Fin D.N) :
    Measurable (fun u : Level × VectorState D.N => pinConstantEventCovariance D selected i u.1 u.2) := by
  exact W.K_II_13_1_constantV2_19f1171b5101.measurable_pinEventCovariance D hMarked hn hρ selected i

def fixedPinEventCovariance (D : Trial) (selected : Configuration D.N → Bool)
    (i : Fin D.N) (r : Level) (p : Couplings D.N × ℝ) (y : Field D.N) : ℝ :=
  pinConstantEventCovariance D selected i r (p,y)

theorem measurable_fixedPinEventCovariance (D : Trial) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) (i : Fin D.N) (r : Level) (p : Couplings D.N × ℝ) :
    Measurable (fixedPinEventCovariance D selected i r p) :=
  (W.K_II_13_1_constantV2_19f1171b5101.continuous_pinEventCovariance_field D hρ selected i r p).measurable

def pinConstantEventFutureCovariance (D : Trial) (selected : Configuration D.N → Bool)
    (i : Fin D.N) (q r : Level) (p : Couplings D.N × ℝ) (x : Field D.N) : ℝ :=
  ∫ y, fixedPinEventCovariance D selected i r p y ∂pinRestartTransition D p q r x

theorem integral_pinConstantEventCovariance_eq_finiteScheme_fresh
    (D : Trial) {k : ℕ} (s : RSBScheme k) (hScheme : Paper.parisiSchemeMeasure s = D.profile.val)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool) (i : Fin D.N)
    (q r : Level) (hqr : q < r) (p : Couplings D.N × ℝ) (x : Field D.N) :
    pinConstantEventFutureCovariance D selected i q r p x =
      finiteSchemeRestartFreshCovariance s D.β (oldTime D) (oldTimeBound D) q p x
        (fun σ => Paper.spinSign (σ i) / Real.sqrt D.N)
        (fun σ => if selected σ then 1 else 0) r := by
  let f := fixedPinEventCovariance D selected i r p
  have hm : Measurable f := measurable_fixedPinEventCovariance D hρ selected i r p
  let G (w : VectorDisorderBrownianSample D.N) : Field D.N :=
    vectorRestartState (Paper.parisiSchemeMeasure s) D.β (oldTime D) (oldTimeBound D)
      q p x ((r:ℝ)-(q:ℝ)).toNNReal w
  have hF : (∫ y, f y ∂pinRestartTransition D p q r x) =
      ∫ w, f (G w) ∂vectorDisorderBrownianMeasure D.N :=
    integral_pinRestartTransition_eq_finiteScheme_fresh D s hScheme q r hqr p x f hm
  let v (σ : Configuration D.N) := Paper.spinSign (σ i) / Real.sqrt D.N
  let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  have hCov (y : Field D.N) : f y =
      schemeEndpointSpinCovariance s D.β (oldTime D) (oldTimeBound D) r v d (p,y) :=
    pinConstantEventCovariance_eq_finiteScheme D s hScheme selected i r (p,y)
  unfold pinConstantEventFutureCovariance
  refine hF.trans ?_
  change (∫ w, f (G w) ∂vectorDisorderBrownianMeasure D.N) =
    ∫ w, schemeEndpointSpinCovariance s D.β (oldTime D) (oldTimeBound D) r v d (p,G w)
      ∂vectorDisorderBrownianMeasure D.N
  apply integral_congr_ae
  exact .of_forall fun w => hCov (G w)

end SKUpper
