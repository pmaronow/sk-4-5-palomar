module
public import SKUpper.Assemblies.II.RestartConstantCovarianceAssembled
public import SKUpper.Assemblies.II.RestartFiniteEventKernelReconciliation
public import SKUpper.Assemblies.II.RestartStrictFutureScoreVersion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 450000

open W.K_II_13_1_constantV2_19f1171b5101

theorem finiteSchemeRestart_hasStrictFutureScore
    {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (hMarked : MarkedLimitShiftedStartingStateStatement) (hn : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q))
    {k : ℕ} (s : RSBScheme k) (hScheme : Paper.parisiSchemeMeasure s = D.profile.val)
    (selected : Configuration D.N → Bool) (p : Level → Ω → ℝ)
    (hpm : Measurable (Function.uncurry p))
    (hp : ∀ q, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator (fun _ => selected))) :
    let old (ω : Ω) := (X.sample ω).1.1
    let Y (q : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      ((max a q : Level):ℝ).toNNReal (X.sample ω).1
    let η := finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) old selected Y
    X.HasStrictFutureScore a 1 (fun _ => selected) p η := by
  let P := (X.law : Measure Ω)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let old (ω : Ω) := (X.sample ω).1.1
  let Y (q : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    ((max a q : Level):ℝ).toNNReal (X.sample ω).1
  let η := finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) old selected Y
  let C := constantEventCurrent X a selected
  let J := constantEventFuture X a selected
  have hCm : Measurable C := measurable_constantEventCurrent X a hX hMarked hn hρ selected
  have hJm : Measurable J := measurable_constantEventFuture X a hX hMarked hn hρ selected
  have hJb (u) (i : Fin D.N) : ‖J u i‖ ≤ 2 :=
    norm_constantEventFuture_le X a hMarked hn hρ selected u i
  have hC (q : Level) (hq : a ≤ q) (i : Fin D.N) :
      (fun ω => C (q,ω) i) =ᵐ[P] X.eventCovariance a q (fun _ => selected) i :=
    constantEventCurrent_version X a q hq hX hMarked hn hρ F hF selected i
  have hJ (q r : Level) (hq : a ≤ q) (hqr : q < r) (i : Fin D.N) :
      (fun ω => J (q,r,ω) i) =ᵐ[P] X.project a q (X.eventCovariance a r (fun _ => selected) i) :=
    constantEventFuture_version X a q r hq hqr hX hMarked hn hρ F hF selected i
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hβ : D.β ≠ 0 := D.positiveBeta.ne'
  have hfloor : D.s ∈ Icc (0:ℝ) 1 :=
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hprofile : Paper.parisiSchemeMeasure s ∈ scalarFloor D.s := by
    rw [hScheme]
    exact D.profile.property
  have hScale : ((D.N:ℝ)*((1-oldTime D)*D.β^2)) = clockMass D.N D.β D.ρ := by
    unfold oldTime clockMass fieldSpeed
    ring
  have hη := finiteSchemeRestartPredictableCoefficient_ae_eq_freeScore P D.positiveSize s
    D.β (oldTime D) hβ ht old selected Y a 1 D.s hfloor hprofile
  have hr : ∀ᵐ u ∂(elapsedMeasure a 1).prod P, ∀ i : Fin D.N,
      η u.1 u.2 i = Real.sqrt (clockMass D.N D.β D.ρ) *
        (cdf D u.1 * C u i + ∫ r in Ioi u.1,J (u.1,r,u.2) i ∂freeMeasure D) := by
    filter_upwards [hη] with u hηu
    intro i
    have hCi : C u i = schemeEndpointSpinCovariance s D.β (oldTime D) (oldTimeBound D) u.1
        (fun σ => Paper.spinSign (σ i) / Real.sqrt D.N)
        (fun σ => if selected σ then 1 else 0) (old u.2,Y u.1 u.2) := by
      change pinConstantEventCovariance D selected i u.1 (old u.2,Y u.1 u.2) = _
      exact pinConstantEventCovariance_eq_finiteScheme D s hScheme selected i u.1 _
    have hJi (r : Level) (hr : r ∈ Ioi u.1) : J (u.1,r,u.2) i =
        finiteSchemeRestartFreshCovariance s D.β (oldTime D) (oldTimeBound D)
          u.1 (old u.2) (Y u.1 u.2)
          (fun σ => Paper.spinSign (σ i) / Real.sqrt D.N)
          (fun σ => if selected σ then 1 else 0) r := by
      change pinConstantEventFutureCovariance D selected i u.1 r (old u.2) (Y u.1 u.2) = _
      exact integral_pinConstantEventCovariance_eq_finiteScheme_fresh D s hScheme hMarked
        hn hρ selected i u.1 r hr (old u.2) (Y u.1 u.2)
    have hJi' := setIntegral_congr_fun (μ := freeMeasure D) measurableSet_Ioi hJi
    rw [hCi,hJi',hηu i,hScale]
    simp only [cdf,freeMeasure,hScheme]
  refine ⟨C,J,hCm,hJm,hC,hJ,?_⟩
  filter_upwards [hr,strictFutureCoefficientNormBound X a 1 hX selected F hF p hpm hp C J hCm hJm hC hJ]
    with u hu hbound
  refine ⟨hu,?_⟩
  have hArg : Measurable (fun r : Level => (u.1,r,u.2)) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hInt : IntegrableOn (fun r => J (u.1,r,u.2)) (Ioi u.1) (freeMeasure D) := by
    apply Integrable.of_eval_piLp
    intro j
    let L : Field D.N →L[ℝ] ℝ := EuclideanSpace.proj j
    have hm : Measurable (fun r => J (u.1,r,u.2) j) := L.measurable.comp (hJm.comp hArg)
    exact Integrable.of_bound hm.aestronglyMeasurable 2 (.of_forall fun r => hJb (u.1,r,u.2) j)
  have he : η u.1 u.2 = Real.sqrt (clockMass D.N D.β D.ρ) •
      (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1,r,u.2) ∂freeMeasure D) := by
    ext i
    have hi := (EuclideanSpace.proj i).integral_comp_comm hInt
    change (∫ r in Ioi u.1, J (u.1,r,u.2) i ∂freeMeasure D) =
      (∫ r in Ioi u.1, J (u.1,r,u.2) ∂freeMeasure D) i at hi
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← hi]
    exact hu i
  change ‖η u.1 u.2‖ ≤ 2 * Real.sqrt (clockMass D.N D.β D.ρ) * p u.1 u.2
  rw [he]
  exact hbound

theorem strictFutureScore_coefficient_ae_eq_completion {D : Trial} {Ω : Type}
    [MeasurableSpace Ω] {X : ElapsedExperiment D Ω} {a b : Level}
    {E : Ω → Configuration D.N → Bool} {p₁ p₂ : Level → Ω → ℝ}
    {ζ₁ ζ₂ : Level → Ω → Field D.N}
    (h₁ : X.HasStrictFutureScore a b E p₁ ζ₁) (h₂ : X.HasStrictFutureScore a b E p₂ ζ₂) :
    ∀ᵐ u : Level × NullMeasurableSpace Ω (X.law : Measure Ω)
      ∂(elapsedMeasure a b).prod (X.law : Measure Ω).completion, ζ₁ u.1 u.2 = ζ₂ u.1 u.2 := by
  let P := (X.law : Measure Ω)
  let μ := P.completion
  let ρ := elapsedMeasure a b
  let : IsFiniteMeasure ρ := by
    unfold ρ elapsedMeasure
    have : IsFiniteMeasure (volume.restrict (Icc (a:ℝ) (b:ℝ))) := ⟨by simp⟩
    exact Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  let Φ : Level × NullMeasurableSpace Ω P → Level × Ω := Prod.map id id
  have hΦ : MeasurePreserving Φ (ρ.prod μ) (ρ.prod P) :=
    (MeasurePreserving.id ρ).prod (measPreserving_completion_id P)
  exact hΦ.quasiMeasurePreserving.ae (strictFutureScore_coefficient_ae_eq h₁ h₂)

end SKUpper
