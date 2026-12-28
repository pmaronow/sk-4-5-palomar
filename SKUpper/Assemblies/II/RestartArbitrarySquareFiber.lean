module
public import SKUpper.Assemblies.II.RestartArbitraryNativeSquare
public import SKUpper.Assemblies.II.RestartSquareEntry
public import SKUpper.Assemblies.II.RestartActualObservedPrefix
public import SKUpper.Assemblies.II.RestartStoppedStateFactor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal BigOperators Topology

namespace SKUpper

set_option maxHeartbeats 1300000

theorem finiteSchemeCoefficient_congr_state {Ω : Type} {n k : ℕ}
    (s : RSBScheme k) (β t : ℝ) (g : Ω → Couplings n × ℝ)
    (selected : Configuration n → Bool) (Y Z : Level → Ω → Field n)
    (q : Level) (ω : Ω) (h : Y q ω = Z q ω) :
    finiteSchemeRestartPredictableCoefficient s β t g selected Y q ω =
      finiteSchemeRestartPredictableCoefficient s β t g selected Z q ω := by
  classical
  ext l
  unfold finiteSchemeRestartPredictableCoefficient
  change (∑ _i ∈ Finset.range (k+2), _) = (∑ _i ∈ Finset.range (k+2), _)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : q ∈ Ioc (finiteSchemePredictableBoundary s i) (finiteSchemePredictableBoundary s (i+1))
  · simp only [indicator_of_mem hi, h]
  · simp only [indicator_of_notMem hi]

theorem finiteSchemeEnergy_data {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (g : Ω → Couplings n × ℝ) (hg : Measurable g) (selected : Configuration n → Bool)
    (Y : Level → Ω → Field n) (hY : ∀ q, Measurable (Y q))
    (hC : ∀ ω, Continuous (fun q => Y q ω)) (a : Level) :
    let f (u : Level × Ω) := ‖finiteSchemeRestartPredictableCoefficient s β t g selected Y u.1 u.2‖^2
    Measurable f ∧ Integrable f ((elapsedMeasure a 1).prod P) := by
  intro f
  let F := Filtration.const Level m le_rfl
  have hYA : StronglyAdapted F Y := fun q => (hY q).stronglyMeasurable
  have hPred := stronglyPredictable_finiteSchemeRestartPredictableCoefficient
    F s β t g selected hg Y hYA hC
  have hle : F.predictable ≤ (inferInstance : MeasurableSpace (Level × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ hA => (measurableSet_singleton _).prod (F.le ⊥ _ hA))
      (fun q _ hA => measurableSet_Ioi.prod (F.le q _ hA))
  have hLp := memLp_finiteSchemeRestartPredictableCoefficient F P s β t g selected hg Y hYA hC a 1
  exact ⟨(hPred.measurable.mono hle le_rfl).norm.pow_const 2, hLp.norm.integrable_sq⟩

def finiteSquareFiberState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (z : Ω × VectorWienerPath D.N) : Field D.N :=
  vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt (fieldSpeed D.β D.ρ)) a (X.restartEnteringState a z.1, z.2) ((q : ℝ) - (a : ℝ))

theorem finiteSquareFiberState_path_continuous {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (z : Ω × VectorWienerPath D.N) :
    Continuous (fun q => finiteSquareFiberState X a q z) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt (fieldSpeed D.β D.ρ)
  let y := (X.restartEnteringState a z.1, z.2)
  have h := continuous_vectorNoiseStatePath (vectorTimeShiftDriftData d (a:ℝ).toNNReal)
    σ (vectorRestartHorizon a) y
  have hq : Continuous (fun q : Level => (q : ℝ) - (a : ℝ)) :=
    continuous_subtype_val.sub continuous_const
  exact h.comp hq

theorem finiteSquareFiberState_measurable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a) (q : Level) :
    @Measurable _ _ (X.entry.prod inferInstance) inferInstance (finiteSquareFiberState X a q) := by
  let mW : MeasurableSpace (VectorWienerPath D.N) := inferInstance
  let mS := X.entry.prod mW
  have hEntry := (measurable_restartEnteringState X a hX).comp
    (@measurable_fst Ω _ X.entry mW)
  have hPair : Measurable[mS] (fun z : Ω × VectorWienerPath D.N =>
      (((q : ℝ) - (a : ℝ)), (X.restartEnteringState a z.1, z.2))) :=
    measurable_const.prodMk (hEntry.prodMk (@measurable_snd Ω _ X.entry mW))
  exact (measurable_uncurry_vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt (fieldSpeed D.β D.ρ)) a).comp hPair

theorem finiteSquareFiberState_eq_actual {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) (ω : Ω) :
    finiteSquareFiberState X a q (ω, X.stoppedWiener a ω) =
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q:ℝ).toNNReal (X.sample ω).1 := by
  let g := (X.restartEnteringState a ω).1
  let x := (X.restartEnteringState a ω).2
  let w := (X.sample ω).1.2
  change vectorNoiseRestartStatePath
    (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt (fieldSpeed D.β D.ρ)) a
    ((g,x), stopRestartWienerPath (elapsedWienerHorizon a)
      (vectorFutureBrownianPath (a:ℝ).toNNReal (g,w))) ((q:ℝ)-(a:ℝ)) = _
  rw [← pinRestartField_eq_with_stoppedWiener D g x w a q haq]
  exact pinRestartField_eq_vectorMeasureState D (X.sample ω) haq

theorem finiteSquareFiberState_eq_native {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q : Level} (haq : a ≤ q) (z : Ω)
    (w : VectorDisorderBrownianSample D.N) :
    finiteSquareFiberState X a q (z, stopRestartWienerPath (elapsedWienerHorizon a)
        (vectorCanonicalBrownianPath w.2)) =
      finiteRestartSquareState D a (X.restartEnteringState a z).1 (X.restartEnteringState a z).2 q w := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1-oldTime D)*D.β^2)
  let g := (X.restartEnteringState a z).1
  let x := (X.restartEnteringState a z).2
  let V := vectorCanonicalBrownianPath w.2
  let r := ((q:ℝ)-(a:ℝ)).toNNReal
  have hr : (r : ℝ) = (q:ℝ)-(a:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hH : (vectorRestartHorizon a : ℝ) = 1-(a:ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)
  have hrH : r ≤ vectorRestartHorizon a := by
    rw [←NNReal.coe_le_coe, hr, hH]
    exact sub_le_sub_right q.property.2 _
  have hσ : fieldSpeed D.β D.ρ = (1-oldTime D)*D.β^2 := by
    simp only [fieldSpeed, oldTime, sub_sub_cancel, mul_comm]
  unfold finiteSquareFiberState
  rw [hσ, ← hr]
  change vectorNoiseRestartStatePath d σ a ((g,x), stopRestartWienerPath (elapsedWienerHorizon a) V) r = _
  rw [show vectorNoiseRestartStatePath d σ a ((g,x), stopRestartWienerPath (elapsedWienerHorizon a) V) r =
      vectorNoiseRestartStatePath d σ a ((g,x), V) r from
    vectorNoiseStatePath_stop_of_le (vectorTimeShiftDriftData d (a:ℝ).toNNReal) σ
      (vectorRestartHorizon a) g x V (elapsedWienerHorizon a) ⟨r.coe_nonneg, hrH⟩
        (by change (r:ℝ) ≤ 1-(a:ℝ); rw [hr]; exact sub_le_sub_right q.property.2 _)]
  exact vectorNoiseRestartStatePath_canonical d σ a g x w r hrH

def finiteSquareActualCoefficient {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) {k : ℕ} (scheme : RSBScheme k)
    (selected : Configuration D.N → Bool) : Level → Ω → Field D.N :=
  finiteSchemeRestartPredictableCoefficient scheme D.β (oldTime D)
    (fun ω => (X.sample ω).1.1) selected
    (fun q ω => vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
      ((max a q : Level):ℝ).toNNReal (X.sample ω).1)

end SKUpper
