module
public import SKUpper.Assemblies.II.RestartActualFiniteMixed
public import SKUpper.Assemblies.II.RestartActualFiniteCovTower
public import SKUpper.Assemblies.II.RestartElapsedClockCrop
public import SKUpper.Assemblies.II.RestartStrictFuturePairingProjection
public import SKUpper.Assemblies.II.MarkedLimitMovingGridV2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

theorem restartRawPast_mono {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : Monotone (restartRawPast X a) := by
  intro q b hqb
  apply sup_le_sup_left
  apply iSup_le
  intro u
  exact le_iSup (fun v : {v : Level // a ≤ v ∧ v ≤ b} =>
    MeasurableSpace.comap (fun ω => elapsedField D v.val (X.sample ω)) inferInstance)
    ⟨u.val, u.property.1, u.property.2.trans hqb⟩

theorem actual_finite_mixed_pairing_tested_covariance {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (hρ : 0 < D.ρ) (j : ℕ)
    (a q b : Level) (haq : a ≤ q) (hqb : q ≤ b) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) (l : Fin D.N)
    (hInd : Indep (MeasurableSpace.comap (fun ω r => X.innovation a r ω) inferInstance)
      X.entry (X.law : Measure Ω))
    (hW : ∀ t r : Level, a ≤ t → t ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a t ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (t : ℝ).toNNReal))
        (X.law : Measure Ω).completion)
    {A : Set Ω} (hA : MeasurableSet[restartRawPast X a q] A) :
    let G := pinRoundedTrial D restartPureDyadicMesh j
    let v := fun σ : Configuration D.N => Paper.spinSign (σ l)
    let B (r : Level) := ∫ ω in A, restartedFiniteCurrentCov X j a v E (r,ω) ∂(X.law : Measure Ω)
    (∫ ω in A, (X.innovation a b ω l - X.innovation a q ω l) *
      X.restartedEventProbability G rfl a b E ω ∂(X.law : Measure Ω)) =
      Real.sqrt ((1-oldTime D) * D.β^2) * (∫ t, cdf G t * B t +
        (∫ r, if t < restartPureDyadicMesh.round j r then B (restartPureDyadicMesh.round j r)
          else 0 ∂freeMeasure D) ∂elapsedMeasure q b) := by
  intro G v B
  let P : Measure Ω := X.law
  let T := elapsedMeasure a b
  let C := restartedFiniteCurrentCov X j a v E
  let J := restartedFiniteFutureCov X j a v E
  let c := Real.sqrt ((1-oldTime D) * D.β^2)
  let ν := freeMeasure G
  have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by cases h : σ l <;> simp [v, Paper.spinSign, h]
  obtain ⟨hmC, hmJ, hCb, hJb⟩ := restartedFiniteCov_data X j a v E hX hE hv
  have hν : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let : IsFiniteMeasure ν := hν
  let : IsFiniteMeasure T := by
    unfold T elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have hd : Measurable (fun t : Level => cdf G t) := (Paper.parisiCDF_monotone G.profile.val).measurable.comp continuous_subtype_val.measurable
  have hdb (t : Level) : ‖cdf G t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ cdf G t from Paper.parisiCDF_nonneg _ _)]
    exact Paper.parisiCDF_le_one _ _
  have htower : ∀ t ∈ Ioc q b, ∀ r, t < r →
      (∫ ω in A, J (t,r,ω) ∂P) = ∫ ω in A, C (r,ω) ∂P := by
    intro t ht r htr
    exact restartedFiniteCov_setIntegral_tower X j a t r (haq.trans ht.1.le) htr.le
      hX v E hE hv hInd (restartRawPast_mono X a ht.1.le A hA)
  have hs := setIntegral_strictFuture_score_of_sections P T ν (Ioc q b) A measurableSet_Ioc
    C J (fun t : Level => cdf G t) hmC hmJ hd 2 (by norm_num) hCb hJb hdb htower
  have hscore (u : Level × Ω) :
      restartActualFiberMixedScore X j a E l (u.1,(u.2, X.stoppedWiener a u.2)) =
      c * (cdf G u.1 * C u + ∫ r in Ioi u.1, J (u.1,r,u.2) ∂ν) := by
    have hfloor : G.s ∈ Icc (0:ℝ) 1 :=
      ⟨G.floorRange.1.le, G.floorRange.2.trans (by norm_num)⟩
    have hres := parisiFreeMeasure_restrict_Ioi_eq_profile G.profile.val G.s hfloor G.profile.property u.1
    unfold restartActualFiberMixedScore restartJointMixedScore
    dsimp only
    change c * (cdf G u.1 * C u +
      ∫ r in Ioi u.1, J (u.1,r,u.2) ∂(G.profile.val : Measure Level)) = _
    rw [show ν.restrict (Ioi u.1) = (G.profile.val : Measure Level).restrict (Ioi u.1) from hres]
  have hB : Measurable B := by
    let H (u : Level × Ω) := C u
    exact (hmC.stronglyMeasurable.integral_prod_right' (ν := P.restrict A)).measurable
  have hpull (t : Level) :
      (∫ r in Ioi t, B r ∂ν) = ∫ r, if t < restartPureDyadicMesh.round j r then
        B (restartPureDyadicMesh.round j r) else 0 ∂freeMeasure D := by
    let f (r : Level) := if t < r then B r else 0
    have hfm : Measurable f := Measurable.ite measurableSet_Ioi hB measurable_const
    rw [← integral_indicator measurableSet_Ioi]
    change (∫ r, f r ∂ν) = _
    have hmap : ν = (freeMeasure D).map (restartPureDyadicMesh.round j) :=
      freeMeasure_pinRoundedTrial D restartPureDyadicMesh j
    rw [hmap]
    exact integral_map (restartPureDyadicMesh.measurable j).aemeasurable hfm.aestronglyMeasurable
  have h := actual_finite_mixed_pairing X hρ j a q b haq hqb hX E hE l hInd hW hA
  dsimp only at h
  rw [h, show (fun u : Level × Ω => restartActualFiberMixedScore X j a E l
      (u.1, (u.2, X.stoppedWiener a u.2))) =
        (fun u => c * (cdf G u.1 * C u + ∫ r in Ioi u.1, J (u.1,r,u.2) ∂ν)) from funext hscore,
    integral_const_mul, hs]
  change c * (∫ t in Ioc q b, cdf G t * B t + (∫ r in Ioi t, B r ∂ν) ∂elapsedMeasure a b) = _
  simp_rw [hpull, elapsedMeasure_restrict_Ioc_of_le haq hqb, c]

end SKUpper
