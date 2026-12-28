module
public import SKUpper.Assemblies.II.RestartPhysicalCompletedRectangle
public import SKUpper.Assemblies.II.RestartElapsedClockCrop
public import SKUpper.Assemblies.II.RestartStrictFuturePairingProjection
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem restartRawPast_le_actualPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : restartRawPast X a q ≤ X.past a q := by
  have hm (r : Level) (hqr : q ≤ r) : restartRawPast X a q ≤ restartRawPast X a r := by
    apply sup_le_sup_left
    apply iSup_le
    intro u
    exact le_iSup (fun v : {v : Level // a ≤ v ∧ v ≤ r} =>
      MeasurableSpace.comap (fun ω => elapsedField D v.val (X.sample ω)) inferInstance)
      ⟨u.val, u.property.1, u.property.2.trans hqr⟩
  change restartRawPast X a q ≤ augmentedPast (X.law : Measure Ω) (restartRawPast X a) q
  unfold augmentedPast
  by_cases h : q = 1
  · rw [ite_eq_left h]
    exact le_sup_left
  · rw [ite_eq_right h]
    exact le_iInf fun r => (hm r.val r.property.le).trans le_sup_left

theorem restart_setIntegral_completed_eq_raw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) {A : Set Ω} (hA : MeasurableSet A)
    (f : Ω → ℝ) (hf : Measurable f) :
    (∫ ω in A, f ω ∂P.completion) = ∫ ω in A, f ω ∂P := by
  let mc := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Pc : @Measure Ω mc := P.completion
  have hm : m ≤ mc := le_eventuallyMeasurableSpace
  have htrim : Pc.trim hm = P := @Measure.ext Ω m _ _ fun _ hU => trim_measurableSet_eq hm hU
  have hrestrict : (Pc.restrict A).trim hm = P.restrict A :=
    (restrict_trim hm Pc hA).symm.trans
      (congrArg (fun Q : @Measure Ω m => Q.restrict A) htrim)
  exact (integral_trim (β := Ω) (μ := Pc.restrict A) hm hf.stronglyMeasurable).trans
    (congrArg (fun Q : @Measure Ω m => ∫ ω, f ω ∂Q) hrestrict)

theorem restart_actual_covariance_tower {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q r : Level)
    (E : Ω → Configuration D.N → Bool) (i : Fin D.N)
    (C : Level × Ω → ℝ) (J : Level × Level × Ω → ℝ)
    (hCm : Measurable C) (hJm : Measurable J)
    (K : ℝ) (hCb : ∀ u, ‖C u‖ ≤ K)
    (hC : (fun ω => C (r,ω)) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a r E i)
    (hJ : (fun ω => J (q,r,ω)) =ᵐ[(X.law : Measure Ω)]
      X.project a q (X.eventCovariance a r E i))
    (hle : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    {A : Set Ω} (hA : MeasurableSet A) (hAq : MeasurableSet[X.past a q] A) :
    (∫ ω in A, J (q,r,ω) ∂(X.law : Measure Ω)) =
      ∫ ω in A, C (r,ω) ∂(X.law : Measure Ω) := by
  let P : Measure Ω := X.law
  let mc := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let hFin : IsFiniteMeasure Q := ⟨measure_lt_top P univ⟩
  let hFinTrim : @IsFiniteMeasure Ω (X.past a q) (@Measure.trim Ω (X.past a q) mc Q hle) :=
    @isFiniteMeasure_trim Ω (X.past a q) mc Q hle hFin
  let hSF : @SigmaFinite Ω (X.past a q) (Q.trim hle) :=
    @IsFiniteMeasure.toSigmaFinite Ω (X.past a q) (Q.trim hle) hFinTrim
  have hcr : Measurable (fun ω => C (r,ω)) := hCm.comp measurable_prodMk_left
  have hjqr : Measurable (fun ω => J (q,r,ω)) :=
    hJm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hCi : Integrable (fun ω => C (r,ω)) Q :=
    (integrable_const (μ := Q) K).mono'
      hcr.nullMeasurable.measurable'.aestronglyMeasurable (.of_forall fun ω => hCb (r,ω))
  have hCa : (fun ω => C (r,ω)) =ᵐ[Q] X.eventCovariance a r E i := hC
  have hJa : (fun ω => J (q,r,ω)) =ᵐ[Q]
      Q[(X.eventCovariance a r E i) | X.past a q] := hJ
  have hAq' : MeasurableSet[X.past a q] (A : Set (NullMeasurableSpace Ω P)) := hAq
  calc
    _ = ∫ ω in A, J (q,r,ω) ∂Q := (restart_setIntegral_completed_eq_raw P hA _ hjqr).symm
    _ = ∫ ω in A, Q[(fun ω => C (r,ω)) | X.past a q] ω ∂Q :=
      integral_congr_ae (ae_restrict_of_ae (hJa.trans (condExp_congr_ae hCa).symm))
    _ = ∫ ω in A, C (r,ω) ∂Q :=
      @setIntegral_condExp Ω ℝ (X.past a q) mc Q (fun ω => C (r,ω)) A
        inferInstance inferInstance inferInstance hle hSF hCi hAq'
    _ = _ := restart_setIntegral_completed_eq_raw P hA _ hcr

theorem restart_scalarScore_data {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level)
    (C : Level × Ω → ℝ) (J : Level × Level × Ω → ℝ)
    (hCm : Measurable C) (hJm : Measurable J)
    (hCb : ∀ u, ‖C u‖ ≤ 2) (hJb : ∀ u, ‖J u‖ ≤ 2) :
    let f (u : Level × Ω) :=
      Real.sqrt (clockMass D.N D.β D.ρ) *
        (cdf D u.1 * C u + ∫ r in Ioi u.1, J (u.1,r,u.2) ∂freeMeasure D)
    Measurable f ∧ Integrable f ((elapsedMeasure a b).prod (X.law : Measure Ω)) ∧
      Integrable (fun u : Level × NullMeasurableSpace Ω (X.law : Measure Ω) => f (u.1,u.2))
        ((elapsedMeasure a b).prod (X.law : Measure Ω).completion) := by
  intro f
  let ν := freeMeasure D
  let c := Real.sqrt (clockMass D.N D.β D.ρ)
  let S (u : Level × Ω) := ∫ r in Ioi u.1, J (u.1,r,u.2) ∂ν
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let G (u : (Level × Ω) × Level) := if u.1.1 < u.2 then J (u.1.1,u.2,u.1.2) else 0
  have hG : Measurable G := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
    (hJm.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))) measurable_const
  have hS : Measurable S := by
    have he (u : Level × Ω) : S u = ∫ r, G (u,r) ∂ν := by
      unfold S
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [funext he]
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hSb (u : Level × Ω) : ‖S u‖ ≤ 2 * ν.real univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ν.restrict (Ioi u.1))
      (.of_forall fun r => hJb (u.1,r,u.2))
    rw [measureReal_restrict_apply_univ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by norm_num))
  have hcdf : Measurable (fun u : Level × Ω => cdf D u.1) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hf : Measurable f := measurable_const.mul ((hcdf.mul hCm).add hS)
  have hfb (u : Level × Ω) : ‖f u‖ ≤ c * (2 + 2 * ν.real univ) := by
    change ‖c * (cdf D u.1 * C u + S u)‖ ≤ _
    have hloc : ‖cdf D u.1 * C u‖ ≤ 2 := by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ cdf D u.1 from Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hCb u)
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hloc (hSb u)))
      (Real.sqrt_nonneg _)
  let P : Measure Ω := X.law
  let : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have hId : @Measurable (NullMeasurableSpace Ω P) Ω
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) m (fun ω => ω) :=
    fun _ hA => hA.nullMeasurableSet
  exact ⟨hf, (integrable_const _).mono' hf.aestronglyMeasurable (.of_forall hfb),
    (integrable_const _).mono' (hf.comp (measurable_fst.prodMk (hId.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun u => hfb (u.1,u.2))⟩

end SKUpper
