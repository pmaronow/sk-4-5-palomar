module
public import SKUpper.Assemblies.II.RestartElapsedPredictableRepresentative
public import SKUpper.Definitions.Local.II.EventInnovation

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 650000

private theorem null_measurableSet_augmentedPast {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (R : Level → MeasurableSpace Ω) (t : Level) {S : Set Ω}
    (hS : P S = 0) : MeasurableSet[augmentedPast P R t] S := by
  have hle : MeasurableSpace.generateFrom {U : Set Ω | P U = 0} ≤ augmentedPast P R t := by
    unfold augmentedPast
    split
    · exact le_sup_right
    · exact le_iInf fun _ => le_sup_right
  exact hle S (MeasurableSpace.measurableSet_generateFrom hS)

theorem strictFutureScore_predictable_representative
    {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (a b : Level) (E : Ω → Configuration D.N → Bool)
    (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N)
    (hCm : Measurable C) (hJm : Measurable J)
    (hCb : ∀ u, ‖C u‖ ≤ 2) (hJb : ∀ u, ‖J u‖ ≤ 2)
    (hC : ∀ z, a ≤ z → ∀ i, (fun ω => C (z, ω) i) =ᵐ[(X.law : Measure Ω)]
      X.eventCovariance a z E i)
    (hJ : ∀ z r, a ≤ z → z < r → ∀ i, (fun ω => J (z, r, ω) i) =ᵐ[(X.law : Measure Ω)]
      X.project a z (X.eventCovariance a r E i))
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q)) (i : Fin D.N) :
    ∃ g : Level → NullMeasurableSpace Ω (X.law : Measure Ω) → ℝ,
      IsStronglyPredictable F g ∧
      (∀ᵐ u ∂(elapsedMeasure a b).prod (X.law : Measure Ω).completion,
        g u.1 u.2 = (Real.sqrt (clockMass D.N D.β D.ρ) •
          (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D)) i) := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let Q : Measure Ωc := P.completion
  let : IsFiniteMeasure Q := ⟨show P univ < ⊤ from measure_lt_top P _⟩
  let ν := freeMeasure D
  let : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let L : Field D.N →L[ℝ] ℝ := PiLp.proj _ _ i
  let Cc : Level × Ωc → Field D.N := C
  let Jc : Level × Level × Ωc → Field D.N := J
  have hid : @Measurable Ωc Ω (@NullMeasurableSpace.instMeasurableSpace Ω m P) m
      (fun x => x) := fun _ hs => hs.nullMeasurableSet (μ := P)
  have hι : @Measurable (Level × Ωc) (Level × Ω) inferInstance
      (MeasurableSpace.prod inferInstance m) (fun z => (z.1, z.2)) :=
    measurable_fst.prodMk (hid.comp measurable_snd)
  have hι' : @Measurable (Level × Level × Ωc) (Level × Level × Ω) inferInstance
      (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance m))
      (fun z => (z.1, z.2.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (hid.comp measurable_snd.snd))
  have hCm' : Measurable Cc := hCm.comp hι
  have hJm' : Measurable Jc := hJm.comp hι'
  have hnul (t : Level) (S : Set Ωc) (hS : Q S = 0) : MeasurableSet[F t] S := by
    rw [hF]
    exact @null_measurableSet_augmentedPast Ω m P _ (max a t) S hS
  have hCa (t : Level) (ht : a ≤ t) : AEStronglyMeasurable[F t] (fun x : Ωc => L (Cc (t, x))) Q := by
    have hva : StronglyMeasurable[F t] (X.eventCovariance a t E i) := by
      rw [hF, max_eq_right ht]
      unfold ElapsedExperiment.eventCovariance ElapsedExperiment.project
      exact stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp)
    exact hva.aestronglyMeasurable.congr (hC t ht i).symm
  have hJa (t r : Level) (ht : a ≤ t) (hr : t < r) :
      AEStronglyMeasurable[F t] (fun x : Ωc => L (Jc (t, r, x))) Q := by
    have hva : StronglyMeasurable[F t] (X.project a t (X.eventCovariance a r E i)) := by
      rw [hF, max_eq_right ht]
      unfold ElapsedExperiment.project
      exact stronglyMeasurable_condExp
    exact hva.aestronglyMeasurable.congr (hJ t r ht hr i).symm
  let tail (u : Level × Ωc) : ℝ := ∫ r in Ioi u.1, L (Jc (u.1, r, u.2)) ∂ν
  have htailm : Measurable tail := by
    let G (v : (Level × Ωc) × Level) : ℝ :=
      if v.1.1 < v.2 then L (Jc (v.1.1, v.2, v.1.2)) else 0
    have hm : Measurable G := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      (L.continuous.measurable.comp (hJm'.comp
        (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))) measurable_const
    have he (u : Level × Ωc) : tail u = ∫ r, G (u, r) ∂ν := by
      dsimp only [tail]
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [show tail = (fun u => ∫ r, G (u, r) ∂ν) from funext he]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have htaila (t : Level) (ht : a ≤ t) :
      AEStronglyMeasurable[F t] (fun x : Ωc => tail (t, x)) Q := by
    refine aeStronglyMeasurable_parametricIntegral Q (ν.restrict (Ioi t)) (F.le t)
      (fun u : Level × Ωc => L (Jc (t, u.1, u.2)))
      (L.continuous.measurable.comp (hJm'.comp (measurable_const.prodMk measurable_id))) 2
      (fun u => (PiLp.norm_apply_le (Jc (t, u.1, u.2)) i).trans (hJb _)) ?_
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with r hr
    exact hJa t r ht hr
  let σ := Real.sqrt (clockMass D.N D.β D.ρ)
  let f (u : Level × Ωc) := if a ≤ u.1 then σ * (cdf D u.1 * L (Cc u) + tail u) else 0
  have hfm : Measurable f := by
    have hcdf : Measurable (fun u : Level × Ωc => cdf D u.1) :=
      (Paper.parisiCDF_monotone D.profile.val).measurable.comp
        (measurable_subtype_coe.comp measurable_fst)
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (measurable_const.mul ((hcdf.mul (L.continuous.measurable.comp hCm')).add htailm)) measurable_const
  have hfa (t : Level) : AEStronglyMeasurable[F t] (fun x : Ωc => f (t, x)) Q := by
    by_cases ht : a ≤ t
    · have h := (((hCa t ht).const_smul (cdf D t)).add (htaila t ht)).const_smul σ
      refine h.congr (Eventually.of_forall fun x => ?_)
      change σ * (cdf D t * L (Cc (t, x)) + tail (t, x)) = f (t, x)
      exact (ite_eq_left ht).symm
    · simp only [f, ite_eq_right ht]
      exact stronglyMeasurable_const.aestronglyMeasurable
  have hfb (u : Level × Ωc) : ‖f u‖ ≤ σ * (2 + 2 * ν.real univ) := by
    have hσ : 0 ≤ σ := Real.sqrt_nonneg _
    by_cases hu : a ≤ u.1
    · have hct : 0 ≤ cdf D u.1 := Paper.parisiCDF_nonneg _ _
      have hctl : cdf D u.1 ≤ 1 := Paper.parisiCDF_le_one _ _
      have hcv : ‖cdf D u.1 * L (Cc u)‖ ≤ 2 := by
        rw [norm_mul, Real.norm_of_nonneg hct]
        have hc := (PiLp.norm_apply_le (Cc u) i).trans (hCb u)
        change ‖L (Cc u)‖ ≤ 2 at hc
        calc
          _ ≤ (1 : ℝ) * 2 := mul_le_mul hctl hc (norm_nonneg _) (by norm_num)
          _ = _ := one_mul _
      have htv : ‖tail u‖ ≤ 2 * ν.real univ := by
        have h := norm_integral_le_of_norm_le_const (μ := ν.restrict (Ioi u.1))
          (C := 2) (f := fun r => L (Jc (u.1, r, u.2)))
          (.of_forall fun r => (PiLp.norm_apply_le (Jc (u.1, r, u.2)) i).trans (hJb _))
        rw [measureReal_restrict_apply_univ] at h
        exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by norm_num))
      dsimp only [f]
      rw [ite_eq_left hu, norm_mul, Real.norm_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hcv htv)) hσ
    · rw [show f u = 0 from ite_eq_right hu, norm_zero]
      have hν : 0 ≤ ν.real univ := ENNReal.toReal_nonneg
      positivity
  obtain ⟨g, hg, he⟩ := elapsed_predictable_representative_of_ae_adapted Q F hnul a b f hfm _ hfb hfa
  refine ⟨g, hg, ?_⟩
  have htime : ∀ᵐ t ∂elapsedMeasure a b, a ≤ t := by
    unfold elapsedMeasure
    apply (ae_map_iff (continuous_projIcc.measurable.aemeasurable) measurableSet_Ici).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩
    change (a : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ)
    rw [projIcc_of_mem _ hr']
    exact hr.1
  change ∀ᵐ u : Level × Ωc ∂(elapsedMeasure a b).prod Q,
    g u.1 u.2 = L (σ • (cdf D u.1 • Cc u + ∫ r in Ioi u.1, Jc (u.1, r, u.2) ∂ν))
  filter_upwards [he, Measure.quasiMeasurePreserving_fst.ae htime] with u hu hau
  change g u.1 u.2 = f u at hu
  rw [hu]
  change (if a ≤ u.1 then σ * (cdf D u.1 * L (Cc u) + tail u) else 0) = _
  rw [ite_eq_left hau]
  have hjm : Measurable (fun r => Jc (u.1, r, u.2)) :=
    hJm'.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hjI : Integrable (fun r => Jc (u.1, r, u.2)) (ν.restrict (Ioi u.1)) :=
    (integrable_const (2 : ℝ)).mono' hjm.aestronglyMeasurable
      (.of_forall fun r => hJb (u.1, r, u.2))
  have hj := L.integral_comp_comm hjI
  change σ * (cdf D u.1 * L (Cc u) + ∫ r in Ioi u.1, L (Jc (u.1, r, u.2)) ∂ν) =
    L (σ • (cdf D u.1 • Cc u + ∫ r in Ioi u.1, Jc (u.1, r, u.2) ∂ν))
  rw [hj, map_smul, map_add, map_smul]
  rfl

end SKUpper
