module
public import SKUpper.Assemblies.II.RestartPredictableParametricIntegral
public import SKUpper.Assemblies.II.RestartPredictableDelay
public import SKUpper.Definitions.Local.II.EventInnovation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace SKUpper

set_option maxHeartbeats 600000

private theorem stronglyMeasurable_of_aeStronglyMeasurable_with_nulls
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) {G : MeasurableSpace Ω}
    (hnull : ∀ S : Set Ω, P S = 0 → MeasurableSet[G] S) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[G] f P) : StronglyMeasurable[G] f := by
  let : MeasurableSpace Ω := G
  let v := hf.mk f
  have hv : Measurable[G] v := hf.stronglyMeasurable_mk.measurable
  let N := {x | f x ≠ v x}
  have hn : P N = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [hf.ae_eq_mk] with x hx
    simpa [N] using hx
  refine Measurable.stronglyMeasurable (fun B hB => ?_)
  have he : f ⁻¹' B = (v ⁻¹' B \ N) ∪ ((f ⁻¹' B) ∩ N) := by
    ext x
    by_cases hx : f x = v x <;> simp [N, hx]
  rw [he]
  exact ((hv hB).diff (hnull N hn)).union
    (hnull _ (measure_mono_null inter_subset_right hn))

private theorem predictableLevel_le_product {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) : F.predictable ≤ (inferInstance : MeasurableSpace (Level × Ω)) :=
  measurableSpace_le_predictable_of_measurableSet
    (fun _S hS => (measurableSet_singleton _).prod (F.le ⊥ _ hS))
    (fun t _S hS => measurableSet_Ioi.prod (F.le t _ hS))

theorem elapsed_predictable_representative_of_ae_adapted {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration Level m)
    (hnull : ∀ t S, P S = 0 → MeasurableSet[F t] S)
    (a b : Level) (f : Level × Ω → ℝ) (hf : Measurable f) (K : ℝ)
    (hK : ∀ q, ‖f q‖ ≤ K)
    (hsec : ∀ t, AEStronglyMeasurable[F t] (fun x => f (t, x)) P) :
    ∃ g : Level → Ω → ℝ, IsStronglyPredictable F g ∧
      Function.uncurry g =ᵐ[(elapsedMeasure a b).prod P] f := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hp : Continuous p := continuous_projIcc
  let v (x : Ω) (r : ℝ) := f (p r, x)
  have hm : Measurable (fun z : ℝ × Ω => v z.2 z.1) :=
    hf.comp ((hp.measurable.comp measurable_fst).prodMk measurable_snd)
  have hlocal (x : Ω) : LocallyIntegrable (v x) volume := by
    refine locallyIntegrable_iff.mpr fun K₀ hK₀ => ?_
    let : IsFiniteMeasure (volume.restrict K₀) :=
      isFiniteMeasure_restrict.mpr hK₀.measure_lt_top.ne
    exact (integrable_const K).mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable
      (.of_forall fun r => hK (p r, x))
  let U (x : Ω) (t : ℝ) := ∫ r in (0 : ℝ)..t, v x r
  let V (t : Level) (x : Ω) := U x (t : ℝ)
  have hUc (x : Ω) : Continuous (U x) :=
    intervalIntegral.continuous_primitive (fun s t =>
      intervalIntegrable_iff.mpr
        (((hlocal x).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)) 0
  have hVc (x : Ω) : Continuous (fun t => V t x) := (hUc x).comp continuous_subtype_val
  have hVa : StronglyAdapted F V := by
    intro t
    let ν := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
      ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
    have hsc : ∀ᵐ r ∂ν, AEStronglyMeasurable[F t] (fun x => v x r) P := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      have ht : p r ≤ t := by
        change (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) ≤ (t : ℝ)
        rw [projIcc_of_mem _ ⟨hr.1.le, hr.2.trans t.property.2⟩]
        exact hr.2
      exact AEStronglyMeasurable.mono (F.mono ht) (hsec (p r))
    have hV' := aeStronglyMeasurable_parametricIntegral P ν (F.le t)
      (fun z : ℝ × Ω => v z.2 z.1) hm K (fun z => hK (p z.1, z.2)) hsc
    have heq : V t = fun x => ∫ r, v x r ∂ν := funext fun x =>
      intervalIntegral.integral_of_le t.property.1
    rw [heq]
    exact stronglyMeasurable_of_aeStronglyMeasurable_with_nulls P (hnull t) hV'
  have hVp := hVa.isStronglyProgressive_of_continuous hVc
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let d (n : ℕ) (t : Level) : Level := p ((t : ℝ) - ε n)
  have hd_bot (n : ℕ) : d n ⊥ = ⊥ :=
    projIcc_of_le_left _ (by change (0 : ℝ) - ε n ≤ 0; linarith [hεpos n])
  have hd_lt (n : ℕ) (t : Level) (ht : ⊥ < t) : d n t < t := by
    by_cases hz : (t : ℝ) - ε n ≤ 0
    · have hbot : d n t = ⊥ := projIcc_of_le_left _ hz
      rw [hbot]
      exact ht
    · change (projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) - ε n) : ℝ) < (t : ℝ)
      have hn : (t : ℝ) - ε n ∈ Icc (0 : ℝ) 1 :=
        ⟨le_of_not_ge hz, by linarith [t.property.2, hεpos n]⟩
      rw [projIcc_of_mem _ hn]
      linarith [hεpos n]
  have hd_tendsto (t : Level) : Tendsto (fun n => d n t) atTop (𝓝 t) := by
    have ht : Tendsto (fun n => (t : ℝ) - ε n) atTop (𝓝 (t : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (t : ℝ))).sub hε
    have h := (hp.tendsto (t : ℝ)).comp ht
    have hpval : p (t : ℝ) = t := projIcc_val zero_le_one t
    rw [hpval] at h
    exact h
  have hdelay (n : ℕ) : IsStronglyPredictable F (fun t x => V (d n t) x) :=
    stronglyPredictable_of_progressive_level_delay F V hVp (d n)
      (hp.measurable.comp (measurable_subtype_coe.sub measurable_const)) (hd_bot n) (hd_lt n)
  have hVpredictable : IsStronglyPredictable F V := by
    change StronglyMeasurable[F.predictable] (Function.uncurry V)
    refine stronglyMeasurable_of_tendsto atTop hdelay (tendsto_pi_nhds.mpr fun z => ?_)
    exact ((hVc z.2).tendsto z.1).comp (hd_tendsto z.1)
  let A (n : ℕ) (t : Level) (x : Ω) := (-ε n)⁻¹ * (V (d n t) x - V t x)
  have hA (n : ℕ) : IsStronglyPredictable F (A n) :=
    ((hdelay n).sub hVpredictable).const_smul ((-ε n)⁻¹)
  let g (t : Level) (x : Ω) := limUnder atTop (fun n => A n t x)
  have hg : IsStronglyPredictable F g := by
    let : MeasurableSpace (Level × Ω) := F.predictable
    exact StronglyMeasurable.limUnder hA
  have hg' : Measurable (Function.uncurry g) := hg.measurable.mono (predictableLevel_le_product F) le_rfl
  refine ⟨g, hg, ?_⟩
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    infer_instance
  have hs : MeasurableSet {z : Level × Ω | g z.1 z.2 = f z} := measurableSet_eq_fun hg' hf
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  apply (Measure.ae_ae_comm hs).mpr
  apply Eventually.of_forall
  intro x
  change ∀ᵐ t ∂(volume.restrict (Icc (a : ℝ) (b : ℝ))).map p, g t x = f (t, x)
  apply (ae_map_iff hp.measurable.aemeasurable
    (measurableSet_eq_fun (hg'.comp (measurable_id.prodMk measurable_const))
      (hf.comp (measurable_id.prodMk measurable_const)))).mpr
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral (hlocal x))] with r hr hderiv
  have hr1 : r ≤ 1 := hr.2.trans b.property.2
  have hr0 : 0 < r := a.property.1.trans_lt hr.1
  have hpr : ((p r : Level) : ℝ) = r := by
    change (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r
    rw [projIcc_of_mem _ ⟨hr0.le, hr1⟩]
  have hleft : Tendsto (fun n => -ε n) atTop (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hε.neg, .of_forall fun n => neg_neg_of_pos (hεpos n)⟩
  have harr := (hderiv 0).tendsto_slope_zero_left.comp hleft
  have hterm : (fun n => A n (p r) x) =ᶠ[atTop]
      (fun n => (-ε n)⁻¹ • (U x (r + -ε n) - U x r)) := by
    filter_upwards [hε.eventually (Iio_mem_nhds hr0)] with n hn
    have hdval : ((d n (p r) : Level) : ℝ) = r + -ε n := by
      change (projIcc (0 : ℝ) 1 zero_le_one (((p r : Level) : ℝ) - ε n) : ℝ) = _
      have he : r - ε n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hεpos n]⟩
      rw [hpr, projIcc_of_mem _ he]
      ring
    simp [A, V, hdval, hpr, smul_eq_mul]
  have hlim : Tendsto (fun n => A n (p r) x) atTop (𝓝 (f (p r, x))) :=
    harr.congr' hterm.symm
  exact hlim.limUnder_eq

end SKUpper
