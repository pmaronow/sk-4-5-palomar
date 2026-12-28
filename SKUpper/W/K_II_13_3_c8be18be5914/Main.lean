module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.RestartInnovationParts

import QuantitativePaper.VectorTiltedBrownian
import QuantitativePaper.VectorStochasticGrid
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.BoundedContinuousFunction

noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped NNReal ENNReal Topology

namespace SKUpper

variable {D : Trial} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {X : ElapsedExperiment D Ω} {a : Level}

@[instance_reducible] private def rawPast (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

private theorem rawPast_mono : Monotone (rawPast X a) := by
  intro q r hqr
  refine sup_le_sup_left (iSup_le fun u => ?_) _
  exact le_iSup_of_le ⟨u.val, u.property.1, u.property.2.trans hqr⟩ le_rfl

private theorem rawPast_le (hc : X.IsCompatible a) (q : Level) : rawPast X a q ≤ mΩ := by
  refine sup_le hc.2.2.2.1 (iSup_le fun u => ?_)
  exact ((measurable_pi_apply (⟨u.val, u.property.1⟩ : {q : Level // a ≤ q})).comp
    hc.2.2.2.2.1.fst).comap_le

@[instance_reducible] private def nullSpace (X : ElapsedExperiment D Ω) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {s : Set Ω | (X.law : Measure Ω) s = 0}

private theorem raw_le_augmented (q : Level) : rawPast X a q ≤ X.past a q := by
  change _ ≤ (if q = 1 then rawPast X a q ⊔ nullSpace X else
    ⨅ r : {r : Level // q < r}, rawPast X a r.val ⊔ nullSpace X)
  split_ifs
  · exact le_sup_left
  · exact le_iInf fun r => (rawPast_mono r.property.le).trans le_sup_left

private theorem past_mono : Monotone (X.past a) := by
  intro q r hqr
  change (if q = 1 then rawPast X a q ⊔ nullSpace X else
    ⨅ s : {s : Level // q < s}, rawPast X a s.val ⊔ nullSpace X) ≤
    (if r = 1 then rawPast X a r ⊔ nullSpace X else
      ⨅ s : {s : Level // r < s}, rawPast X a s.val ⊔ nullSpace X)
  by_cases hq : q = 1
  · have hr : r = 1 := le_antisymm r.property.2 (hq ▸ hqr)
    subst q
    subst r
    rfl
  by_cases hr : r = 1
  · simpa only [ite_eq_right hq, ite_eq_left hr] using
      (iInf_le (fun s : {s : Level // q < s} => rawPast X a s.val ⊔ nullSpace X)
        ⟨r, lt_of_le_of_ne hqr (by rintro rfl; exact hq hr)⟩)
  · rw [ite_eq_right hq, ite_eq_right hr]
    exact le_iInf fun s => iInf_le_of_le ⟨s.val, hqr.trans_lt s.property⟩ le_rfl

private theorem past_le (hc : X.IsCompatible a) (q : Level) :
    X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) := by
  have hb (r : Level) : rawPast X a r ⊔ nullSpace X ≤
      NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) := by
    apply sup_le
    · intro s hs
      exact (rawPast_le hc r s hs).nullMeasurableSet
    · apply MeasurableSpace.generateFrom_le
      intro s hs
      exact NullMeasurableSet.of_null hs
  change (if q = 1 then rawPast X a q ⊔ nullSpace X else
    ⨅ r : {r : Level // q < r}, rawPast X a r.val ⊔ nullSpace X) ≤ _
  split_ifs with hq
  · exact hb q
  · exact iInf_le_of_le ⟨1, lt_of_le_of_ne q.property.2 hq⟩ (hb 1)

private def eventFiltration (hc : X.IsCompatible a) :
    Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))) where
  seq q := X.past a (max a q)
  mono' := past_mono.comp (monotone_const.max monotone_id)
  le' q := past_le hc (max a q)

private theorem eventIndicator_integrable (hc : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) :
    Integrable (X.eventIndicator E) (X.law : Measure Ω).completion := by
  have hE' (σ) : Measurable (fun ω => E ω σ) := (hE σ).mono hc.2.2.2.1 le_rfl
  have huncurry : Measurable (Function.uncurry E) := measurable_from_prod_countable_left hE'
  have hbool : Measurable (fun ω => E ω (X.sample ω).2) :=
    huncurry.comp (measurable_id.prodMk hc.1.snd)
  have hm : Measurable (X.eventIndicator E) := by
    unfold ElapsedExperiment.eventIndicator
    exact (measurable_of_finite (fun b : Bool => if b then (1 : ℝ) else 0)).comp hbool
  have hm' : Measurable[NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))]
      (X.eventIndicator E) := fun s hs => (hm hs).nullMeasurableSet
  let : IsProbabilityMeasure (X.law : Measure Ω).completion := ⟨X.law.prop.measure_univ⟩
  refine (integrable_const (μ := (X.law : Measure Ω).completion) (1 : ℝ)).mono'
    hm'.aestronglyMeasurable (.of_forall fun ω => ?_)
  unfold ElapsedExperiment.eventIndicator
  split <;> norm_num

private theorem project_martingale (hc : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) :
    Martingale (fun q => X.project a (max a q) (X.eventIndicator E))
      (eventFiltration hc) (X.law : Measure Ω).completion := by
  let : IsProbabilityMeasure (X.law : Measure Ω).completion := ⟨X.law.prop.measure_univ⟩
  exact @martingale_condExp (NullMeasurableSpace Ω (X.law : Measure Ω)) ℝ Level _ _ _ _ _
    (X.eventIndicator E) (eventFiltration hc) (X.law : Measure Ω).completion
    (IsFiniteMeasure.sigmaFiniteFiltration (X.law : Measure Ω).completion (eventFiltration hc))

private def observedField (X : ElapsedExperiment D Ω) (q : Level) (ω : Ω) : Field D.N :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal
    (X.sample ω).1

private theorem observedField_measurable {q u : Level} (hau : a ≤ u) (huq : u ≤ q) :
    Measurable[rawPast X a q] (observedField X u) := by
  have h : Measurable[rawPast X a q] (fun ω => elapsedField D u (X.sample ω)) :=
    measurable_iff_comap_le.mpr ((le_iSup (fun v : {v : Level // a ≤ v ∧ v ≤ q} =>
      MeasurableSpace.comap (fun ω => elapsedField D v.val (X.sample ω)) inferInstance)
      ⟨u, hau, huq⟩).trans le_sup_right)
  exact (WithLp.measurable_toLp 2 _).comp h

private theorem enteringDisorder_measurable (hc : X.IsCompatible a) :
    Measurable[X.entry] (fun ω => (X.sample ω).1.1) := by
  apply measurable_iff_comap_le.mpr
  refine le_trans ?_ hc.2.2.1
  unfold ElapsedExperiment.entryPast observedPast
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
  exact le_sup_left

set_option maxHeartbeats 800000 in
private theorem innovation_measurable_raw (hc : X.IsCompatible a) (hρ : 0 < D.ρ)
    {q : Level} (haq : a ≤ q) : Measurable[rawPast X a q] (X.innovation a q) := by
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  have hσ : σ ≠ 0 := by
    apply Real.sqrt_ne_zero'.mpr
    have he : 1 - oldTime D = D.ρ := by unfold oldTime; ring
    rw [he]
    exact mul_pos hρ (sq_pos_of_pos D.positiveBeta)
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let clip (t : ℝ) : Level :=
    ⟨projIcc (a : ℝ) (q : ℝ) haq t,
      a.property.1.trans (projIcc (a : ℝ) (q : ℝ) haq t).property.1,
      (projIcc (a : ℝ) (q : ℝ) haq t).property.2.trans q.property.2⟩
  have hcclip : Continuous clip := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_projIcc
  let drift (t : ℝ) (ω : Ω) : Field D.N :=
    d.drift t.toNNReal (X.sample ω).1.1 (observedField X (clip t) ω)
  let prodSpace := (inferInstance : MeasurableSpace ℝ).prod (rawPast X a q)
  have hm : @Measurable (ℝ × Ω) _ prodSpace inferInstance (Function.uncurry drift) := by
    have hx : @Measurable (ℝ × Ω) _ prodSpace inferInstance
        (Function.uncurry fun t ω => observedField X (clip t) ω) := by
      apply measurable_uncurry_of_continuous_of_measurable (m := rawPast X a q)
      · intro ω
        exact (continuous_vectorMeasureState _ _ _ _ (X.sample ω).1).comp
          (continuous_real_toNNReal.comp (continuous_subtype_val.comp hcclip))
      · intro t
        exact observedField_measurable (u := clip t) (projIcc (a : ℝ) (q : ℝ) haq t).property.1
          (projIcc (a : ℝ) (q : ℝ) haq t).property.2
    have hmFst : @Measurable (ℝ × Ω) ℝ prodSpace inferInstance Prod.fst := measurable_fst
    have hmSnd : @Measurable (ℝ × Ω) Ω prodSpace (rawPast X a q) Prod.snd := measurable_snd
    have hold : Measurable[rawPast X a q] (fun ω => (X.sample ω).1.1) :=
      (enteringDisorder_measurable hc).mono le_sup_left le_rfl
    let data (z : ℝ × Ω) : ℝ≥0 × ((Couplings D.N × ℝ) × Field D.N) :=
      (z.1.toNNReal, (X.sample z.2).1.1, observedField X (clip z.1) z.2)
    have hdata : @Measurable (ℝ × Ω) _ prodSpace inferInstance data :=
      (continuous_real_toNNReal.measurable.comp hmFst).prodMk ((hold.comp hmSnd).prodMk hx)
    let evaluate (z : ℝ≥0 × ((Couplings D.N × ℝ) × Field D.N)) := d.drift z.1 z.2.1 z.2.2
    have hd : Measurable evaluate := d.measurable
    have he : Function.uncurry drift = evaluate ∘ data := rfl
    rw [he]
    exact hd.comp hdata
  have hInt : Measurable[rawPast X a q] (fun ω => ∫ t in (a : ℝ)..(q : ℝ), drift t ω) := by
    simp only [intervalIntegral.integral_of_le haq]
    have hs := @StronglyMeasurable.integral_prod_left' ℝ Ω (Field D.N) inferInstance
      (rawPast X a q) (volume.restrict (Ioc (a : ℝ) q)) inferInstance inferInstance inferInstance
      (Function.uncurry drift) hm.stronglyMeasurable
    exact hs.measurable
  have hRecovery (ω : Ω) : X.innovation a q ω = σ⁻¹ •
      (observedField X q ω - observedField X a ω - ∫ t in (a : ℝ)..(q : ℝ), drift t ω) := by
    let z := (X.sample ω).1
    let f (t : ℝ) : Field D.N := d.drift t.toNNReal z.1
      (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) t.toNNReal z)
    have hf (u v : ℝ) : IntervalIntegrable f volume u v := by
      apply (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun'
      · exact (d.measurable.comp (continuous_real_toNNReal.measurable.prodMk
          (measurable_const.prodMk (((continuous_vectorMeasureState _ _ _ _ z).comp
            continuous_real_toNNReal).measurable)))).aestronglyMeasurable
      · exact .of_forall fun t => d.norm_le _ _ _
    have hcl (t : ℝ) (ht : t ∈ Icc (a : ℝ) (q : ℝ)) : drift t ω = f t := by
      have he := projIcc_of_mem (show (a : ℝ) ≤ (q : ℝ) from haq) ht
      have ht' : (clip t : ℝ) = t :=
        congrArg (fun u : Icc (a : ℝ) (q : ℝ) => (u : ℝ)) he
      unfold drift f observedField
      rw [ht']
    have heq (u : Level) : observedField X u ω = σ • disorderVectorBrownian (u : ℝ).toNNReal z +
        ∫ t in (0 : ℝ)..(u : ℝ), f t := by
      have hu : (u : ℝ).toNNReal ≤ 1 := by
        simpa only [Real.toNNReal_one] using (Real.toNNReal_mono u.property.2)
      have he := vectorAdditiveState_equation d σ (0 : Field D.N) 1 (u : ℝ).toNNReal hu z
      change observedField X u ω = 0 + σ • disorderVectorBrownian (u : ℝ).toNNReal z +
        (∫ t in (0 : ℝ)..((u : ℝ).toNNReal : ℝ), f t) at he
      simpa only [zero_add, Real.coe_toNNReal _ u.property.1] using he
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf 0 a) (hf a q)
    have hdiff : σ • X.innovation a q ω =
        observedField X q ω - observedField X a ω - ∫ t in (a : ℝ)..(q : ℝ), drift t ω := by
      rw [intervalIntegral.integral_congr (fun t ht => hcl t (by
        simpa only [uIcc_of_le (show (a : ℝ) ≤ (q : ℝ) from haq)] using ht)),
        ElapsedExperiment.innovation, max_eq_right haq,
        smul_sub, heq q, heq a, ← hsplit]
      change σ • disorderVectorBrownian (q : ℝ).toNNReal z - _ = _
      abel
    rw [← hdiff, smul_smul, inv_mul_cancel₀ hσ, one_smul]
  rw [funext hRecovery]
  change Measurable[rawPast X a q] (σ⁻¹ • (observedField X q - observedField X a -
    (fun ω => ∫ t in (a : ℝ)..(q : ℝ), drift t ω)))
  exact (((observedField_measurable haq le_rfl).sub
    (observedField_measurable le_rfl haq)).sub hInt).const_smul σ⁻¹

private theorem innovation_stronglyAdapted (hc : X.IsCompatible a) (hρ : 0 < D.ρ) :
    StronglyAdapted (eventFiltration hc) (X.innovation a) := by
  intro q
  change StronglyMeasurable[X.past a (max a q)] (X.innovation a q)
  by_cases haq : a ≤ q
  · rw [max_eq_right haq]
    exact (innovation_measurable_raw hc hρ haq).stronglyMeasurable.mono (raw_le_augmented q)
  · have hz : X.innovation a q = 0 := by
      ext ω i
      simp only [ElapsedExperiment.innovation, max_eq_left (le_of_not_ge haq), sub_self,
        Pi.zero_apply]
    rw [hz]
    exact stronglyMeasurable_const

private theorem innovation_increment_law (hc : X.IsCompatible a) {q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) :
    HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
      (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
      (X.law : Measure Ω).completion := by
  have hs : Measurable[NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))]
      X.sample := fun s hs => (hc.1 hs).nullMeasurableSet
  have hmp : MeasurePreserving (α := NullMeasurableSpace Ω (X.law : Measure Ω))
      X.sample (X.law : Measure Ω).completion (physicalLaw D) := by
    refine ⟨hs, ?_⟩
    ext s hsm
    rw [Measure.map_apply hs hsm]
    change (X.law : Measure Ω) (X.sample ⁻¹' s) = physicalLaw D s
    rw [← Measure.map_apply hc.1 hsm, hc.2.1]
  have h := (hasLaw_disorderVectorBrownianIncrement_tilted (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) (q : ℝ).toNNReal (r : ℝ).toNNReal
      (Real.toNNReal_mono hqr)).comp
    (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).hasLaw
  refine (h.comp hmp.hasLaw).congr (.of_forall fun ω => ?_)
  change X.innovation a r ω - X.innovation a q ω =
    disorderVectorBrownianIncrement (q : ℝ).toNNReal (r : ℝ).toNNReal (X.sample ω).1
  simp only [ElapsedExperiment.innovation, max_eq_right haq, max_eq_right (haq.trans hqr),
    disorderVectorBrownianIncrement, sub_sub_sub_cancel_right]

private theorem restartField_eq_observed {q : Level} (haq : a ≤ q) (ω : Ω) :
    pinRestartField D (X.sample ω).1.1 a q (observedField X a ω) (X.sample ω).1.2 =
      observedField X q ω := by
  by_cases hqa : q ≤ a
  · obtain rfl : q = a := hqa.antisymm haq
    simp [pinRestartField]
  rw [pinRestartField, ite_eq_right hqa]
  let δ := ((q : ℝ) - (a : ℝ)).toNNReal
  have hδ : δ ≤ vectorRestartHorizon a := Real.toNNReal_mono (sub_le_sub_right q.property.2 _)
  have hδval : (δ : ℝ) = (q : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr haq)
  have hsum : (a : ℝ).toNNReal + δ = (q : ℝ).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal _ a.property.1,
      Real.coe_toNNReal _ q.property.1, hδval]
    ring
  have he : (1 - oldTime D) * D.β ^ 2 = fieldSpeed D.β D.ρ := by
    unfold oldTime fieldSpeed
    ring
  have hr := vectorAdditiveState_restart
    (vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) 0 a (X.sample ω).1 δ hδ
  rw [hsum, hδval] at hr
  change observedField X q ω = _ at hr
  rw [← he]
  exact hr.symm

private def restartProbability (X : ElapsedExperiment D Ω)
    (E : Ω → Configuration D.N → Bool) (q : Level) (ω : Ω) : ℝ :=
  ∑ σ : Configuration D.N, if E ω σ then
    (pinRestartSpin D (X.sample ω).1.1 q (observedField X q ω)).real {σ} else 0

private theorem restartProbability_pointwise (hmarked : MarkedLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {fixed : Set Level}
    (M : RetainedMesh fixed) (hM : NestedRightRounding M) {q : Level}
    (haf : a ∈ fixed) (hqf : q ∈ fixed) (haq : a ≤ q)
    (E : Ω → Configuration D.N → Bool) (ω : Ω) :
    Tendsto (fun n => X.restartedEventProbability (pinRoundedTrial D M n) rfl a q E ω)
      atTop (𝓝 (restartProbability X E q ω)) := by
  let g := (X.sample ω).1.1
  let w := (X.sample ω).1.2
  let x := observedField X a ω
  let xn (n : ℕ) : Field D.N := pinRestartField (pinRoundedTrial D M n) g a q x w
  have hshift := (hmarked.2.1.2 D hN hρ).2.2.2.2.2 fixed M hM
  have hfield := (hshift g a x (fun _ => x) tendsto_const_nhds).1 w q haq
  have hx : Tendsto xn atTop (𝓝 (observedField X q ω)) := by
    rw [← restartField_eq_observed haq ω]
    simpa only [M.retain _ _ haf, M.retain _ _ hqf] using hfield
  have hspin := (hshift g q (observedField X q ω) xn hx).2
  unfold ElapsedExperiment.restartedEventProbability restartProbability
  apply tendsto_finsetSum
  intro σ _
  change Tendsto (fun n => if E ω σ then (pinRestartSpin (pinRoundedTrial D M n) g q (xn n)).real
    {σ} else 0) atTop (𝓝 (if E ω σ then (pinRestartSpin D g q (observedField X q ω)).real {σ} else 0))
  have hσlim := hspin σ
  simp only [M.retain _ _ hqf] at hσlim
  cases hσ : E ω σ
  · simp
  · simpa [hσ] using hσlim

private theorem eventSum_mem_Icc {n : ℕ} (P : Measure (Configuration n))
    [IsProbabilityMeasure P] (A : Configuration n → Bool) :
    (∑ σ : Configuration n, if A σ then P.real {σ} else 0) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro σ _
    split <;> positivity
  · calc
      _ ≤ ∑ σ : Configuration n, P.real {σ} := by
        apply Finset.sum_le_sum
        intro σ _
        split
        · exact le_rfl
        · exact measureReal_nonneg
      _ = 1 := by rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

omit mΩ in
private theorem measurable_eventSum {m : MeasurableSpace Ω} {n : ℕ}
    {A : Ω → Configuration n → Bool} {P : Ω → Measure (Configuration n)}
    (hA : ∀ σ, Measurable[m] (fun ω => A ω σ)) (hP : Measurable[m] P) :
    Measurable[m] (fun ω => ∑ σ : Configuration n, if A ω σ then (P ω).real {σ} else 0) := by
  apply Finset.measurable_sum
  intro σ _
  exact Measurable.ite (hA σ (measurableSet_singleton true))
    (((Measure.measurable_coe (measurableSet_singleton σ)).comp hP).ennreal_toReal) measurable_const

set_option maxHeartbeats 800000 in
private theorem restartProbability_measurable_raw (hmarked : MarkedLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hc : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) {q : Level} (haq : a ≤ q) :
    Measurable[rawPast X a q] (restartProbability X E q) := by
  let data (ω : Ω) := ((X.sample ω).1.1, q, observedField X q ω)
  have hold : Measurable[rawPast X a q] (fun ω => (X.sample ω).1.1) :=
    (enteringDisorder_measurable hc).mono le_sup_left le_rfl
  have hstate : Measurable[rawPast X a q] (observedField X q) :=
    observedField_measurable haq le_rfl
  have hdata : Measurable[rawPast X a q] data := hold.prodMk (measurable_const.prodMk hstate)
  let kernel (z : (Couplings D.N × ℝ) × Level × Field D.N) :=
    pinRestartSpin D z.1 z.2.1 z.2.2
  have hk : Measurable kernel := (hmarked.2.1.2 D hN hρ).2.2.1
  change Measurable[rawPast X a q] (fun ω => ∑ σ : Configuration D.N,
    if E ω σ then ((kernel ∘ data) ω).real {σ} else 0)
  exact measurable_eventSum (fun σ => (hE σ).mono le_sup_left le_rfl) (hk.comp hdata)

set_option maxHeartbeats 800000 in
private theorem restartedEventProbability_measurable (hmarked : MarkedLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hc : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) {fixed : Set Level}
    (M : RetainedMesh fixed) (n : ℕ) (q : Level) :
    Measurable (X.restartedEventProbability (pinRoundedTrial D M n) rfl a q E) := by
  let G := pinRoundedTrial D M n
  have hx : Measurable (observedField X a) :=
    (observedField_measurable le_rfl le_rfl).mono (rawPast_le hc a) le_rfl
  have hG := hmarked.2.1.2 G hN hρ
  let g (ω : Ω) := (X.sample ω).1.1
  let w (ω : Ω) := (X.sample ω).1.2
  let data (ω : Ω) := (g ω, a, q, observedField X a ω, w ω)
  have hdata : Measurable data :=
    hc.1.fst.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk (hx.prodMk hc.1.fst.snd)))
  let field (z : (Couplings D.N × ℝ) × Level × Level × Field D.N × VectorBrownianSample D.N) :=
    pinRestartField G z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hf : Measurable field := hG.1
  let state (ω : Ω) := (g ω, q, (field ∘ data) ω)
  have hs : Measurable state :=
    hc.1.fst.fst.prodMk (measurable_const.prodMk (hf.comp hdata))
  let kernel (z : (Couplings D.N × ℝ) × Level × Field D.N) :=
    pinRestartSpin G z.1 z.2.1 z.2.2
  have hk : Measurable kernel := hG.2.2.1
  change Measurable (fun ω => ∑ σ : Configuration D.N,
    if E ω σ then ((kernel ∘ state) ω).real {σ} else 0)
  exact measurable_eventSum (fun σ => (hE σ).mono hc.2.2.2.1 le_rfl) (hk.comp hs)

private theorem project_mem_Icc (hc : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) (q : Level) :
    ∀ᵐ ω ∂(X.law : Measure Ω), X.project a q (X.eventIndicator E) ω ∈ Icc (0 : ℝ) 1 := by
  let μ := (X.law : Measure Ω).completion
  let : IsProbabilityMeasure μ := ⟨X.law.prop.measure_univ⟩
  have hn : (0 : NullMeasurableSpace Ω (X.law : Measure Ω) → ℝ) ≤ᵐ[μ] X.eventIndicator E :=
    .of_forall fun ω => by unfold ElapsedExperiment.eventIndicator; split <;> norm_num
  have hp : X.eventIndicator E ≤ᵐ[μ] (fun _ => (1 : ℝ)) :=
    .of_forall fun ω => by unfold ElapsedExperiment.eventIndicator; split <;> norm_num
  have h0 := condExp_nonneg (m := X.past a q) hn
  have h1 := condExp_mono (m := X.past a q) (eventIndicator_integrable hc hE)
    (integrable_const (μ := μ) (1 : ℝ)) hp
  change μ[X.eventIndicator E | X.past a q] ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | X.past a q] at h1
  rw [condExp_const (μ := μ) (past_le hc q) (1 : ℝ)] at h1
  exact h0.and h1

private theorem squaredDiff_le_one {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) : ‖(p - q) ^ 2‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := hp.1
  have h' := hp.2
  have k := hq.1
  have k' := hq.2
  exact (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)

set_option maxHeartbeats 800000 in
private theorem restartProbability_ae_eq_project (hmarked : MarkedLimitStatement)
    (hrestart : RestartInnovationRestartLimitStatement) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ha : a < 1) (hc : X.IsCompatible a) {E : Ω → Configuration D.N → Bool}
    (hE : X.Event E) {q : Level} (haq : a ≤ q) :
    restartProbability X E q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E) := by
  let fixed : Set Level := {a, q, 1}
  have hfixed : fixed.Finite := by unfold fixed; exact (finite_singleton _).insert _ |>.insert _
  have haf : a ∈ fixed := by simp [fixed]
  have hqf : q ∈ fixed := by simp [fixed]
  have h1f : 1 ∈ fixed := by simp [fixed]
  obtain ⟨M, hM⟩ := hmarked.1.1 fixed hfixed
  let P := (X.law : Measure Ω)
  let R (n : ℕ) := X.restartedEventProbability (pinRoundedTrial D M n) rfl a q E
  let p := restartProbability X E q
  let c := X.project a q (X.eventIndicator E)
  let f (n : ℕ) (ω : Ω) := (R n ω - c ω)^2
  let f₀ (ω : Ω) := (p ω - c ω)^2
  have hR : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 0) :=
    (hrestart D hN hρ Ω X a 1 ha hc).2 fixed M hM haf h1f E hE q haq false
  have hcm : AEMeasurable c P := by
    have hsm : StronglyMeasurable[X.past a q] c := stronglyMeasurable_condExp
    exact (show NullMeasurable c P from (hsm.mono (past_le hc q)).measurable).aemeasurable
  have hR_mem (n : ℕ) (ω : Ω) : R n ω ∈ Icc (0 : ℝ) 1 := by
    let G := pinRoundedTrial D M n
    let K := pinRestartSpin G (X.sample ω).1.1 q (pinRestartField G (X.sample ω).1.1
      a q (observedField (D := D) X a ω) (X.sample ω).1.2)
    have hK : IsProbabilityMeasure K := ((hmarked.2.1.2 G hN hρ).2.2.2.1 _ q _).2
    change (∑ σ : Configuration D.N, if E ω σ then K.real {σ} else 0) ∈ Icc (0 : ℝ) 1
    exact @eventSum_mem_Icc D.N K hK (E ω)
  have hp_mem (ω : Ω) : p ω ∈ Icc (0 : ℝ) 1 := by
    let K := pinRestartSpin D (X.sample ω).1.1 q (observedField X q ω)
    let : IsProbabilityMeasure K := ((hmarked.2.1.2 D hN hρ).2.2.2.1 _ q _).2
    change (∑ σ : Configuration D.N, if E ω σ then K.real {σ} else 0) ∈ Icc (0 : ℝ) 1
    exact eventSum_mem_Icc K (E ω)
  have hcb := project_mem_Icc hc hE q
  have hdom := tendsto_integral_of_dominated_convergence (μ := P) (F := f) (f := f₀) (fun _ => 1)
    (fun n => (((restartedEventProbability_measurable hmarked hN hρ hc hE M n q).aemeasurable.sub
      hcm).pow_const 2).aestronglyMeasurable) (integrable_const _)
    (fun n => hcb.mono fun ω hω => squaredDiff_le_one (hR_mem n ω) hω)
    (.of_forall fun ω => ((restartProbability_pointwise hmarked hN hρ M hM haf hqf haq E ω).sub
      tendsto_const_nhds).pow 2)
  have hfi : Integrable f₀ P := by
    have hpm := (restartProbability_measurable_raw hmarked hN hρ hc hE haq).mono
      (rawPast_le hc q) le_rfl
    exact (integrable_const (μ := P) (1 : ℝ)).mono'
      (((hpm.aemeasurable.sub hcm).pow_const 2).aestronglyMeasurable)
      (hcb.mono fun ω hω => squaredDiff_le_one (hp_mem ω) hω)
  have h0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hfi).mp
    (tendsto_nhds_unique hdom hR)
  filter_upwards [h0] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

private theorem restartProbability_martingale (hmarked : MarkedLimitStatement)
    (hrestart : RestartInnovationRestartLimitStatement) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ha : a < 1) (hc : X.IsCompatible a) {E : Ω → Configuration D.N → Bool}
    (hE : X.Event E) :
    Martingale (fun q => restartProbability X E (max a q))
      (eventFiltration hc) (X.law : Measure Ω).completion := by
  apply (project_martingale hc E).congr
  · intro q
    change StronglyMeasurable[X.past a (max a q)] (restartProbability X E (max a q))
    exact (restartProbability_measurable_raw hmarked hN hρ hc hE (le_max_left _ _)).stronglyMeasurable.mono
      (raw_le_augmented (max a q))
  · intro q
    change X.project a (max a q) (X.eventIndicator E) =ᵐ[(X.law : Measure Ω)]
      restartProbability X E (max a q)
    exact (restartProbability_ae_eq_project hmarked hrestart hN hρ ha hc hE (le_max_left _ _)).symm

private theorem restartEndpoint_continuous_of_ae {N : ℕ} (d : VectorAdditiveDriftData N) (c : ℝ)
    (g : Couplings N × ℝ) (x : Level → Field N) (hx : Continuous x) (w : VectorWienerPath N)
    (hCont : ∀ q : Level, ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ y : Field N,
      ContinuousAt (fun u : Level =>
        (vectorTimeShiftDriftData d (u : ℝ).toNNReal).drift r.toNNReal g y) q) :
    Continuous (fun q : Level => vectorNoiseRestartStatePath d c q ((g, x q), w) (1 - (q : ℝ))) := by
  let d' (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
  let Y (q : Level) (r : ℝ) := vectorNoiseStatePath (d' q) c 1 ((g, x q), w) r
  have hτ (q : Level) : 1 - (q : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr q.property.2, by linarith [q.property.1]⟩
  have hhorizon (q : Level) : ((vectorRestartHorizon q : ℝ≥0) : ℝ) = 1 - (q : ℝ) :=
    Real.coe_toNNReal _ (hτ q).1
  have he (q : Level) : vectorNoiseRestartStatePath d c q ((g, x q), w) (1 - (q : ℝ)) =
      Y q (1 - (q : ℝ)) := by
    apply vectorNoiseStatePath_horizon_eq
    · exact NNReal.coe_le_coe.mp (by simpa only [hhorizon, NNReal.coe_one] using (hτ q).2)
    · exact ⟨(hτ q).1, (hhorizon q).ge⟩
  simp_rw [he]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hqs
  have hqs' : Tendsto (fun n => (qs n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hqs
  have hY : Continuous (Y q) := continuous_vectorNoiseStatePath (d' q) c 1 _
  let f (n : ℕ) (r : ℝ) := ‖(d' (qs n)).drift r.toNNReal g (Y q r) -
    (d' q).drift r.toNNReal g (Y q r)‖
  have hfm (n : ℕ) : Measurable (f n) := by
    let data (r : ℝ) : ℝ≥0 × ((Couplings N × ℝ) × Field N) := (r.toNNReal, g, Y q r)
    have hdata : Measurable data := continuous_real_toNNReal.measurable.prodMk
      (measurable_const.prodMk hY.measurable)
    have hh (u : Level) : Measurable (fun r : ℝ => (d' u).drift r.toNNReal g (Y q r)) := by
      let evaluate (z : ℝ≥0 × ((Couplings N × ℝ) × Field N)) := (d' u).drift z.1 z.2.1 z.2.2
      have heval : Measurable evaluate := (d' u).measurable
      change Measurable (evaluate ∘ data)
      exact heval.comp hdata
    exact ((hh (qs n)).sub (hh q)).norm
  have hfb (n : ℕ) (r : ℝ) : f n r ≤ 2 * (d.bound : ℝ) := by
    have hbound (u : Level) : ((d' u).bound : ℝ) = (d.bound : ℝ) := rfl
    have h := add_le_add ((d' (qs n)).norm_le r.toNNReal g (Y q r))
      ((d' q).norm_le r.toNNReal g (Y q r))
    rw [hbound, hbound, ← two_mul] at h
    exact (norm_sub_le _ _).trans h
  have hfi (n : ℕ) : IntervalIntegrable (f n) volume 0 1 := by
    refine (intervalIntegrable_const (c := 2 * (d.bound : ℝ))).mono_fun'
      (hfm n).aestronglyMeasurable (.of_forall fun r => ?_)
    change ‖f n r‖ ≤ 2 * (d.bound : ℝ)
    rw [Real.norm_of_nonneg (show 0 ≤ f n r from norm_nonneg _)]
    exact hfb n r
  have hlim : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n => f n r) atTop (𝓝 0) := by
    filter_upwards [hCont q] with r hr
    have hr' : ContinuousAt (fun u : Level => (d' u).drift r.toNNReal g (Y q r)) q := hr (Y q r)
    simpa only [f, Function.comp_apply, sub_self, norm_zero] using
      (((hr'.tendsto.comp hqs).sub
        (tendsto_const_nhds (x := (d' q).drift r.toNNReal g (Y q r)))).norm)
  have hfLim : Tendsto (fun n => ∫ r in (0 : ℝ)..1, f n r) atTop (𝓝 0) := by
    let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (fun _ => 2 * (d.bound : ℝ)) (fun n => (hfm n).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun r => by
        rw [Real.norm_of_nonneg (show 0 ≤ f n r from norm_nonneg _)]
        exact hfb n r) hlim
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_zero] using h
  let τ (n : ℕ) := 1 - (qs n : ℝ)
  have hdist (n : ℕ) : ‖Y (qs n) (τ n) - Y q (τ n)‖ ≤
      (‖x (qs n) - x q‖ + ∫ r in (0 : ℝ)..1, f n r) * Real.exp (d.spatialLip : ℝ) := by
    have h := norm_vectorNoiseStatePath_sub_le_of_trajectory_forcing (d' (qs n)) (d' q) c 1
      g g (x (qs n)) (x q) w (f n) (hfi n) (fun _ _ => norm_nonneg _)
      (fun r _ => by simp only [f, Real.toNNReal_coe]; rfl) (τ n) (by
        simpa only [NNReal.coe_one] using hτ (qs n))
    apply h.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _))
    change (d.spatialLip : ℝ) * τ n ≤ (d.spatialLip : ℝ)
    exact mul_le_of_le_one_right d.spatialLip.coe_nonneg (hτ (qs n)).2
  have hΔ : Tendsto (fun n => Y (qs n) (τ n) - Y q (τ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm hdist
    have hxlim := (((hx.continuousAt.tendsto.comp hqs).sub
      (tendsto_const_nhds (x := x q))).norm)
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_add, zero_mul] using
      ((hxlim.add hfLim).mul (tendsto_const_nhds (x := Real.exp (d.spatialLip : ℝ))))
  have hτlim : Tendsto τ atTop (𝓝 (1 - (q : ℝ))) := tendsto_const_nhds.sub hqs'
  simpa only [Function.comp_def, sub_add_cancel, zero_add, τ] using
    (hΔ.add (hY.continuousAt.tendsto.comp hτlim))

set_option maxHeartbeats 1200000 in
private theorem restartEndpoint_continuous (D : Trial) (g : Couplings D.N × ℝ)
    (x : Level → Field D.N) (hx : Continuous x) (w : VectorWienerPath D.N) :
    Continuous (fun q : Level => vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) q ((g, x q), w) (1 - (q : ℝ))) := by
  refine restartEndpoint_continuous_of_ae _ _ g x hx w fun q => ?_
  have hbad : {r : ℝ | ¬ ContinuousAt (cdf D) ((q : ℝ) + r)}.Countable :=
    (Paper.parisiCDF_monotone D.profile.val).countable_not_continuousAt.preimage
      (fun _ _ h => add_left_cancel h)
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), ContinuousAt (cdf D) ((q : ℝ) + r) := by
    rw [ae_iff]
    exact hbad.measure_zero _
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with r hr hrIoc y
  have hr0 : 0 ≤ r := hrIoc.1.le
  let data (u : ℝ) : Paper.Overlap × VectorParameter D.N := (projIcc 0 1 zero_le_one u, g, y)
  have hdata : Continuous data := continuous_projIcc.prodMk continuous_const
  let grad (z : Paper.Overlap × VectorParameter D.N) :=
    vectorMeasureGradient D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2
  have hg : Continuous grad := continuous_vectorMeasureGradient _ _ _ (oldTimeBound D)
  have hgrad : Continuous (fun u : ℝ => vectorMeasureGradient D.profile.val D.β (oldTime D)
      (projIcc 0 1 zero_le_one u) g y) := by
    change Continuous (grad ∘ data)
    exact hg.comp hdata
  let φ (u : ℝ) := ((1 - oldTime D) * D.β ^ 2 * cdf D u) •
    vectorMeasureGradient D.profile.val D.β (oldTime D) (projIcc 0 1 zero_le_one u) g y
  have hφ : ContinuousAt φ ((q : ℝ) + r) :=
    (continuousAt_const.mul hr).smul hgrad.continuousAt
  have hn (u : Level) : (vectorTimeShiftDriftData
      (vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D))
      (u : ℝ).toNNReal).drift r.toNNReal g y = φ ((u : ℝ) + r) := by
    simp only [vectorTimeShiftDriftData, vectorMeasureDriftData, vectorMeasureDrift,
      NNReal.coe_add, Real.coe_toNNReal _ u.property.1, Real.coe_toNNReal _ hr0, φ, cdf]
  have hshift : ContinuousAt (fun u : Level => (u : ℝ) + r) q :=
    (continuous_subtype_val.add continuous_const).continuousAt
  simpa only [Function.comp_def, hn] using hφ.comp (f := fun u : Level => (u : ℝ) + r) hshift

private theorem restartProbability_continuous (E : Ω → Configuration D.N → Bool) (ω : Ω) :
    Continuous (fun q => restartProbability X E q ω) := by
  let g := (X.sample ω).1.1
  let x (q : Level) := observedField X q ω
  let b (σ : Configuration D.N) : ℝ := if E ω σ then 1 else 0
  have hx : Continuous x := (continuous_vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (X.sample ω).1).comp (continuous_real_toNNReal.comp continuous_subtype_val)
  let embed (y : Field D.N) : VectorParameter D.N := (g, y)
  let eval (z : VectorParameter D.N) := terminalMean (vectorTerminalExponent D.N D.β (oldTime D) z.1 z.2) b
  let payoff := eval ∘ embed
  have heval : Continuous eval := continuous_vectorTerminalMean_joint D.β (oldTime D) b
  have hembed : Continuous embed := continuous_const.prodMk continuous_id
  have hpayoff : Continuous payoff := heval.comp hembed
  let H (q : Level) (w : VectorWienerPath D.N) := terminalMean (vectorTerminalExponent D.N D.β
    (oldTime D) g (vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) q ((g, x q), w) (1 - (q : ℝ)))) b
  have heq (q : Level) : restartProbability X E q ω = ∫ w, H q w ∂vectorWienerMeasure D.N := by
    simp only [H]
    rw [← QuantitativeFollowup.cavityVectorEndpointSpinKernel_mean D.profile.val D.β (oldTime D)
      (oldTimeBound D) q b (g, x q)]
    let K := pinRestartSpin D g q (x q)
    let : IsProbabilityMeasure K := by
      change IsProbabilityMeasure
        (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
          (oldTimeBound D) q (g, x q))
      infer_instance
    change restartProbability X E q ω = ∫ σ, b σ ∂K
    have hbi : Integrable b K := Integrable.of_finite
    rw [integral_fintype hbi]
    unfold restartProbability
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hσ : E ω σ <;> simp [b, hσ, K, smul_eq_mul, g, x]
  simp_rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro q
  apply continuousAt_of_dominated (bound := fun _ => 1)
  · apply Eventually.of_forall
    intro u
    let data (w : VectorWienerPath D.N) : ℝ × VectorNoiseInitialData D.N :=
      (1 - (u : ℝ), (g, x u), w)
    have hdata : Measurable data := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    let run (z : ℝ × VectorNoiseInitialData D.N) := vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) u z.2 z.1
    have hrun : Measurable run := measurable_uncurry_vectorNoiseRestartStatePath _ _ u
    change AEStronglyMeasurable (payoff ∘ (run ∘ data)) (vectorWienerMeasure D.N)
    exact (hpayoff.measurable.comp (hrun.comp hdata)).aestronglyMeasurable
  · exact .of_forall fun u => .of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact terminalMean_bound _ b 1 (fun σ => by unfold b; split <;> norm_num)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro w
    let endpoint (u : Level) := vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) u ((g, x u), w) (1 - (u : ℝ))
    change ContinuousAt (payoff ∘ endpoint) q
    exact (hpayoff.comp (restartEndpoint_continuous D g x hx w)).continuousAt

private def innovationRecord (X : ElapsedExperiment D Ω) (a q : Level) (ω : Ω)
    (u : Icc a q) : Field D.N := X.innovation a u.val ω

@[instance_reducible] private def innovationPrefix (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  MeasurableSpace.comap (innovationRecord X a q) inferInstance

private theorem observedField_entry (hc : X.IsCompatible a) : Measurable[X.entry] (observedField X a) := by
  apply Measurable.mono _ hc.2.2.1 le_rfl
  apply measurable_iff_comap_le.mpr
  unfold ElapsedExperiment.entryPast observedPast
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  apply le_trans _ le_sup_right
  apply le_iSup_of_le (⟨a, le_rfl⟩ : Iic a)
  rw [MeasurableSpace.comap_comp]
  exact le_rfl

private def duration {a q : Level} (h : a ≤ q) : Level :=
  ⟨(q : ℝ) - a, sub_nonneg.mpr h, by linarith [q.property.2, a.property.1]⟩

private def stoppedNoise (X : ElapsedExperiment D Ω) {a q : Level} (h : a ≤ q)
    (ω : Ω) : VectorWienerPath D.N := fun i =>
  (vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1 i).comp
    ⟨fun t => min t (duration h), continuous_id.min continuous_const⟩

private theorem stoppedNoise_measurable {q : Level} (h : a ≤ q) :
    Measurable[innovationPrefix X a q] (stoppedNoise X h) := by
  rw [@measurable_pi_iff]
  intro i
  rw [@ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro s
  let t := min s (duration h)
  have hut : (a : ℝ) + t ≤ q := by
    have ht : (t : ℝ) ≤ q - (a : ℝ) := min_le_right s (duration h)
    linarith
  let u : Level := ⟨(a : ℝ) + t, add_nonneg a.property.1 t.property.1, hut.trans q.property.2⟩
  have hau : a ≤ u := le_add_of_nonneg_right t.property.1
  have hsum : (u : ℝ).toNNReal = (a : ℝ).toNNReal + (t : ℝ).toNNReal :=
    Real.toNNReal_add a.property.1 t.property.1
  have hrec : Measurable[innovationPrefix X a q] (innovationRecord X a q) :=
    Measurable.of_comap_le le_rfl
  have heval := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin D.N) i).measurable.comp
    ((measurable_pi_apply (⟨u, hau, hut⟩ : Icc a q)).comp hrec)
  change Measurable[innovationPrefix X a q] (fun ω => X.innovation a u ω i) at heval
  change Measurable[innovationPrefix X a q] (fun ω =>
    Paper.canonicalBrownian ((a : ℝ).toNNReal + (t : ℝ).toNNReal) ((X.sample ω).1.2 i) -
      Paper.canonicalBrownian (a : ℝ).toNNReal ((X.sample ω).1.2 i))
  simpa only [ElapsedExperiment.innovation, max_eq_right hau, hsum, PiLp.sub_apply,
    disorderVectorBrownian, vectorBrownian_apply] using heval

private theorem noise_agrees_before_stop {q : Level} (h : a ≤ q) (ω : Ω)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (duration h : ℝ)) :
    vectorContinuousNoise (stoppedNoise X h ω) t =
      vectorContinuousNoise (vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1) t := by
  have hs : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (duration h).property.2⟩
  have he : projIcc 0 1 zero_le_one t ≤ duration h := by
    rw [projIcc_of_mem zero_le_one hs]
    exact ht.2
  ext i
  simp only [vectorContinuousNoise, stoppedNoise, PiLp.toLp_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  rw [min_eq_left he, min_eq_left (show (0 : Level) ≤ duration h from (duration h).property.1)]

set_option maxHeartbeats 900000 in
private theorem observedField_measurable_innovations (hc : X.IsCompatible a) {q : Level}
    (haq : a ≤ q) :
    Measurable[X.entry ⊔ innovationPrefix X a q] (observedField X q) := by
  by_cases hqa : q ≤ a
  · obtain rfl := le_antisymm hqa haq
    exact (observedField_entry hc).sup_of_left
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let da := vectorTimeShiftDriftData d (a : ℝ).toNNReal
  let c := Real.sqrt (fieldSpeed D.β D.ρ)
  let T := (duration haq : ℝ).toNNReal
  have hT : (T : ℝ) = (duration haq : ℝ) := Real.coe_toNNReal _ (duration haq).property.1
  have hH : T ≤ vectorRestartHorizon a :=
    Real.toNNReal_mono (sub_le_sub_right q.property.2 _)
  let init (ω : Ω) := ((X.sample ω).1.1, observedField X a ω)
  let w (ω : Ω) := vectorFutureBrownianPath (a : ℝ).toNNReal (X.sample ω).1
  let state (ω : Ω) := vectorNoiseStatePath da c (vectorRestartHorizon a) (init ω, w ω)
  have he ω : observedField X q ω =
      vectorNoiseStatePath da c T (init ω, stoppedNoise X haq ω) (duration haq) := by
    rw [← restartField_eq_observed haq ω]
    rw [pinRestartField, ite_eq_right hqa]
    change state ω (duration haq) = _
    apply vectorNoiseStatePath_unique da c T _ (state ω)
      (continuous_vectorNoiseStatePath _ _ _ _)
    · intro r hr
      have hr' : r ∈ Icc (0 : ℝ) (vectorRestartHorizon a) := ⟨hr.1, hr.2.trans hH⟩
      have hnoise := noise_agrees_before_stop (X := X) haq ω (t := r) (hT ▸ hr)
      change state ω r = (init ω).2 + c • vectorContinuousNoise (stoppedNoise X haq ω) r + _
      rw [hnoise]
      exact vectorNoiseStatePath_equation da c (vectorRestartHorizon a) (init ω, w ω) r hr'
    · exact ⟨(duration haq).property.1, hT.ge⟩
  rw [funext he]
  have hinit : Measurable[X.entry ⊔ innovationPrefix X a q] init :=
    ((enteringDisorder_measurable hc).prodMk (observedField_entry hc)).sup_of_left
  exact (measurable_uncurry_vectorNoiseStatePath da c T).comp
    (measurable_const.prodMk (hinit.prodMk (stoppedNoise_measurable haq).sup_of_right))

private theorem innovationPrefix_mono {q r : Level} (hqr : q ≤ r) :
    innovationPrefix X a q ≤ innovationPrefix X a r := by
  apply measurable_iff_comap_le.mp
  rw [@measurable_pi_iff]
  intro u
  exact (measurable_pi_apply (⟨u.val, u.property.1, u.property.2.trans hqr⟩ : Icc a r)).comp
    (Measurable.of_comap_le (le_rfl (a := innovationPrefix X a r)))

private theorem rawPast_eq_innovations (hc : X.IsCompatible a) (hρ : 0 < D.ρ) (q : Level) :
    rawPast X a q = X.entry ⊔ innovationPrefix X a q := by
  apply le_antisymm
  · refine sup_le le_sup_left (iSup_le fun u => ?_)
    have hm := (observedField_measurable_innovations hc u.property.1).mono
      (sup_le_sup_left (innovationPrefix_mono u.property.2) _) le_rfl
    exact ((WithLp.measurable_ofLp 2 _).comp hm).comap_le
  · apply sup_le le_sup_left
    apply measurable_iff_comap_le.mp
    rw [@measurable_pi_iff]
    intro u
    exact (innovation_measurable_raw hc hρ u.property.1).mono (rawPast_mono u.property.2) le_rfl

private theorem innovation_measurable (hc : X.IsCompatible a) (q : Level) :
    Measurable (X.innovation a q) :=
  ((measurable_disorderVectorBrownian _).comp hc.1.fst).sub
    ((measurable_disorderVectorBrownian _).comp hc.1.fst)

private theorem innovation_continuous (ω : Ω) :
    Continuous (fun q => X.innovation a q ω) :=
  ((continuous_disorderVectorBrownian (X.sample ω).1).comp
    (continuous_real_toNNReal.comp (continuous_subtype_val.comp
      (continuous_const.max continuous_id)))).sub continuous_const

private def innovationIncrement (X : ElapsedExperiment D Ω) (a q r : Level) (ω : Ω) :
    Field D.N := X.innovation a r ω - X.innovation a q ω

private theorem indep_increment_prefix (hc : X.IsCompatible a) {q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) :
    Indep (MeasurableSpace.comap (innovationIncrement X a q r) inferInstance)
      (innovationPrefix X a q) (X.law : Measure Ω) := by
  let b (u : Level) := (u : ℝ).toNNReal
  let Δ := disorderVectorBrownianIncrement (n := D.N) (b q) (b r)
  let G (z : VectorDisorderBrownianSample D.N) (u : Icc a q) :=
    disorderVectorBrownian (b u.val) z - disorderVectorBrownian (b a) z
  have hG : Measurable[vectorBrownianFiltration D.N (b q)] G := by
    rw [@measurable_pi_iff]
    intro u
    exact (((stronglyAdapted_disorderVectorBrownian D.N (b u.val)).mono
      ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono u.property.2))).measurable).sub
      (((stronglyAdapted_disorderVectorBrownian D.N (b a)).mono
        ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono haq))).measurable)
  have hGm : Measurable G := hG.mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have hΔm : Measurable Δ := measurable_disorderVectorBrownianIncrement _ _
  have hi := indep_disorderVectorBrownianIncrement_known_tilted D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) (b q) (b r) (Real.toNNReal_mono hqr) G hG
  let z (ω : Ω) := (X.sample ω).1
  have hp : MeasurePreserving z (X.law : Measure Ω)
      (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).comp ⟨hc.1, hc.2.1⟩
  have he : innovationIncrement X a q r = Δ ∘ z := by
    funext ω
    simp only [innovationIncrement, ElapsedExperiment.innovation, max_eq_right haq,
      max_eq_right (haq.trans hqr), sub_sub_sub_cancel_right]
    rfl
  have hg : innovationRecord X a q = G ∘ z := by
    funext ω u
    simp only [innovationRecord, ElapsedExperiment.innovation, max_eq_right u.property.1]
    rfl
  change IndepFun (innovationIncrement X a q r) (innovationRecord X a q) _
  rw [he, hg, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  simp only [preimage_comp, ← preimage_inter]
  rw [hp.measure_preimage ((hΔm hs).inter (hGm ht)).nullMeasurableSet,
    hp.measure_preimage (hΔm hs).nullMeasurableSet, hp.measure_preimage (hGm ht).nullMeasurableSet]
  exact hi.measure_inter_preimage_eq_mul _ _ hs ht

private theorem indep_adjoin_entry {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B C H : MeasurableSpace Ω} (hB : B ≤ mΩ) (hC : C ≤ mΩ) (hH : H ≤ mΩ)
    (hBC : Indep B C μ) (hHB : Indep H (B ⊔ C) μ) : Indep B (H ⊔ C) μ := by
  let S : Set (Set Ω) := {u | ∃ s t, MeasurableSet[H] s ∧ MeasurableSet[C] t ∧ u = s ∩ t}
  have hS : IsPiSystem S := by
    rintro _ ⟨s,t,hs,ht,rfl⟩ _ ⟨u,v,hu,hv,rfl⟩ _
    exact ⟨s ∩ u, t ∩ v, hs.inter hu, ht.inter hv, by ac_rfl⟩
  have hgen : H ⊔ C = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · apply sup_le
      · intro s hs
        exact MeasurableSpace.measurableSet_generateFrom
          (show s ∈ S from ⟨s, univ, hs, MeasurableSet.univ, (inter_univ s).symm⟩)
      · intro t ht
        exact MeasurableSpace.measurableSet_generateFrom
          (show t ∈ S from ⟨univ, t, MeasurableSet.univ, ht, (univ_inter t).symm⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s,t,hs,ht,rfl⟩
      exact (le_sup_left (α := MeasurableSpace Ω) (b := C) _ hs).inter
        (le_sup_right (a := H) _ ht)
  apply IndepSets.indep hB (sup_le hH hC) (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hS (@MeasurableSpace.generateFrom_measurableSet Ω B).symm hgen
  rw [IndepSets_iff]
  rintro b _ hb ⟨s,t,hs,ht,rfl⟩
  have hbt := (Indep_iff _ _ _).mp hBC b t hb ht
  have hst := (Indep_iff _ _ _).mp hHB s t hs (le_sup_right (a := B) t ht)
  have hsbt := (Indep_iff _ _ _).mp hHB s (b ∩ t) hs
    ((le_sup_left (b := C) b hb).inter (le_sup_right (a := B) t ht))
  rw [inter_left_comm, hsbt, hbt, hst]
  ac_rfl

@[instance_reducible] private def innovationSpace (X : ElapsedExperiment D Ω) (a : Level) :
    MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => X.innovation a t ω) inferInstance

private theorem indep_increment_raw (hrestart : RestartInnovationRestartLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ha : a < 1) (hc : X.IsCompatible a) {q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) :
    Indep (MeasurableSpace.comap (innovationIncrement X a q r) inferInstance)
      (rawPast X a q) (X.law : Measure Ω) := by
  let path (ω : Ω) (t : Level) := X.innovation a t ω
  have hf : Measurable[innovationSpace X a] path := Measurable.of_comap_le le_rfl
  have hfm : innovationSpace X a ≤ mΩ := (Measurable.of_eval (innovation_measurable hc)).comap_le
  have hΔf : Measurable[innovationSpace X a] (innovationIncrement X a q r) :=
    ((measurable_pi_apply r).comp hf).sub ((measurable_pi_apply q).comp hf)
  have hPf : innovationPrefix X a q ≤ innovationSpace X a := by
    apply measurable_iff_comap_le.mp
    rw [@measurable_pi_iff]
    intro u
    exact (measurable_pi_apply u.val).comp hf
  rw [rawPast_eq_innovations hc hρ]
  exact indep_adjoin_entry (hΔf.comap_le.trans hfm) (hPf.trans hfm) hc.2.2.2.1
    (indep_increment_prefix hc haq hqr) (indep_of_indep_of_le_right
      (hrestart D hN hρ Ω X a 1 ha hc).1.symm (sup_le hΔf.comap_le hPf))

private theorem completeRaw_le (hc : X.IsCompatible a) (q : Level) :
    rawPast X a q ⊔ nullSpace X ≤
      NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) :=
  sup_le (fun s hs => (rawPast_le hc q s hs).nullMeasurableSet)
    (MeasurableSpace.generateFrom_le fun _ hs => NullMeasurableSet.of_null hs)

private theorem indep_increment_completeRaw (hrestart : RestartInnovationRestartLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ha : a < 1) (hc : X.IsCompatible a) {q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) :
    Indep (MeasurableSpace.comap (innovationIncrement X a q r) inferInstance)
      (rawPast X a q ⊔ nullSpace X) (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  have hle : rawPast X a q ⊔ nullSpace X ≤ eventuallyMeasurableSpace (rawPast X a q) (ae P) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun s hs =>
      ⟨∅, @MeasurableSet.empty Ω (rawPast X a q), ae_eq_empty.mpr hs⟩)
  apply (@Indep_iff (NullMeasurableSpace Ω P) _ _ _ P.completion).mpr
  intro s t hs ht
  obtain ⟨t', ht', he⟩ := hle t ht
  change P (s ∩ t) = P s * P t
  rw [measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl (ae P) s) he), measure_congr he]
  exact (Indep_iff _ _ _).1 (indep_increment_raw hrestart hN hρ ha hc haq hqr) s t' hs ht'

set_option maxHeartbeats 800000 in
private theorem past_le_completeRaw {q u : Level} (hqu : q < u) :
    X.past a q ≤ rawPast X a u ⊔ nullSpace X := by
  have hq : q ≠ 1 := (hqu.trans_le u.property.2).ne
  change (if q = 1 then rawPast X a q ⊔ nullSpace X else
    ⨅ r : {r : Level // q < r}, rawPast X a r.val ⊔ nullSpace X) ≤ _
  rw [ite_eq_right hq]
  exact iInf_le (fun r : {r : Level // q < r} => rawPast X a r.val ⊔ nullSpace X) ⟨u, hqu⟩

set_option maxHeartbeats 1100000 in
private theorem indep_increment_past (hrestart : RestartInnovationRestartLimitStatement)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ha : a < 1) (hc : X.IsCompatible a) {q r : Level}
    (haq : a ≤ q) (hqr : q ≤ r) :
    Indep (MeasurableSpace.comap (innovationIncrement X a q r) inferInstance)
      (X.past a q) (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  let μ := P.completion
  let : IsProbabilityMeasure μ := ⟨X.law.property.measure_univ⟩
  change @Indep (NullMeasurableSpace Ω P) _ _ _ μ
  let Δ (u : Level) := innovationIncrement X a u r
  have hraw (u : Level) : Measurable (Δ u) :=
    (innovation_measurable hc r).sub (innovation_measurable hc u)
  have hm (u : Level) :
      @Measurable _ _ (NullMeasurableSpace.instMeasurableSpace (μ := P)) _
        (Δ u) := fun s hs =>
    (hraw u hs).nullMeasurableSet
  rcases eq_or_lt_of_le hqr with rfl | hqr'
  · have he : innovationIncrement X a q q = fun _ => (0 : Field D.N) := by
      funext ω
      exact sub_self _
    rw [he, MeasurableSpace.comap_const]
    exact indep_bot_left _
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' hqr'
  apply Indep.symm
  apply indep_comap_of_bcf (Ω := NullMeasurableSpace Ω P) (P := μ) (Z := Δ q)
    (past_le hc q) (hm q).aemeasurable
  intro A hA f
  have htest (n : ℕ) :
      ∫ ω in A, f (Δ (u n) ω) ∂μ =
        μ.real A * ∫ ω, f (Δ (u n) ω) ∂μ := by
    have hind := indep_increment_completeRaw hrestart hN hρ ha hc
      (haq.trans (hu n).1.le) (hu n).2.le
    have hAn : MeasurableSet[rawPast X a (u n) ⊔ nullSpace X] A :=
      past_le_completeRaw (X := X) (a := a) (hu n).1 A hA
    exact Indep.setIntegral_eq_mul (Ω := NullMeasurableSpace Ω P) (P := μ) (X := Δ (u n))
      (completeRaw_le hc (u n)) hind.symm (hm (u n)).aemeasurable hAn
      f.continuous.measurable.aestronglyMeasurable
  have converge (ν : Measure (NullMeasurableSpace Ω P)) [IsFiniteMeasure ν] :
      Tendsto (fun n => ∫ ω, f (Δ (u n) ω) ∂ν) atTop
        (𝓝 (∫ ω, f (Δ q ω) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => (f.continuous.measurable.comp (hm _)).aestronglyMeasurable) (integrable_const _)
    · exact fun n => .of_forall fun ω => f.norm_coe_le_norm _
    · exact .of_forall fun ω => f.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((innovation_continuous (X := X) (a := a) ω).continuousAt.tendsto.comp hlim))
  exact tendsto_nhds_unique (converge (μ.restrict A)) <|
    (tendsto_const_nhds.mul (converge μ)).congr (fun n => (htest n).symm)

section GaussianTests

private def gaussExp (v : ℝ≥0) (x : ℝ) := Real.exp (x - (v : ℝ)/2)
private def gaussLinear (x : ℝ) := 1 + x

private theorem gauss_exp_moment (v : ℝ≥0) (c : ℝ) :
    (∫ x, Real.exp (c*x) ∂gaussianReal 0 v) = Real.exp (v*c^2/2) := by
  simpa only [mgf, zero_mul, zero_add] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) c

private theorem gauss_linear_sq (v : ℝ≥0) :
    (∫ x, (gaussLinear x)^2 ∂gaussianReal 0 v) = 1 + v := by
  let P := gaussianReal 0 v
  have hm := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
  have hs : (∫ x, x^2 ∂P) = v := by
    have h := variance_eq_integral (μ := P) (X := fun x : ℝ => x) measurable_id'.aemeasurable
    simpa [P] using h.symm
  have h (x : ℝ) : (gaussLinear x)^2 = 1 + 2*x + x^2 := by unfold gaussLinear; ring
  simp_rw [h]
  change (∫ x, 1 + 2*x + x^2 ∂P) = _
  have h₂ : Integrable (fun x : ℝ => 2*x) P :=
    (hm.integrable (by norm_num)).const_mul 2
  have h₃ : Integrable (fun x : ℝ => 1 + 2*x) P := (integrable_const (1 : ℝ)).add h₂
  rw [integral_add (g := fun x : ℝ => x^2) h₃ hm.integrable_sq, integral_add (integrable_const _) h₂, integral_const_mul,
    hs, show (∫ x, x ∂P) = 0 from integral_id_gaussianReal]
  simp [P]

private theorem gauss_exp_sq (v : ℝ≥0) :
    (∫ x, (gaussExp v x)^2 ∂gaussianReal 0 v) = Real.exp v := by
  have he (x : ℝ) : (gaussExp v x)^2 = Real.exp (2*x)*Real.exp (-v) := by
    rw [gaussExp, ←Real.exp_nat_mul, ←Real.exp_add]; congr 1; push_cast; ring
  simp_rw [he]
  rw [integral_mul_const, gauss_exp_moment, ←Real.exp_add]
  congr 1
  ring

private theorem gauss_exp_memLp (v : ℝ≥0) : MemLp (gaussExp v) 2 (gaussianReal 0 v) := by
  apply (memLp_two_iff_integrable_sq (by unfold gaussExp; fun_prop)).mpr
  have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 2).mul_const (Real.exp (-v))
  apply h.congr
  exact .of_forall fun x => by
    change Real.exp (2*x) * Real.exp (-(v:ℝ)) = Real.exp (x - (v:ℝ)/2)^2
    rw [←Real.exp_nat_mul, ←Real.exp_add]; congr 1; push_cast; ring

private theorem gauss_linear_memLp (v : ℝ≥0) : MemLp gaussLinear 2 (gaussianReal 0 v) :=
  (memLp_const (1 : ℝ)).add (memLp_id_gaussianReal' 2 (by norm_num))

private theorem gauss_exp_linear (v : ℝ≥0) :
    (∫ x, gaussExp v x * gaussLinear x ∂gaussianReal 0 v) = 1 + v := by
  let P := gaussianReal 0 v
  have hder := hasDerivAt_mgf (X := fun x : ℝ => x) (μ := P) (t := 1) (by simp [P])
  rw [mgf_fun_id_gaussianReal] at hder
  have h' : HasDerivAt (fun t : ℝ => Real.exp (0*t + (v:ℝ)*t^2/2))
      (Real.exp ((v:ℝ)/2) * v) 1 := by
    convert HasDerivAt.exp (((hasDerivAt_id (1:ℝ)).pow 2 |>.const_mul (v:ℝ)).div_const 2) using 1
    · ext; simp
    · simp
  have hdx : (∫ x, x * Real.exp x ∂P) = Real.exp ((v:ℝ)/2)*v := by
    simpa only [one_mul] using hder.unique h'
  have hm : Integrable (fun x : ℝ => x * Real.exp x) P := by
    have h₁ := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
    have h₂ : MemLp Real.exp 2 P := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      simpa only [← Real.exp_nat_mul, Nat.cast_ofNat] using
        (integrable_exp_mul_gaussianReal 2 (μ := 0) (v := v))
    exact h₁.integrable_mul h₂
  have he (x : ℝ) : gaussExp v x * gaussLinear x =
      Real.exp (-(v:ℝ)/2) * (Real.exp x + x*Real.exp x) := by
    simp only [gaussExp, gaussLinear, sub_eq_add_neg, Real.exp_add, neg_div]; ring
  have h₀ : Integrable Real.exp P := by
    simpa only [one_mul] using (integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1)
  have hmean : (∫ x, Real.exp x ∂P) = Real.exp ((v:ℝ)/2) := by
    simpa using gauss_exp_moment v 1
  simp_rw [he]
  rw [integral_const_mul, integral_add h₀ hm, hdx, hmean, ←mul_one_add, ←mul_assoc,
    ←Real.exp_add]
  rw [show -(v:ℝ)/2+(v:ℝ)/2=0 by ring, Real.exp_zero, one_mul]

private theorem gaussian_product_error (n : ℕ) (v : ℝ≥0) :
    (∫ x : Fin n → ℝ, ((∏ i, gaussExp v (x i)) - ∏ i, gaussLinear (x i))^2
      ∂Measure.pi (fun _ => gaussianReal 0 v)) = (Real.exp (v:ℝ))^n - (1 + (v:ℝ))^n := by
  let P := Measure.pi fun _ : Fin n => gaussianReal 0 v
  let e (x : Fin n → ℝ) := ∏ i, gaussExp v (x i)
  let l (x : Fin n → ℝ) := ∏ i, gaussLinear (x i)
  have product (f : ℝ → ℝ) : (∫ x : Fin n → ℝ, ∏ i, f (x i) ∂P) =
      (∫ z, f z ∂gaussianReal 0 v)^n := by
    rw [integral_fintype_prod_eq_prod]
    simp
  have hesq (x) : e x ^ 2 = ∏ i, (gaussExp v (x i))^2 := (Finset.prod_pow _ _ _).symm
  have hlsq (x) : l x ^ 2 = ∏ i, (gaussLinear (x i))^2 := (Finset.prod_pow _ _ _).symm
  have hel (x) : e x * l x = ∏ i, gaussExp v (x i)*gaussLinear (x i) :=
    Finset.prod_mul_distrib.symm
  have hi₁ : Integrable (fun x => e x ^ 2) P := by
    simp_rw [hesq]; exact Integrable.fintype_prod fun i => (gauss_exp_memLp v).integrable_sq
  have hi₂ : Integrable (fun x => l x ^ 2) P := by
    simp_rw [hlsq]; exact Integrable.fintype_prod fun i => (gauss_linear_memLp v).integrable_sq
  have hi₃ : Integrable (fun x => e x * l x) P := by
    simp_rw [hel]; exact Integrable.fintype_prod fun i => (gauss_exp_memLp v).integrable_mul (gauss_linear_memLp v)
  have hi₄ : Integrable (fun x => (e x)^2 + (l x)^2) P := hi₁.add hi₂
  change (∫ x, (e x - l x)^2 ∂P) = _
  simp_rw [show ∀ x, (e x-l x)^2=(e x)^2+(l x)^2-2*(e x*l x) by intro; ring]
  rw [integral_sub hi₄ (hi₃.const_mul 2), integral_add hi₁ hi₂, integral_const_mul]
  simp_rw [hesq, hlsq, hel]
  rw [product (fun x => (gaussExp v x)^2), product (fun x => (gaussLinear x)^2),
    product (fun x => gaussExp v x * gaussLinear x), gauss_exp_sq, gauss_linear_sq, gauss_exp_linear]
  ring

end GaussianTests

section Brownian

variable {Y : Type} [mY : MeasurableSpace Y] {μ : Measure Y} {N : ℕ}
  {F : Filtration Level mY} {W : Level → Y → Field N}

private structure BrownianOn (a : Level) (F : Filtration Level mY)
    (μ : Measure Y) (W : Level → Y → Field N) : Prop where
  adapted : StronglyAdapted F W
  increment : ∀ {q r : Level}, a ≤ q → q ≤ r →
    HasLaw (fun ω => W r ω - W q ω)
      (fieldIncrementLaw N ((r : ℝ).toNNReal - (q : ℝ).toNNReal)) μ ∧
    Indep (MeasurableSpace.comap (fun ω => W r ω - W q ω) inferInstance) (F q) μ

private theorem coord_law (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i : Fin N) :
    HasLaw (fun ω => W t ω i - W s ω i)
      (gaussianReal 0 ((t : ℝ).toNNReal - (s : ℝ).toNNReal)) μ := by
  let u := (s : ℝ).toNNReal
  let v := (t : ℝ).toNNReal
  have huv : u ≤ v := Real.toNNReal_mono hst
  have heval : Measurable (fun x : Field N => x i) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable
  have hn := hasLaw_disorderVectorBrownianIncrement (n := N) u v huv
  have hh := hasLaw_disorderVectorBrownianIncrement_coordinate u v huv i
  exact HasLaw.comp_of_hasLaw_comp heval.aemeasurable hn (hB.increment has hst).1 hh

private theorem coord_memLp (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i : Fin N) :
    MemLp (fun ω => W t ω i - W s ω i) 2 μ :=
  (coord_law hB has hst i).memLp (memLp_id_gaussianReal' 2 (by norm_num))

private theorem coord_mean (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i : Fin N) :
    (∫ ω, W t ω i - W s ω i ∂μ) = 0 :=
  (coord_law hB has hst i).integral_eq.trans integral_id_gaussianReal

private theorem coord_cross (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i j : Fin N) :
    (∫ ω, (W t ω i - W s ω i) * (W t ω j - W s ω j) ∂μ) =
      if i = j then (t : ℝ) - s else 0 := by
  let f (x : Field N) := x i * x j
  have hf : Measurable f := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).measurable
  have hn := hasLaw_disorderVectorBrownianIncrement (n := N)
    (s : ℝ).toNNReal (t : ℝ).toNNReal (Real.toNNReal_mono hst)
  have hc := integral_cross_disorderVectorBrownianIncrement_coordinates (n := N)
    (s : ℝ).toNNReal (t : ℝ).toNNReal (Real.toNNReal_mono hst) i j
  rw [Real.coe_toNNReal _ s.property.1, Real.coe_toNNReal _ t.property.1] at hc
  exact ((hB.increment has hst).1.integral_comp hf.aestronglyMeasurable).trans
    ((hn.integral_comp hf.aestronglyMeasurable).symm.trans hc)

private theorem past_mul_increment (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i : Fin N) {Z : Y → ℝ} (hZ : Measurable[F s] Z) :
    (∫ ω, Z ω * (W t ω i - W s ω i) ∂μ) = 0 := by
  let dx (ω : Y) := W t ω - W s ω
  have hm : Measurable dx := ((hB.adapted t).measurable.mono (F.le t) le_rfl).sub
    ((hB.adapted s).measurable.mono (F.le s) le_rfl)
  have hval : Measurable[MeasurableSpace.comap dx inferInstance] (fun ω => W t ω i - W s ω i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable.comp (Measurable.of_comap_le (le_rfl (a := MeasurableSpace.comap dx inferInstance)))
  have hi : IndepFun Z (fun ω => W t ω i - W s ω i) μ :=
    indep_of_indep_of_le (hB.increment has hst).2.symm hZ.comap_le hval.comap_le
  rw [hi.integral_fun_mul_eq_mul_integral (hZ.mono (F.le s) le_rfl).aestronglyMeasurable
    (hval.mono hm.comap_le le_rfl).aestronglyMeasurable, coord_mean hB has hst, mul_zero]

private theorem setIntegral_cross (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (i j : Fin N) {A : Set Y} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, (W t ω i - W s ω i) * (W t ω j - W s ω j) ∂μ) =
      μ.real A * (if i = j then (t : ℝ) - s else 0) := by
  let f (x : Field N) := x i * x j
  have hf : Measurable f := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).measurable
  have hb := hB.increment has hst
  exact (hb.2.symm.setIntegral_eq_mul (F.le s) hb.1.aemeasurable hA hf.aestronglyMeasurable).trans
    (congrArg (μ.real A * ·) (coord_cross hB has hst i j))

private def coordinateChange (W : Level → Y → Field N) (s t : Level) (i : Fin N) (ω : Y) :=
  W t ω i - W s ω i

private theorem coordinateChange_measurable (hB : BrownianOn a F μ W)
    {s t u : Level} (hsu : s ≤ u) (htu : t ≤ u) (i : Fin N) :
    Measurable[F u] (coordinateChange W s t i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable.comp ((hB.adapted t).mono (F.mono htu)).measurable).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).measurable.comp ((hB.adapted s).mono (F.mono hsu)).measurable)

private theorem cross_integrable (hB : BrownianOn a F μ W) {s t u v : Level}
    (has : a ≤ s) (hst : s ≤ t) (hau : a ≤ u) (huv : u ≤ v) (i j : Fin N) :
    Integrable (fun ω => coordinateChange W s t i ω * coordinateChange W u v j ω) μ :=
  (coord_memLp hB has hst i).integrable_mul (coord_memLp hB hau huv j)

private theorem cross_disjoint (hB : BrownianOn a F μ W)
    {s t u v : Level} (has : a ≤ s) (hst : s ≤ t) (htu : t ≤ u) (huv : u ≤ v)
    (i j : Fin N) {A : Set Y} (hA : MeasurableSet[F u] A) :
    (∫ ω in A, coordinateChange W s t i ω * coordinateChange W u v j ω ∂μ) = 0 := by
  rw [← integral_indicator (F.le u A hA)]
  refine (integral_congr_ae (.of_forall fun _ => A.indicator_mul_left _ _)).trans ?_
  exact past_mul_increment hB ((has.trans hst).trans htu) huv j
    ((coordinateChange_measurable hB (hst.trans htu) htu i).indicator hA)

omit mY in
private theorem coordinateChange_split (s t u : Level) (i : Fin N) (ω : Y) :
    coordinateChange W s u i ω = coordinateChange W s t i ω + coordinateChange W t u i ω := by
  unfold coordinateChange
  abel

private theorem cross_same_start_ordered (hB : BrownianOn a F μ W)
    {s t v : Level} (has : a ≤ s) (hst : s ≤ t) (htv : t ≤ v) (i j : Fin N)
    {A : Set Y} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, coordinateChange W s t i ω * coordinateChange W s v j ω ∂μ) =
      μ.real A * (if i = j then (t : ℝ) - s else 0) := by
  simp_rw [coordinateChange_split (W := W) s t v j, mul_add]
  rw [integral_add (cross_integrable hB has hst has hst i j).integrableOn
    (cross_integrable hB has hst (has.trans hst) htv i j).integrableOn,
    cross_disjoint hB has hst le_rfl htv i j (F.mono hst A hA), add_zero]
  exact setIntegral_cross hB has hst i j hA

private theorem cross_same_start (hB : BrownianOn a F μ W)
    {s t v : Level} (has : a ≤ s) (hst : s ≤ t) (hsv : s ≤ v) (i j : Fin N)
    {A : Set Y} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, coordinateChange W s t i ω * coordinateChange W s v j ω ∂μ) =
      μ.real A * (if i = j then (min t v : Level) - (s : ℝ) else 0) := by
  rcases le_total t v with h | h
  · rw [min_eq_left h]
    exact cross_same_start_ordered hB has hst h i j hA
  · rw [min_eq_right h]
    simpa only [mul_comm (coordinateChange W s v j _) _, eq_comm (a := j)] using
      cross_same_start_ordered hB has hsv h j i hA

private theorem elapsed_preimage {a s t : Level} (has : a ≤ s) :
    projIcc 0 1 zero_le_one ⁻¹' Ioc s t ∩ Icc (a : ℝ) ((1 : Level) : ℝ) =
      Ioc (s : ℝ) (t : ℝ) := by
  ext x
  constructor
  · rintro ⟨hx, hz⟩
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hz.1, hz.2⟩
    change s < projIcc 0 1 zero_le_one x ∧ projIcc 0 1 zero_le_one x ≤ t at hx
    rw [projIcc_of_mem zero_le_one hx01] at hx
    exact hx
  · intro hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hx.1.le, hx.2.trans t.property.2⟩
    refine ⟨?_, (show (a : ℝ) ≤ s from has).trans hx.1.le, hx01.2⟩
    change s < projIcc 0 1 zero_le_one x ∧ projIcc 0 1 zero_le_one x ≤ t
    rw [projIcc_of_mem zero_le_one hx01]
    exact hx

private theorem elapsedMeasure_Ioc {a s t : Level} (has : a ≤ s) :
    elapsedMeasure a 1 (Ioc s t) = ENNReal.ofReal ((t : ℝ) - s) := by
  unfold elapsedMeasure
  rw [Measure.map_apply continuous_projIcc.measurable measurableSet_Ioc,
    Measure.restrict_apply (continuous_projIcc.measurable measurableSet_Ioc)]
  rw [elapsed_preimage has, Real.volume_Ioc]

private instance elapsedMeasure_finite (a : Level) : IsFiniteMeasure (elapsedMeasure a 1) := by
  have : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) ((1 : Level) : ℝ))) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  unfold elapsedMeasure
  infer_instance

private theorem cross_intervals_ordered (hB : BrownianOn a F μ W)
    {s t u v : Level} (has : a ≤ s) (hst : s ≤ t) (hsu : s ≤ u) (huv : u ≤ v) (i j : Fin N)
    {A : Set Y} (hA : MeasurableSet[F u] A) :
    (∫ ω in A, coordinateChange W s t i ω * coordinateChange W u v j ω ∂μ) =
      μ.real A * (elapsedMeasure a 1).real (Ioc s t ∩ Ioc u v) * (if i = j then 1 else 0) := by
  rw [Ioc_inter_Ioc, sup_eq_right.mpr hsu]
  rcases le_total t u with h | h
  · rw [cross_disjoint hB has hst h huv i j hA, Ioc_eq_empty_of_le (inf_le_left.trans h)]
    simp
  have he := elapsedMeasure_Ioc (t := min t v) (has.trans hsu)
  have hdt : (u : ℝ) ≤ (min t v : Level) := le_min h huv
  have helapsed : (elapsedMeasure a 1).real (Ioc u (min t v)) = (min t v : Level) - (u : ℝ) := by
    rw [measureReal_def, he, ENNReal.toReal_ofReal (sub_nonneg.mpr hdt)]
  rw [helapsed]
  simp_rw [coordinateChange_split (W := W) s u t i, add_mul]
  rw [integral_add (cross_integrable hB has hsu (has.trans hsu) huv i j).integrableOn
    (cross_integrable hB (has.trans hsu) h (has.trans hsu) huv i j).integrableOn,
    cross_disjoint hB has hsu le_rfl huv i j hA, zero_add,
    cross_same_start hB (has.trans hsu) h huv i j hA]
  split <;> simp

private structure RectangleTest (N : ℕ) (a : Level) (F : Filtration Level mY) where
  s : Level
  t : Level
  starts : a ≤ s
  ordered : s ≤ t
  event : Set Y
  known : MeasurableSet[F s] event
  i : Fin N

private theorem predictable_le_product (F : Filtration Level mY) :
    F.predictable ≤ (inferInstance : MeasurableSpace (Level × Y)) := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
  · exact (measurableSet_singleton _).prod (F.le _ _ hA)
  · exact measurableSet_Ioi.prod (F.le _ _ hA)

private abbrev coefficientSpace (N : ℕ) (a : Level) (F : Filtration Level mY) (μ : Measure Y) :=
  lpMeas (Field N) ℝ F.predictable 2 ((elapsedMeasure a 1).prod μ)

private def testCoefficient [IsFiniteMeasure μ] (z : RectangleTest N a F) :
    coefficientSpace N a F μ := by
  let U := Ioc z.s z.t ×ˢ z.event
  have hp : MeasurableSet[F.predictable] U := measurableSet_predictable_Ioc_prod _ _ z.known
  let ν := (elapsedMeasure a 1).prod μ
  let e := EuclideanSpace.single z.i (1 : ℝ)
  exact ⟨indicatorConstLp 2 (predictable_le_product F U hp) (measure_ne_top ν U) e,
    mem_lpMeas_indicatorConstLp (predictable_le_product F) hp (measure_ne_top ν U)⟩

private def testGain (hB : BrownianOn a F μ W) (z : RectangleTest N a F) : Lp ℝ 2 μ :=
  ((coord_memLp hB z.starts z.ordered z.i).indicator (F.le z.s _ z.known)).toLp
    (z.event.indicator (coordinateChange W z.s z.t z.i))

private theorem testGain_inner_ordered [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    (z w : RectangleTest N a F) (hzw : z.s ≤ w.s) :
    inner ℝ (testGain hB z) (testGain hB w) =
      inner ℝ (testCoefficient (μ := μ) z) (testCoefficient (μ := μ) w) := by
  have hA : MeasurableSet[F w.s] (z.event ∩ w.event) := (F.mono hzw _ z.known).inter w.known
  have hterm : inner ℝ (testGain hB z) (testGain hB w) =
      ∫ ω in z.event ∩ w.event,
        coordinateChange W z.s z.t z.i ω * coordinateChange W w.s w.t w.i ω ∂μ := by
    rw [L2.inner_def, ← integral_indicator (F.le _ _ hA)]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (f := z.event.indicator (coordinateChange W z.s z.t z.i))
      ((coord_memLp hB z.starts z.ordered z.i).indicator (F.le _ _ z.known)),
      MemLp.coeFn_toLp (f := w.event.indicator (coordinateChange W w.s w.t w.i))
      ((coord_memLp hB w.starts w.ordered w.i).indicator (F.le _ _ w.known))] with ω hz hw
    dsimp only [testGain]
    rw [hz, hw, real_inner_comm, RCLike.inner_apply, conj_trivial]
    exact (inter_indicator_mul _ _ ω).symm
  rw [hterm, cross_intervals_ordered hB z.starts z.ordered hzw w.ordered _ _ hA]
  change _ = inner ℝ (testCoefficient (μ := μ) z).val (testCoefficient (μ := μ) w).val
  unfold testCoefficient
  rw [L2.inner_indicatorConstLp_indicatorConstLp, prod_inter_prod, measureReal_prod_prod]
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : z.i = w.i <;> simp [h, smul_eq_mul, mul_comm]

private theorem testGain_inner [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    (z w : RectangleTest N a F) :
    inner ℝ (testGain hB z) (testGain hB w) =
      inner ℝ (testCoefficient (μ := μ) z) (testCoefficient (μ := μ) w) := by
  rcases le_total z.s w.s with h | h
  · exact testGain_inner_ordered hB z w h
  · rw [real_inner_comm (testGain hB w), real_inner_comm (testCoefficient (μ := μ) w)]
    exact testGain_inner_ordered hB w z h

private abbrev testSpan {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ι → H) := (Submodule.span ℝ (range x)).topologicalClosure

private theorem gram_norm {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (x : ι → H) (y : ι → K)
    (hxy : ∀ i j, inner ℝ (y i) (y j) = inner ℝ (x i) (x j)) (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ y c‖ = ‖Finsupp.linearCombination ℝ x c‖ := by
  have h : inner ℝ (Finsupp.linearCombination ℝ y c) (Finsupp.linearCombination ℝ y c) =
      inner ℝ (Finsupp.linearCombination ℝ x c) (Finsupp.linearCombination ℝ x c) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hxy]
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h

private theorem gram_pairing_bound {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (x : ι → H) (y : ι → K)
    (hxy : ∀ i j, inner ℝ (y i) (y j) = inner ℝ (x i) (x j))
    {u : H} {v : K} (hu : u ∈ testSpan x) (hpair : ∀ i, inner ℝ u (x i) = inner ℝ v (y i)) :
    ‖u‖ ≤ ‖v‖ := by
  have hc : IsClosed {w : H | inner ℝ u w ≤ ‖v‖ * ‖w‖} :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  have h := closure_minimal (t := {w : H | inner ℝ u w ≤ ‖v‖ * ‖w‖})
    (s := (Submodule.span ℝ (range x) : Set H)) (by
      rw [← Finsupp.range_linearCombination]
      rintro _ ⟨c, rfl⟩
      change inner ℝ u (Finsupp.linearCombination ℝ x c) ≤ ‖v‖ * ‖Finsupp.linearCombination ℝ x c‖
      rw [← gram_norm x y hxy c]
      convert real_inner_le_norm v (Finsupp.linearCombination ℝ y c) using 1
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right, hpair]) hc hu
  change inner ℝ u u ≤ ‖v‖ * ‖u‖ at h
  rw [real_inner_self_eq_norm_sq, sq] at h
  rcases eq_or_lt_of_le (norm_nonneg u) with he | he
  · rw [← he]
    exact norm_nonneg v
  exact le_of_mul_le_mul_right h he

private def cutLpData {T V : Type*} [MeasurableSpace T] {ν : Measure T}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set T} (hS : MeasurableSet S) :
    {L : Lp V 2 ν →L[ℝ] Lp V 2 ν // ∀ u, ⇑(L u) =ᵐ[ν] S.indicator u} := by
  let cut (v : Lp V 2 ν) := ((Lp.memLp v).indicator hS).toLp (S.indicator v)
  have hc (v : Lp V 2 ν) : ⇑(cut v) =ᵐ[ν] S.indicator v := MemLp.coeFn_toLp _
  let L : Lp V 2 ν →ₗ[ℝ] Lp V 2 ν := {
    toFun := cut
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hc (u + v), Lp.coeFn_add u v, Lp.coeFn_add (cut u) (cut v), hc u, hc v]
        with w h₁ h₂ h₃ h₄ h₅
      change cut (u + v) w = (cut u + cut v) w
      rw [h₁, h₃, Pi.add_apply, h₄, h₅]
      by_cases hw : w ∈ S
      · simp only [indicator_of_mem hw]; exact h₂
      · simp only [indicator_of_notMem hw, zero_add]
    map_smul' := by
      intro c v
      apply Lp.ext
      filter_upwards [hc (c • v), Lp.coeFn_smul c v, Lp.coeFn_smul c (cut v), hc v] with w h₁ h₂ h₃ h₄
      change cut (c • v) w = (c • cut v) w
      rw [h₁, h₃, Pi.smul_apply, h₄]
      by_cases hw : w ∈ S <;> simp [hw, h₂] }
  refine ⟨L.mkContinuous 1 (fun v => ?_), hc⟩
  change ‖cut v‖ ≤ 1 * ‖v‖
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hc v)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_indicator_le _ hS)

private abbrev cutLp {T V : Type*} [MeasurableSpace T] {ν : Measure T}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set T} (hS : MeasurableSet S) :
    Lp V 2 ν →L[ℝ] Lp V 2 ν := (cutLpData hS).val

private theorem cutLp_ae {T V : Type*} [MeasurableSpace T] {ν : Measure T}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set T} (hS : MeasurableSet S)
    (u : Lp V 2 ν) : ⇑(cutLp hS u) =ᵐ[ν] S.indicator u := (cutLpData hS).property u

private theorem norm_cutLp_sq {T V : Type*} [MeasurableSpace T] {ν : Measure T}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set T} (hS : MeasurableSet S)
    {u : Lp V 2 ν} {f : T → V} (he : ⇑u =ᵐ[ν] f) :
    ‖cutLp hS u‖^2 = ∫ w in S, ‖f w‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [cutLp_ae hS u, he] with w h h'
  rw [real_inner_self_eq_norm_sq, h]
  by_cases hw : w ∈ S <;> simp [hw, h']

private abbrev localTest (N : ℕ) (a : Level) (F : Filtration Level mY)
    (s t : Level) (A : Set Y) := {z : RectangleTest N a F // s ≤ z.s ∧ z.t ≤ t ∧ z.event ⊆ A}

private theorem testCoefficient_ae [IsFiniteMeasure μ] (z : RectangleTest N a F) :
    ⇑(testCoefficient (μ := μ) z).val =ᵐ[(elapsedMeasure a 1).prod μ]
      (Ioc z.s z.t ×ˢ z.event).indicator (fun _ => EuclideanSpace.single z.i (1 : ℝ)) :=
  indicatorConstLp_coeFn (hs := measurableSet_Ioc.prod (F.le z.s _ z.known)) (hμs := measure_ne_top _ _)

private theorem cutCoefficient_mem [IsFiniteMeasure μ] {s t : Level} {A : Set Y}
    (hA : MeasurableSet[F s] A) {u : coefficientSpace N a F μ}
    (hu : u ∈ testSpan (testCoefficient (μ := μ))) :
    cutLp (S := Ioc s t ×ˢ A) (measurableSet_Ioc.prod (F.le s A hA)) u.val ∈
      testSpan (fun z : localTest N a F s t A => (testCoefficient (μ := μ) z.val).val) := by
  classical
  let ν := (elapsedMeasure a 1).prod μ
  let S := Ioc s t ×ˢ A
  have hS : MeasurableSet S := measurableSet_Ioc.prod (F.le s A hA)
  let L := (cutLp (ν := ν) (V := Field N) hS).comp (lpMeas _ ℝ F.predictable 2 ν).subtypeL
  let C := testSpan (fun z : localTest N a F s t A => (testCoefficient (μ := μ) z.val).val)
  change u ∈ C.comap L.toLinearMap
  apply Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hu
  rintro _ ⟨z, rfl⟩
  change cutLp hS (testCoefficient (μ := μ) z).val ∈ C
  let l := max s z.s
  let r := min t z.t
  have he : S ∩ (Ioc z.s z.t ×ˢ z.event) = Ioc l r ×ˢ (A ∩ z.event) := by
    rw [show S = Ioc s t ×ˢ A from rfl, prod_inter_prod, Ioc_inter_Ioc]
  have hae : ⇑(cutLp hS (testCoefficient (μ := μ) z).val) =ᵐ[ν]
      (Ioc l r ×ˢ (A ∩ z.event)).indicator (fun _ => EuclideanSpace.single z.i (1 : ℝ)) := by
    rw [← he, ← indicator_indicator]
    exact (cutLp_ae hS _).trans ((testCoefficient_ae z).indicator (s := S))
  by_cases hlr : l ≤ r
  · let z' : RectangleTest N a F := ⟨l, r, z.starts.trans (le_max_right _ _), hlr,
      A ∩ z.event, (F.mono (le_max_left _ _) _ hA).inter (F.mono (le_max_right _ _) _ z.known), z.i⟩
    let z'' : localTest N a F s t A := ⟨z', le_max_left _ _, min_le_left _ _, inter_subset_left⟩
    rw [show cutLp hS (testCoefficient (μ := μ) z).val = (testCoefficient (μ := μ) z').val from
      Lp.ext (hae.trans (testCoefficient_ae z').symm)]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self z''))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hlr), empty_prod, indicator_empty'] at hae
    rw [show cutLp hS (testCoefficient (μ := μ) z).val = 0 from Lp.ext (hae.trans (Lp.coeFn_zero _ _ _).symm)]
    exact C.zero_mem

private theorem gram_representative {ι H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (x : ι → H) (y : ι → K) (hxy : ∀ i j, inner ℝ (y i) (y j) = inner ℝ (x i) (x j))
    (v : K) : ∃ u : H, u ∈ testSpan x ∧ ∀ i, inner ℝ u (x i) = inner ℝ v (y i) := by
  classical
  let e := Finsupp.linearCombination ℝ x
  let g := Finsupp.linearCombination ℝ y
  have hn (c : ι →₀ ℝ) : ‖g c‖ = ‖e c‖ := gram_norm x y hxy c
  let L := (innerSL ℝ v).toLinearMap.comp g
  let R := LinearMap.range e
  let G : R →L[ℝ] ℝ := L.extendOfNorm e.rangeRestrict
  have hb : ∃ C : ℝ, ∀ c, ‖L c‖ ≤ C * ‖e.rangeRestrict c‖ := by
    refine ⟨‖v‖, fun c => ?_⟩
    change ‖inner ℝ v (g c)‖ ≤ ‖v‖ * ‖e c‖
    rw [← hn]
    exact norm_inner_le_norm _ _
  have hd : DenseRange e.rangeRestrict := e.surjective_rangeRestrict.denseRange
  obtain ⟨G', hext, _⟩ := exists_extension_norm_eq R G
  let C := testSpan x
  let : CompleteSpace C := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let v₀ := (InnerProductSpace.toDual ℝ H).symm G'
  refine ⟨C.starProjection v₀, C.starProjection_apply_mem _, fun i => ?_⟩
  rw [C.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i)))]
  change inner ℝ ((InnerProductSpace.toDual ℝ H).symm G') (x i) = _
  rw [InnerProductSpace.toDual_symm_apply]
  have h := hext (e.rangeRestrict (Finsupp.single i 1))
  rw [show G (e.rangeRestrict (Finsupp.single i 1)) = L (Finsupp.single i 1) from
    LinearMap.extendOfNorm_eq hd hb _] at h
  change G' (e (Finsupp.single i 1)) = L (Finsupp.single i 1) at h
  simpa only [L, LinearMap.comp_apply, e, g,
    Finsupp.linearCombination_single, one_smul, ContinuousLinearMap.coe_coe, innerSL_apply_apply] using h

private theorem inner_gain_eq [IsFiniteMeasure μ] (hB : BrownianOn a F μ W) (z : RectangleTest N a F)
    {h : Lp ℝ 2 μ} {H : Y → ℝ} (hh : ⇑h =ᵐ[μ] H) :
    inner ℝ h (testGain hB z) = ∫ ω in z.event, H ω * coordinateChange W z.s z.t z.i ω ∂μ := by
  rw [L2.inner_def, ← integral_indicator (F.le z.s _ z.known)]
  apply integral_congr_ae
  have hg : (testGain hB z : Y → ℝ) =ᵐ[μ] z.event.indicator (coordinateChange W z.s z.t z.i) :=
    MemLp.coeFn_toLp _
  filter_upwards [hh, hg] with ω hv hw
  rw [hv, hw, real_inner_comm, RCLike.inner_apply, conj_trivial]
  exact (z.event.indicator_mul_right (i := ω) H (coordinateChange W z.s z.t z.i)).symm

private def TestedCoefficient [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    (H : Lp ℝ 2 μ) (ζ : Level → Y → Field N) : Prop :=
  ∃ u : coefficientSpace N a F μ, u ∈ testSpan (testCoefficient (μ := μ)) ∧
    ⇑u.val =ᵐ[(elapsedMeasure a 1).prod μ] Function.uncurry ζ ∧
    ∀ z, inner ℝ u (testCoefficient (μ := μ) z) = inner ℝ H (testGain hB z)

private theorem predictable_pairings [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    {H : Y → ℝ} (hH : MemLp H 2 μ) :
    ∃ ζ : Level → Y → Field N, IsStronglyPredictable F ζ ∧
      MemLp (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod μ) ∧
      TestedCoefficient hB (hH.toLp H) ζ ∧
      ∀ (s t : Level), a ≤ s → s ≤ t → ∀ A : Set Y, MeasurableSet[F s] A →
        ∀ i : Fin N, (∫ x in Ioc s t ×ˢ A, ζ x.1 x.2 i ∂(elapsedMeasure a 1).prod μ) =
          ∫ ω in A, H ω * (W t ω i - W s ω i) ∂μ := by
  let ν := (elapsedMeasure a 1).prod μ
  let : Fact (F.predictable ≤ (inferInstance : MeasurableSpace (Level × Y))) :=
    ⟨predictable_le_product F⟩
  obtain ⟨u, hspan, hu⟩ := gram_representative (testCoefficient (μ := μ))
    (testGain hB) (testGain_inner hB) (hH.toLp H)
  let hu' := lpMeas.aestronglyMeasurable u
  let f := hu'.mk (u.val : Level × Y → Field N)
  have he : (u.val : Level × Y → Field N) =ᵐ[ν] f := hu'.ae_eq_mk
  refine ⟨Function.curry f, hu'.stronglyMeasurable_mk, (Lp.memLp u.val).ae_eq he, ⟨u, hspan, he, hu⟩, ?_⟩
  intro s t has hst A hA i
  let z : RectangleTest N a F := ⟨s, t, has, hst, A, hA, i⟩
  have hU : MeasurableSet (Ioc s t ×ˢ A) := measurableSet_Ioc.prod (F.le s _ hA)
  have hleft : inner ℝ u (testCoefficient (μ := μ) z) =
      ∫ x in Ioc s t ×ˢ A, f x i ∂ν := by
    rw [real_inner_comm]
    change inner ℝ (indicatorConstLp 2 hU (measure_ne_top ν _) (EuclideanSpace.single i (1 : ℝ))) u.val = _
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    apply setIntegral_congr_ae hU
    filter_upwards [he] with x hx _
    simp [hx, EuclideanSpace.inner_single_left]
  exact hleft.symm.trans ((hu z).trans (inner_gain_eq hB z hH.coeFn_toLp))

private def elapsedIntegral (a s t : Level) (g : Level → Y → ℝ) (ω : Y) : ℝ :=
  ∫ r in Ioc s t, g r ω ∂elapsedMeasure a 1

private theorem elapsedIntegral_eq_interval {s t : Level} (has : a ≤ s) (hst : s ≤ t)
    {g : Level → Y → ℝ} (hg : IsStronglyPredictable F g) (ω : Y) :
    elapsedIntegral a s t g ω = ∫ r in (s : ℝ)..(t : ℝ), g (projIcc 0 1 zero_le_one r) ω := by
  have hm : StronglyMeasurable (Function.uncurry g) := hg.mono (predictable_le_product F)
  have hs : StronglyMeasurable (fun r => g r ω) :=
    hm.comp_measurable (measurable_id.prodMk measurable_const)
  unfold elapsedIntegral elapsedMeasure
  rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst),
    setIntegral_map measurableSet_Ioc hs.aestronglyMeasurable continuous_projIcc.measurable.aemeasurable,
    Measure.restrict_restrict (continuous_projIcc.measurable measurableSet_Ioc), elapsed_preimage has]

private theorem elapsedIntegral_known {g : Level → Y → ℝ} (hg : IsStronglyPredictable F g)
    (s t : Level) : StronglyMeasurable[F t] (elapsedIntegral a s t g) := by
  let c (u : Level) : Iic t := ⟨min u t, min_le_right _ _⟩
  have hc : Measurable c := (measurable_id.min measurable_const).subtype_mk
  let clip (x : Level × Y) : Iic t × Y := (c x.1, x.2)
  have hm : @Measurable _ _ ((inferInstance : MeasurableSpace Level).prod (F t))
      (Subtype.instMeasurableSpace.prod (F t)) clip :=
    (hc.comp measurable_fst).prodMk measurable_snd
  have known : StronglyMeasurable[F t] (fun ω : Y =>
      ∫ r in Ioc s t, g (min r t) ω ∂elapsedMeasure a 1) := by
    let : MeasurableSpace Y := F t
    exact ((hg.isStronglyProgressive t).comp_measurable hm).integral_prod_left'
  convert known using 1
  funext ω
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by rw [min_eq_left hr.2]

private theorem elapsedIntegral_integrable [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ)) (s t : Level) :
    Integrable (elapsedIntegral a s t g) μ := by
  have hi : Integrable (Function.uncurry g) (((elapsedMeasure a 1).restrict (Ioc s t)).prod μ) :=
    hint.mono_measure (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  exact hi.integral_prod_right

private theorem elapsedIntegral_rectangle [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ)) (s t : Level) (A : Set Y) :
    (∫ ω in A, elapsedIntegral a s t g ω ∂μ) =
      ∫ x in Ioc s t ×ˢ A, g x.1 x.2 ∂(elapsedMeasure a 1).prod μ := by
  have h := hint.swap.integrableOn (s := A ×ˢ Ioc s t)
  rw [← setIntegral_prod_swap]
  exact (setIntegral_prod _ h).symm

private theorem elapsedIntegral_add [IsFiniteMeasure μ] {g : Level → Y → ℝ}
    (hint : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ))
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) :
    elapsedIntegral a a t g =ᵐ[μ] elapsedIntegral a a s g + elapsedIntegral a s t g := by
  filter_upwards [hint.prod_left_ae] with ω hω
  change Integrable (fun r => g r ω) (elapsedMeasure a 1) at hω
  change (∫ r in Ioc a t, g r ω ∂_) = _ + _
  rw [← Ioc_union_Ioc_eq_Ioc has hst,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hω.integrableOn hω.integrableOn]
  rfl

private theorem martingale_of_integral_tests [IsFiniteMeasure μ] {p : Level → Y → ℝ}
    (ha : StronglyAdapted F p) (hi : ∀ q, Integrable (p q) μ)
    (ht : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
      (∫ ω in A, p s ω ∂μ) = ∫ ω in A, p t ω ∂μ) : Martingale p F μ := by
  refine ⟨ha, fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ht s t hst A hA)
    (ha s).aestronglyMeasurable).symm

private theorem terminal_pairing [IsFiniteMeasure μ] {p : Level → Y → ℝ} (hp : Martingale p F μ)
    {v : Y → ℝ} (q : Level) (hv : StronglyMeasurable[F q] v)
    (hiv : Integrable (p 1 * v) μ) {A : Set Y} (hA : MeasurableSet[F q] A) :
    (∫ ω in A, p q ω * v ω ∂μ) = ∫ ω in A, p 1 ω * v ω ∂μ := by
  have he := (condExp_mul_of_stronglyMeasurable_right hv hiv (hp.integrable 1)).trans
    ((hp.condExp_ae_eq (show q ≤ 1 from q.property.2)).mul (.refl _ v))
  exact (setIntegral_congr_ae (F.le q A hA) (he.symm.mono fun _ hx _ => hx)).trans
    (setIntegral_condExp (F.le q) hiv hA)

private def localChange {p : Level → Y → ℝ} (hp2 : ∀ q, MemLp (p q) 2 μ)
    (s t : Level) {A : Set Y} (hA : MeasurableSet A) : Lp ℝ 2 μ :=
  cutLp hA (((hp2 t).sub (hp2 s)).toLp (p t - p s))

private theorem energy_le_variance [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    {p : Level → Y → ℝ} (hp : Martingale p F μ) (hp2 : ∀ t, MemLp (p t) 2 μ)
    {ζ : Level → Y → Field N} (hζ : TestedCoefficient hB ((hp2 1).toLp (p 1)) ζ)
    {s t : Level} {A : Set Y} (hA : MeasurableSet[F s] A) :
    let V := ∫ ω in A, (p t ω - p s ω)^2 ∂μ
    let e := ∫ x in Ioc s t ×ˢ A, ‖ζ x.1 x.2‖^2 ∂(elapsedMeasure a 1).prod μ
    e ≤ V ∧ (localChange hp2 s t (F.le s A hA) ∈
      testSpan (fun z : localTest N a F s t A => testGain hB z.val) → e = V) := by
  obtain ⟨u, hus, hue, hup⟩ := hζ
  let S := Ioc s t ×ˢ A
  have hS : MeasurableSet S := measurableSet_Ioc.prod (F.le s A hA)
  let U := cutLp hS u.val
  let H := localChange hp2 s t (F.le s A hA)
  let x (z : localTest N a F s t A) := (testCoefficient (μ := μ) z.val).val
  let y (z : localTest N a F s t A) := testGain hB z.val
  have hxy (i j : localTest N a F s t A) : inner ℝ (y i) (y j) = inner ℝ (x i) (x j) :=
    testGain_inner hB _ _
  have hU : U ∈ testSpan x := cutCoefficient_mem hA hus
  have hd : ⇑(((hp2 t).sub (hp2 s)).toLp (p t - p s)) =ᵐ[μ] p t - p s := MemLp.coeFn_toLp _
  have heH : ⇑H =ᵐ[μ] A.indicator (p t - p s) :=
    (cutLp_ae (F.le s A hA) _).trans (hd.indicator (s := A))
  have hpairs (k : localTest N a F s t A) : inner ℝ U (x k) = inner ℝ H (y k) := by
    let z := k.val
    have hs : s ≤ z.s := k.property.1
    have ht : z.t ≤ t := k.property.2.1
    have hsub : z.event ⊆ A := k.property.2.2
    have hi := coord_memLp hB z.starts z.ordered z.i
    let d := coordinateChange W z.s z.t z.i
    have hcut : inner ℝ U (x k) = inner ℝ u (testCoefficient (μ := μ) z) := by
      change inner ℝ (cutLp hS u.val) (testCoefficient (μ := μ) z).val =
        inner ℝ u.val (testCoefficient (μ := μ) z).val
      rw [real_inner_comm _ (cutLp hS u.val), real_inner_comm _ u.val]
      unfold testCoefficient
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, L2.inner_indicatorConstLp_eq_setIntegral_inner]
      apply setIntegral_congr_ae (measurableSet_Ioc.prod (F.le _ _ z.known))
      filter_upwards [cutLp_ae hS u.val] with w he hw
      have hwS : w ∈ S := ⟨⟨lt_of_le_of_lt hs hw.1.1, hw.1.2.trans ht⟩, hsub hw.2⟩
      rw [he, indicator_of_mem hwS]
    rw [hcut, hup z, inner_gain_eq hB z (hp2 1).coeFn_toLp]
    change _ = inner ℝ H (testGain hB z)
    rw [inner_gain_eq hB z heH]
    have hstart : (∫ ω in z.event, p s ω * d ω ∂μ) = 0 := by
      rw [← integral_indicator (F.le z.s _ z.known)]
      refine (integral_congr_ae (.of_forall fun _ => z.event.indicator_mul_left _ _)).trans ?_
      exact past_mul_increment hB z.starts z.ordered z.i
        (((hp.stronglyMeasurable s).mono (F.mono hs)).measurable.indicator z.known)
    have hterminal := terminal_pairing hp t
      (coordinateChange_measurable hB (z.ordered.trans ht) ht z.i).stronglyMeasurable
      ((hp2 1).integrable_mul hi) (F.mono (z.ordered.trans ht) _ z.known)
    rw [← hterminal]
    symm
    calc
      _ = ∫ ω in z.event, p t ω * d ω - p s ω * d ω ∂μ := by
        apply setIntegral_congr_fun (F.le _ _ z.known)
        intro ω hω
        change A.indicator (p t - p s) ω * d ω = p t ω * d ω - p s ω * d ω
        rw [indicator_of_mem (hsub hω), Pi.sub_apply, sub_mul]
      _ = _ := by
        rw [integral_sub (f := fun ω => p t ω * d ω) (g := fun ω => p s ω * d ω)
          ((hp2 t).integrable_mul hi).integrableOn ((hp2 s).integrable_mul hi).integrableOn,
          hstart, sub_zero]
  have hnU := norm_cutLp_sq hS hue
  have hnH := norm_cutLp_sq (F.le s A hA) hd
  change ‖U‖^2 = ∫ w in S, ‖ζ w.1 w.2‖^2 ∂_ at hnU
  change ‖H‖^2 = ∫ ω in A, ‖p t ω - p s ω‖^2 ∂μ at hnH
  simp only [Real.norm_eq_abs, sq_abs] at hnH
  change (∫ w in S, ‖ζ w.1 w.2‖^2 ∂_) ≤ _ ∧ _
  rw [← hnU, ← hnH]
  have h1 := gram_pairing_bound x y hxy hU hpairs
  refine ⟨pow_le_pow_left₀ (norm_nonneg U) h1 2, fun hh => ?_⟩
  exact congrArg (fun v : ℝ => v^2) (le_antisymm h1
    (gram_pairing_bound y x (fun i j => (hxy i j).symm) hh (fun i => (hpairs i).symm)))

private theorem cross_martingales [IsFiniteMeasure μ] (hB : BrownianOn a F μ W)
    (hF : ∀ q, F (max a q) = F q) (hW : ∀ ω, W a ω = 0)
    {p : Level → Y → ℝ} (hp : Martingale p F μ) (hp2 : ∀ t, MemLp (p t) 2 μ) :
    ∃ ζ : Level → Y → Field N, IsStronglyPredictable F ζ ∧
      MemLp (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod μ) ∧
      TestedCoefficient hB ((hp2 1).toLp (p 1)) ζ ∧
      ∀ i : Fin N, Martingale (fun q ω => p (max a q) ω * W (max a q) ω i -
        ∫ r in (a : ℝ)..(max a q : Level), ζ (projIcc 0 1 zero_le_one r) ω i) F μ := by
  obtain ⟨ζ, hz, hz2, htested, hpair⟩ := predictable_pairings hB (hp2 1)
  refine ⟨ζ, hz, hz2, htested, fun i => ?_⟩
  let g (r : Level) (ω : Y) := ζ r ω i
  let B (t : Level) (ω : Y) := W t ω i
  let π := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i
  have hg : IsStronglyPredictable F g := π.continuous.comp_stronglyMeasurable hz
  have hgi : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ) :=
    (π.comp_memLp' hz2).integrable (by norm_num)
  have hBsm (t : Level) : StronglyMeasurable[F t] (B t) :=
    π.continuous.comp_stronglyMeasurable (hB.adapted t)
  have hB2 (t : Level) (hat : a ≤ t) : MemLp (B t) 2 μ := by
    apply (coord_memLp hB (le_refl a) hat i).ae_eq
    exact .of_forall fun ω => by change W t ω i - W a ω i = W t ω i; simp [hW]
  let C (t : Level) := elapsedIntegral a a t g
  have hC (t : Level) : Integrable (C t) μ := elapsedIntegral_integrable hgi a t
  let Z (t : Level) := p t * B t - C t
  have hZ (t : Level) (hat : a ≤ t) : Integrable (Z t) μ :=
    ((hp2 t).integrable_mul (hB2 t hat)).sub (hC t)
  have htest {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Y}
      (hA : MeasurableSet[F s] A) : (∫ ω in A, Z s ω ∂μ) = ∫ ω in A, Z t ω ∂μ := by
    let Δ := elapsedIntegral a s t g
    have hΔ : Integrable Δ μ := elapsedIntegral_integrable hgi s t
    have hΔeq := (elapsedIntegral_rectangle hgi s t A).trans (hpair s t has hst A hA i)
    have ht (u : Level) (hau : a ≤ u) : Integrable (p 1 * B u) μ :=
      (hp2 1).integrable_mul (hB2 u hau)
    have hCa : (∫ ω in A, C t ω ∂μ) = (∫ ω in A, C s ω ∂μ) + ∫ ω in A, Δ ω ∂μ := by
      exact (integral_congr_ae (ae_restrict_of_ae (elapsedIntegral_add hgi has hst))).trans
        (integral_add (hC s).integrableOn hΔ.integrableOn)
    have hprod : (∫ ω in A, p t ω * B t ω ∂μ) - (∫ ω in A, p s ω * B s ω ∂μ) =
        ∫ ω in A, Δ ω ∂μ := by
      rw [terminal_pairing hp t (hBsm t) (ht t (has.trans hst)) (F.mono hst A hA),
        terminal_pairing hp s (hBsm s) (ht s has) hA, ← integral_sub (f := fun ω => p 1 ω * B t ω) (g := fun ω => p 1 ω * B s ω)
          (ht t (has.trans hst)).integrableOn (ht s has).integrableOn]
      change _ = ∫ ω in A, elapsedIntegral a s t g ω ∂μ
      rw [hΔeq]
      exact integral_congr_ae (.of_forall fun ω => (mul_sub _ _ _).symm)
    change (∫ ω in A, p s ω * B s ω - C s ω ∂μ) = ∫ ω in A, p t ω * B t ω - C t ω ∂μ
    rw [integral_sub (f := fun ω => p s ω * B s ω) ((hp2 s).integrable_mul (hB2 s has)).integrableOn (hC s).integrableOn,
      integral_sub (f := fun ω => p t ω * B t ω) ((hp2 t).integrable_mul (hB2 t (has.trans hst))).integrableOn (hC t).integrableOn, hCa]
    linarith
  have hm : Martingale (fun q => Z (max a q)) F μ := by
    apply martingale_of_integral_tests
    · intro q
      rw [← hF q]
      exact ((hp.stronglyMeasurable _).mul (hBsm _)).sub (elapsedIntegral_known hg a _)
    · exact fun q => hZ _ (le_max_left _ _)
    · intro s t hst A hA
      exact htest (le_max_left _ _) (max_le_max_left a hst) (hF s ▸ hA)
  convert hm using 1
  funext q ω
  exact congrArg (p (max a q) ω * B (max a q) ω - ·)
    (elapsedIntegral_eq_interval (le_refl a) (le_max_left a q) hg ω).symm

private theorem martingale_of_equal_endpoint_means [IsFiniteMeasure μ]
    {Z : Level → Y → ℝ} (h : Submartingale Z F μ)
    (he : (∫ ω, Z 1 ω ∂μ) = ∫ ω, Z 0 ω ∂μ) : Martingale Z F μ := by
  have monoMean {s t : Level} (hst : s ≤ t) :
      (∫ ω, Z s ω ∂μ) ≤ ∫ ω, Z t ω ∂μ := by
    simpa only [setIntegral_univ] using h.setIntegral_le hst (s := univ) MeasurableSet.univ
  refine ⟨h.stronglyAdapted, fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  apply (integral_eq_iff_of_ae_le (h.integrable _) integrable_condExp (h.ae_le_condExp hst)).mp
  rw [integral_condExp (F.le s)]
  exact le_antisymm (monoMean hst) ((monoMean (show t ≤ 1 from t.property.2)).trans
    (he.le.trans (monoMean (show (0 : Level) ≤ s from s.property.1))))

private theorem square_compensation [IsFiniteMeasure μ]
    (hF : ∀ q, F (max a q) = F q) {p : Level → Y → ℝ} (hp : Martingale p F μ)
    (hp2 : ∀ q, MemLp (p q) 2 μ) {ζ : Level → Y → Field N} (hz : IsStronglyPredictable F ζ)
    (hz2 : MemLp (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod μ))
    (hvar : ∀ (s t : Level), a ≤ s → s ≤ t → ∀ A : Set Y, MeasurableSet[F s] A →
      (∫ x in Ioc s t ×ˢ A, ‖ζ x.1 x.2‖^2 ∂(elapsedMeasure a 1).prod μ) ≤
        ∫ ω in A, (p t ω - p s ω)^2 ∂μ) :
    let Q (q : Level) (ω : Y) := (p (max a q) ω)^2 -
      ∫ r in (a : ℝ)..(max a q : Level), ‖ζ (projIcc 0 1 zero_le_one r) ω‖^2
    Submartingale Q F μ ∧
      ((∫ ω, (p 1 ω - p a ω)^2 ∂μ) =
        ∫ x in Ioc a 1 ×ˢ (univ : Set Y), ‖ζ x.1 x.2‖^2 ∂(elapsedMeasure a 1).prod μ →
        Martingale Q F μ) := by
  let g (r : Level) (ω : Y) := ‖ζ r ω‖^2
  have hg : IsStronglyPredictable F g := hz.norm.pow _
  have hi : Integrable (Function.uncurry g) ((elapsedMeasure a 1).prod μ) := hz2.norm.integrable_sq
  let C (t : Level) := elapsedIntegral a a t g
  have hC (t : Level) : Integrable (C t) μ := elapsedIntegral_integrable hi a t
  let Z (q : Level) (ω : Y) := (p q ω)^2 - C q ω
  have htest {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Y}
      (hA : MeasurableSet[F s] A) :
      (∫ ω in A, Z t ω ∂μ) - (∫ ω in A, Z s ω ∂μ) =
        (∫ ω in A, (p t ω - p s ω)^2 ∂μ) -
          ∫ x in Ioc s t ×ˢ A, ‖ζ x.1 x.2‖^2 ∂(elapsedMeasure a 1).prod μ := by
    have hsq : (∫ ω in A, (p t ω - p s ω)^2 ∂μ) =
        (∫ ω in A, (p t ω)^2 ∂μ) - ∫ ω in A, (p s ω)^2 ∂μ := by
      have ht := (hp2 t).integrable_mul (hp2 s)
      have hes := hp.condExp_ae_eq hst
      have hem := (condExp_mul_of_stronglyMeasurable_right (hp.stronglyMeasurable s) ht
        (hp.integrable t)).trans (hes.mul (.refl _ (p s)))
      have hts : (∫ ω in A, p t ω * p s ω ∂μ) = ∫ ω in A, (p s ω)^2 ∂μ := by
        calc
          _ = ∫ ω in A, (p t * p s) ω ∂μ := rfl
          _ = ∫ ω in A, (condExp (F s) μ (p t * p s)) ω ∂μ := (setIntegral_condExp (F.le s) ht hA).symm
          _ = _ := integral_congr_ae (ae_restrict_of_ae (hem.mono fun ω h =>
            h.trans (sq (p s ω)).symm))
      have he (ω : Y) : (p t ω - p s ω)^2 =
          (p t ω)^2 + (p s ω)^2 - 2 * (p t ω * p s ω) := by ring
      have hsum : Integrable (fun ω => (p t ω)^2 + (p s ω)^2) μ :=
        (hp2 t).integrable_sq.add (hp2 s).integrable_sq
      simp_rw [he]
      rw [integral_sub hsum.integrableOn
          (Integrable.const_mul (f := fun ω => p t ω * p s ω) ht 2).integrableOn,
        integral_add (hp2 t).integrable_sq.integrableOn (hp2 s).integrable_sq.integrableOn,
        integral_const_mul, hts]
      ring
    have hca := (integral_congr_ae (ae_restrict_of_ae (s := A) (elapsedIntegral_add hi has hst))).trans
      (integral_add (hC s).integrableOn (elapsedIntegral_integrable hi s t).integrableOn)
    have hrect := elapsedIntegral_rectangle hi s t A
    dsimp only [Z]
    rw [hsq]
    rw [integral_sub (hp2 s).integrable_sq.integrableOn (hC s).integrableOn,
      integral_sub (hp2 t).integrable_sq.integrableOn (hC t).integrableOn]
    change (∫ ω in A, C t ω ∂μ) = (∫ ω in A, C s ω ∂μ) + ∫ ω in A, elapsedIntegral a s t g ω ∂μ at hca
    change (∫ ω in A, elapsedIntegral a s t g ω ∂μ) = ∫ x in Ioc s t ×ˢ A, ‖ζ x.1 x.2‖^2 ∂_ at hrect
    linarith
  have hm : Submartingale (fun q => Z (max a q)) F μ := by
    apply submartingale_of_setIntegral_le
    · intro q
      rw [← hF q]
      exact ((hp.stronglyMeasurable _).pow 2).sub (elapsedIntegral_known hg a _)
    · exact fun q => (hp2 _).integrable_sq.sub (hC _)
    · intro s t hst A hA
      apply sub_nonneg.mp
      rw [htest (le_max_left a s) (max_le_max_left a hst) (hF s ▸ hA)]
      exact sub_nonneg.mpr (hvar _ _ (le_max_left _ _) (max_le_max_left _ hst) A (hF s ▸ hA))
  have heq : (fun q ω => (p (max a q) ω)^2 -
      ∫ r in (a : ℝ)..(max a q : Level), ‖ζ (projIcc 0 1 zero_le_one r) ω‖^2) =
      (fun q => Z (max a q)) := by
    funext q ω
    exact congrArg ((p (max a q) ω)^2 - ·)
      (elapsedIntegral_eq_interval (le_refl a) (le_max_left a q) hg ω).symm
  dsimp only
  rw [heq]
  refine ⟨hm, fun he => martingale_of_equal_endpoint_means hm ?_⟩
  have h := htest (le_refl a) (show a ≤ 1 from a.property.2) (A := univ) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [max_eq_right (show a ≤ 1 from a.property.2), max_eq_left (show (0 : Level) ≤ a from a.property.1)]
  linarith

private theorem field_projection_law (L : StrongDual ℝ (Field N)) (v : ℝ≥0) :
    HasLaw L (gaussianReal 0 (v * ‖L‖₊^2)) (fieldIncrementLaw N v) := by
  refine ⟨L.measurable.aemeasurable, ?_⟩
  unfold fieldIncrementLaw
  rw [Measure.map_map L.measurable (by fun_prop)]
  have he : L ∘ (fun z : Field N => Real.sqrt (v : ℝ) • z) =
      (Real.sqrt (v : ℝ) * ·) ∘ L := by ext x; simp
  rw [he, ←Measure.map_map (by fun_prop) L.measurable,
    show fieldGaussian N = stdGaussian (Field N) from map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [Real.sq_sqrt v.coe_nonneg, Real.coe_toNNReal _ (sq_nonneg _)]

private def gridProjection {m : ℕ} (T : Fin (m+1) → Level) (L : StrongDual ℝ (Field N))
    (W : Level → Y → Field N) (i : Fin m) (ω : Y) :=
  L (W (T i.succ) ω - W (T i.castSucc) ω)

private theorem indep_gridProjection [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {m : ℕ} {T : Fin (m+1) → Level} (hT : Monotone T) (haT : a ≤ T 0)
    (L : StrongDual ℝ (Field N)) : iIndepFun (gridProjection T L W) μ := by
  classical
  apply (iIndepFun_iff _ _ _).mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert i S hi ih =>
    intro A hm
    have hin : i ∉ S := fun hi' => (hi i hi').false
    have hb := (hB.increment (haT.trans (hT (Fin.zero_le i.castSucc)))
      (hT (Fin.castSucc_le_succ i))).2
    have hi' : Indep (MeasurableSpace.comap (gridProjection T L W i) inferInstance) (F (T i.castSucc)) μ :=
      indep_of_indep_of_le_left hb (L.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
    have hAs : MeasurableSet[F (T i.castSucc)] (⋂ j ∈ S, A j) := by
      apply S.measurableSet_biInter
      intro j hj
      have ht : T j.succ ≤ T i.castSucc := hT (show j.succ ≤ i.castSucc from hi j hj)
      have hmj : Measurable[F (T i.castSucc)] (gridProjection T L W j) := L.measurable.comp
        (((hB.adapted _).mono (F.mono ht)).sub
          ((hB.adapted _).mono (F.mono ((hT (Fin.castSucc_le_succ j)).trans ht)))).measurable
      exact hmj.comap_le _ (hm _ (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hin, ← ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))]
    exact (Indep_iff _ _ _).1 hi' _ _ (hm i (Finset.mem_insert_self ..)) hAs

private def totalVariance (s t : Level) (L : StrongDual ℝ (Field N)) : ℝ≥0 :=
  ((t : ℝ).toNNReal - (s : ℝ).toNNReal) * ‖L‖₊^2

private theorem totalVariance_real {s t : Level} (hst : s ≤ t) (L : StrongDual ℝ (Field N)) :
    (totalVariance s t L : ℝ) = ((t : ℝ) - s) * ‖L‖^2 := by
  simp [totalVariance, NNReal.coe_sub (Real.toNNReal_mono (show (s : ℝ) ≤ t from hst)),
    Real.coe_toNNReal _ t.property.1, Real.coe_toNNReal _ s.property.1]

private theorem projection_uniform_law [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N)) (n : ℕ) :
    let grid := vectorUniformOverlapGrid s t hst n
    HasLaw (fun ω i => gridProjection grid L W i ω)
      (Measure.pi (fun _ : Fin (n + 1) => gaussianReal 0 (totalVariance s t L / (n+1)))) μ := by
  let T := vectorUniformOverlapGrid s t hst n
  have hT := monotone_vectorUniformOverlapGrid s t hst n
  have h0 : a ≤ T 0 := by simpa [T] using has
  apply (indep_gridProjection hB hT h0 L).hasLaw_pi
  intro i
  have hi : T i.castSucc ≤ T i.succ := hT (Fin.castSucc_le_succ i)
  have h := (field_projection_law L _).comp
    (hB.increment (h0.trans (hT (Fin.zero_le i.castSucc))) hi).1
  have hv : totalVariance (T i.castSucc) (T i.succ) L = totalVariance s t L / (n+1) := by
    ext
    rw [totalVariance_real hi, NNReal.coe_div, totalVariance_real hst, vectorUniformOverlapGrid_width]
    push_cast
    ring
  exact hv ▸ h

private theorem exponential_grid_limit [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N)) :
    Tendsto (fun n => ∫ ω, (gaussExp (totalVariance s t L) (L (W t ω - W s ω)) -
      ∏ i, gaussLinear (gridProjection (vectorUniformOverlapGrid s t hst n) L W i ω))^2 ∂μ)
      atTop (𝓝 0) := by
  let v := totalVariance s t L
  have hl := (Real.tendsto_one_add_div_pow_exp (v : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlim := tendsto_const_nhds (x := Real.exp (v:ℝ)) |>.sub hl
  rw [sub_self] at hlim
  refine hlim.congr fun n => ?_
  let T := vectorUniformOverlapGrid s t hst n
  let d := v / (n+1)
  let X := gridProjection T L W
  have hv : (n + 1 : ℝ)*d = v := by
    dsimp only [d]
    push_cast
    field_simp
  have hexp (ω : Y) : (∏ i, gaussExp d (X i ω)) = gaussExp v (L (W t ω - W s ω)) := by
    simp only [gaussExp, ←Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    apply congrArg Real.exp
    have hsum : (∑ i, X i ω) = L (W t ω - W s ω) := by
      let f (j : Fin (n+2)) := L (W (T j) ω)
      have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
      dsimp only [f, T] at h
      simp only [vectorUniformOverlapGrid_zero, vectorUniformOverlapGrid_last] at h
      simp only [X, gridProjection, map_sub, Finset.sum_sub_distrib, T]
      linarith
    rw [hsum]
    push_cast
    linarith
  have hm : Measurable (fun x : Fin (n+1) → ℝ =>
      ((∏ i, gaussExp d (x i)) - ∏ i, gaussLinear (x i))^2) := by
    unfold gaussExp gaussLinear
    fun_prop
  have h := (projection_uniform_law hB has hst L n).integral_comp hm.aestronglyMeasurable
  change (∫ ω, ((∏ i, gaussExp d (X i ω)) - ∏ i, gaussLinear (X i ω))^2 ∂μ) = _ at h
  simp_rw [hexp] at h
  rw [gaussian_product_error] at h
  have hexp' : (Real.exp (d : ℝ))^(n+1) = Real.exp (v:ℝ) := by
    rw [←Real.exp_nat_mul]; push_cast; rw [hv]
  rw [hexp'] at h
  simpa only [d, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add,
    Nat.cast_one, Function.comp_apply] using h.symm

private theorem projection_law (hB : BrownianOn a F μ W) {s t : Level}
    (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N)) :
    HasLaw (fun ω => L (W t ω - W s ω)) (gaussianReal 0 (totalVariance s t L)) μ :=
  (field_projection_law L _).comp (hB.increment has hst).1

private def orthogonalIncrements (R : Y → ℝ) (a : Level) (F : Filtration Level mY)
    (μ : Measure Y) (W : Level → Y → Field N) : Prop :=
  ∀ (s t : Level), a ≤ s → s ≤ t → ∀ (A : Set Y), MeasurableSet[F s] A →
    ∀ L : StrongDual ℝ (Field N), (∫ ω in A, R ω * L (W t ω - W s ω) ∂μ) = 0

private theorem predictable_weight_zero [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ) (ho : orthogonalIncrements R a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N))
    {Z : Y → ℝ} (hZ : StronglyMeasurable[F s] Z)
    (hI : Integrable (fun ω => Z ω * (R ω * L (W t ω-W s ω))) μ)
    {A : Set Y} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, Z ω * (R ω * L (W t ω-W s ω)) ∂μ) = 0 := by
  let d (ω : Y) := R ω * L (W t ω - W s ω)
  have hi : Integrable d μ := hR.integrable_mul
    ((projection_law hB has hst L).memLp (memLp_id_gaussianReal' 2 (by norm_num)))
  have hz : condExp (F s) μ d =ᵐ[μ] 0 := by
    symm
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hi
    · exact fun _ _ _ => integrable_zero _ _ _
    · intro A hA _
      simpa [d] using (ho s t has hst A hA L).symm
    · exact stronglyMeasurable_zero.aestronglyMeasurable
  have hp := (condExp_mul_of_stronglyMeasurable_left hZ hI hi).trans
    ((Filter.EventuallyEq.refl _ Z).mul hz)
  calc
    _ = ∫ ω in A, (condExp (F s) μ (Z * d)) ω ∂μ := (setIntegral_condExp (F.le s) hI hA).symm
    _ = 0 := by
      have he : condExp (F s) μ (Z * d) =ᵐ[μ] 0 := by simpa [d] using hp
      simpa using integral_congr_ae (ae_restrict_of_ae (s := A) he)

private theorem product_linear_L2 {m : ℕ} (S : Finset (Fin m)) (v : ℝ≥0) :
    MemLp (fun x : Fin m → ℝ => ∏ i ∈ S, gaussLinear (x i)) 2
      (Measure.pi fun _ => gaussianReal 0 v) := by
  classical
  let f (i : Fin m) (x : ℝ) := if i ∈ S then (gaussLinear x)^2 else 1
  have h : Integrable (fun x : Fin m → ℝ => ∏ i, f i (x i)) (Measure.pi fun _ => gaussianReal 0 v) := by
    apply Integrable.fintype_prod
    intro i
    by_cases hi : i ∈ S
    · simpa only [f, hi, ite_true] using (gauss_linear_memLp v).integrable_sq
    · simpa only [f, hi, ite_false] using (integrable_const (μ := gaussianReal 0 v) (1:ℝ))
  have hm : Measurable (fun x : Fin m → ℝ => ∏ i ∈ S, gaussLinear (x i)) :=
    Finset.measurable_prod _ fun i _ => measurable_const.add (measurable_pi_apply i)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply h.congr
  exact .of_forall fun x => by simp [f, Finset.prod_ite_mem, Finset.prod_pow]

private theorem product_test [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ) (ho : orthogonalIncrements R a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N))
    {A : Set Y} (hA : MeasurableSet[F s] A) (n : ℕ) :
    let X := gridProjection (vectorUniformOverlapGrid s t hst n) L W
    (∫ ω in A, R ω * (∏ i, gaussLinear (X i ω)) ∂μ) = ∫ ω in A, R ω ∂μ := by
  let T := vectorUniformOverlapGrid s t hst n
  let X := gridProjection T L W
  let P (S : Finset (Fin (n+1))) (ω : Y) := ∏ j ∈ S, gaussLinear (X j ω)
  have hT := monotone_vectorUniformOverlapGrid s t hst n
  have h₀ : T 0 = s := vectorUniformOverlapGrid_zero ..
  have hP (S) : MemLp (P S) 2 μ :=
    (projection_uniform_law hB has hst L n).memLp_comp (product_linear_L2 S _)
  suffices h : ∀ S : Finset (Fin (n+1)), (∫ ω in A, R ω * P S ω ∂μ) = ∫ ω in A, R ω ∂μ from h _
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp [P]
  | insert i S hi ih =>
    have hin : i ∉ S := fun h => (hi _ h).false
    have hpi (ω : Y) : R ω * P (insert i S) ω - R ω * P S ω =
        P S ω * (R ω * X i ω) := by
      simp only [P, Finset.prod_insert hin, gaussLinear]; ring
    have hI : Integrable (fun ω => P S ω * (R ω * X i ω)) μ :=
      ((hR.integrable_mul (hP (insert i S))).sub (hR.integrable_mul (hP S))).congr
        (.of_forall hpi)
    have hknown : StronglyMeasurable[F (T i.castSucc)] (P S) := by
      apply Measurable.stronglyMeasurable
      apply Finset.measurable_prod
      intro j hj
      have hji := hT (show j.succ ≤ i.castSucc from hi j hj)
      exact measurable_const.add (L.measurable.comp (((hB.adapted _).mono (F.mono hji)).sub
        ((hB.adapted _).mono (F.mono ((hT (Fin.castSucc_le_succ j)).trans hji)))).measurable)
    have hsi : s ≤ T i.castSucc := h₀ ▸ hT (Fin.zero_le _)
    have he := predictable_weight_zero hB hR ho (has.trans hsi) (hT (Fin.castSucc_le_succ i)) L
      hknown hI (F.mono hsi A hA)
    rw [← ih]
    apply sub_eq_zero.mp
    rw [←integral_sub (f := fun ω => R ω * P (insert i S) ω) (g := fun ω => R ω * P S ω)
      (hR.integrable_mul (hP _)).integrableOn (hR.integrable_mul (hP _)).integrableOn]
    exact (integral_congr_ae (.of_forall hpi)).trans he

private theorem exponential_test [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ) (ho : orthogonalIncrements R a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) (L : StrongDual ℝ (Field N))
    {A : Set Y} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, R ω * gaussExp (totalVariance s t L) (L (W t ω - W s ω)) ∂μ) =
      ∫ ω in A, R ω ∂μ := by
  let v := totalVariance s t L
  let G (ω : Y) := gaussExp v (L (W t ω - W s ω))
  let Z (n : ℕ) (ω : Y) := ∏ i, gaussLinear (gridProjection (vectorUniformOverlapGrid s t hst n) L W i ω)
  have hG : MemLp G 2 μ := (projection_law hB has hst L).memLp_comp (gauss_exp_memLp _)
  have hZ (n : ℕ) : MemLp (Z n) 2 μ :=
    (projection_uniform_law hB has hst L n).memLp_comp (product_linear_L2 Finset.univ _)
  let U := hG.toLp G
  let V (n : ℕ) := (hZ n).toLp (Z n)
  have herr (n : ℕ) : ‖V n - U‖^2 = ∫ ω, (G ω - Z n ω)^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V n) U, (hZ n).coeFn_toLp, hG.coeFn_toLp] with ω hd hv hu
    rw [real_inner_self_eq_norm_sq, hd]
    change ‖V n ω - U ω‖^2 = _
    dsimp only [V, U]
    rw [hv, hu, Real.norm_eq_abs, sq_abs, sub_sq_comm]
  have hlim : Tendsto V atTop (𝓝 U) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := exponential_grid_limit hB has hst L
    change Tendsto (fun n => ∫ ω, (G ω - Z n ω)^2 ∂μ) atTop (𝓝 0) at h
    simp_rw [← herr] at h
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h
  have hRA := hR.indicator (F.le s A hA)
  let RA := hRA.toLp (A.indicator R)
  have pair {f : Y → ℝ} (hf : MemLp f 2 μ) :
      inner ℝ RA (hf.toLp f) = ∫ ω in A, R ω*f ω ∂μ := by
    rw [L2.inner_def, ←integral_indicator (F.le s A hA)]
    apply integral_congr_ae
    filter_upwards [hRA.coeFn_toLp, hf.coeFn_toLp] with ω hr hf'
    dsimp only [RA]
    rw [hr, hf', real_inner_comm, RCLike.inner_apply, conj_trivial]
    exact (A.indicator_mul_left R f).symm
  have hconst (n : ℕ) : inner ℝ RA (V n) = ∫ ω in A, R ω ∂μ :=
    (pair (hZ n)).trans (product_test hB hR ho has hst L hA n)
  exact (pair hG).symm.trans (tendsto_nhds_unique (tendsto_const_nhds.inner hlim)
    (tendsto_const_nhds.congr fun n => (hconst n).symm))

private theorem zero_set_tests_of_exponentials [IsFiniteMeasure μ]
    {R : Y → ℝ} (hR : MemLp R 2 μ) (hmR : Measurable R)
    {Z : Y → Field N} (hmZ : Measurable Z)
    (hi : ∀ L : StrongDual ℝ (Field N), MemLp (fun ω => Real.exp (L (Z ω))) 2 μ)
    (he : ∀ L : StrongDual ℝ (Field N), (∫ ω, R ω * Real.exp (L (Z ω)) ∂μ) = 0)
    {B : Set (Field N)} (hB : MeasurableSet B) : ∫ ω in Z ⁻¹' B, R ω ∂μ = 0 := by
  let P := μ.withDensity (fun ω => ENNReal.ofReal (R ω))
  let Q := μ.withDensity (fun ω => ENNReal.ofReal (-R ω))
  have hiR := hR.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  let : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hiR.2
  let : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hiR.neg.2
  have hmg (L : StrongDual ℝ (Field N)) : mgf (L ∘ Z) P = mgf (L ∘ Z) Q := by
    funext c
    let f (ω : Y) := Real.exp (c * L (Z ω))
    have hf : MemLp f 2 μ := hi (c • L)
    have hpos : Integrable (fun ω => max (R ω) 0 * f ω) μ := hR.pos_part.integrable_mul hf
    have hneg : Integrable (fun ω => max (-R ω) 0 * f ω) μ := hR.neg_part.integrable_mul hf
    have hd : (fun ω => max (R ω) 0 * f ω - max (-R ω) 0 * f ω) =
        fun ω => R ω * f ω := by
      funext ω
      rw [←sub_mul]
      congr 1
      rcases le_total 0 (R ω) with h | h <;> simp [h]
    change (∫ ω, f ω ∂P) = ∫ ω, f ω ∂Q
    dsimp only [P, Q]
    rw [integral_withDensity_eq_integral_toReal_smul (hmR.ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) f,
      integral_withDensity_eq_integral_toReal_smul ((show Measurable (fun x => -R x) from hmR.neg).ennreal_ofReal)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    apply sub_eq_zero.mp
    rw [←integral_sub hpos hneg, hd]
    exact he (c • L)
  have hmaps : P.map Z = Q.map Z := by
    apply Measure.ext_of_charFunDual
    funext L
    have hmass := congrFun (hmg L) 0
    simp only [mgf_zero'] at hmass
    have hz : P = 0 ↔ Q = 0 := by
      rw [←Measure.measure_univ_eq_zero, ←Measure.measure_univ_eq_zero,
        ←measureReal_eq_zero_iff, ←measureReal_eq_zero_iff, hmass]
    have hint : integrableExpSet (L ∘ Z) P = univ := by
      apply eq_univ_of_forall
      intro c
      apply (integrable_withDensity_iff_integrable_smul' hmR.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)).2
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
      exact hR.pos_part.integrable_mul (hi (c • L))
    have hc := eqOn_complexMGF_of_mgf' (hmg L) hz (x := (1 : ℝ) * Complex.I)
      (by simp [hint])
    rw [complexMGF_mul_I (L.measurable.comp hmZ).aemeasurable,
      complexMGF_mul_I (L.measurable.comp hmZ).aemeasurable] at hc
    simpa only [charFunDual_eq_charFun_map_one, Measure.map_map L.measurable hmZ] using hc
  have hset := congrArg (fun m : Measure (Field N) => m B) hmaps
  change P.map Z B = Q.map Z B at hset
  dsimp only [P, Q] at hset
  rw [Measure.map_apply hmZ hB, Measure.map_apply hmZ hB,
    withDensity_apply _ (hmZ hB), withDensity_apply _ (hmZ hB)] at hset
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hiR.integrableOn, hset, sub_self]

private theorem increment_set_test [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ) (hmR : Measurable R) (ho : orthogonalIncrements R a F μ W)
    {s t : Level} (has : a ≤ s) (hst : s ≤ t) {A : Set Y} (hA : MeasurableSet[F s] A)
    (hzero : (∫ ω in A, R ω ∂μ) = 0) {B : Set (Field N)} (hBset : MeasurableSet B) :
    (∫ ω in A ∩ (fun ω => W t ω-W s ω) ⁻¹' B, R ω ∂μ) = 0 := by
  let Z (ω : Y) := W t ω-W s ω
  have hmZ : Measurable Z := ((hB.adapted t).mono (F.le t)).measurable.sub
    ((hB.adapted s).mono (F.le s)).measurable
  have hf (L : StrongDual ℝ (Field N)) : (fun ω => Real.exp (L (Z ω))) =
      fun ω => Real.exp ((totalVariance s t L : ℝ)/2) *
        gaussExp (totalVariance s t L) (L (Z ω)) := by
    funext ω
    rw [gaussExp, ←Real.exp_add]; congr 1; ring
  have hi (L : StrongDual ℝ (Field N)) : MemLp (fun ω => Real.exp (L (Z ω))) 2 (μ.restrict A) := by
    rw [hf]
    exact (((projection_law hB has hst L).memLp_comp (gauss_exp_memLp _)).const_mul _).restrict _
  have he (L : StrongDual ℝ (Field N)) : (∫ ω in A, R ω * Real.exp (L (Z ω)) ∂μ) = 0 := by
    have h := (exponential_test hB hR ho has hst L hA).trans hzero
    simp_rw [congrFun (hf L), mul_left_comm (R _) (Real.exp _)]
    rw [integral_const_mul, h, mul_zero]
  have h := zero_set_tests_of_exponentials (hR.restrict A) hmR hmZ hi he hBset
  rwa [Measure.restrict_restrict (hmZ hBset), inter_comm] at h

private theorem zero_on_generateFrom {R : Y → ℝ} (hR : Integrable R μ)
    (hzero : (∫ ω, R ω ∂μ) = 0) {m : MeasurableSpace Y} (hm : m ≤ mY)
    {S : Set (Set Y)} (hgen : m = MeasurableSpace.generateFrom S) (hpi : IsPiSystem S)
    (hb : ∀ A ∈ S, (∫ ω in A, R ω ∂μ) = 0) :
    ∀ A, MeasurableSet[m] A → (∫ ω in A, R ω ∂μ) = 0 := by
  apply MeasurableSpace.induction_on_inter (C := fun A _ => (∫ ω in A, R ω ∂μ) = 0) hgen hpi
  · simp
  · exact hb
  · intro A hA h
    rw [setIntegral_compl (hm _ hA) hR, hzero, h, sub_zero]
  · intro f hdis hmeas h
    rw [integral_iUnion (fun i => hm _ (hmeas i)) hdis hR.integrableOn]
    simp [h]

private theorem zero_on_sup {R : Y → ℝ} (hR : Integrable R μ) (hzero : (∫ ω, R ω ∂μ) = 0)
    {H C : MeasurableSpace Y} (hH : H ≤ mY) (hC : C ≤ mY)
    (tests : ∀ A, MeasurableSet[H] A → ∀ B, MeasurableSet[C] B →
      (∫ ω in A ∩ B, R ω ∂μ) = 0) :
    ∀ A, MeasurableSet[H ⊔ C] A → (∫ ω in A, R ω ∂μ) = 0 := by
  let S : Set (Set Y) := {u | ∃ s t, MeasurableSet[H] s ∧ MeasurableSet[C] t ∧ u = s ∩ t}
  have hpi : IsPiSystem S := by
    rintro _ ⟨s,t,hs,ht,rfl⟩ _ ⟨u,v,hu,hv,rfl⟩ _
    exact ⟨s ∩ u, t ∩ v, hs.inter hu, ht.inter hv, by ac_rfl⟩
  have hg : H ⊔ C = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · apply sup_le
      · intro A hA
        exact MeasurableSpace.measurableSet_generateFrom
          (show A ∈ S from ⟨A, univ, hA, .univ, (inter_univ _).symm⟩)
      · intro B hB
        exact MeasurableSpace.measurableSet_generateFrom
          (show B ∈ S from ⟨univ, B, .univ, hB, (univ_inter _).symm⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨A,B,hA,hB,rfl⟩
      exact (le_sup_left (b := C) _ hA).inter (le_sup_right (a := H) _ hB)
  apply zero_on_generateFrom (mY := mY) (μ := μ) hR hzero (sup_le hH hC) hg hpi
  rintro _ ⟨A,B,hA,hB,rfl⟩
  exact tests _ hA _ hB

private abbrev terminalKnown (a : Level) (F : Filtration Level mY) (W : Level → Y → Field N) :
    MeasurableSpace Y := F a ⊔ ⨆ i : Icc a (1:Level), MeasurableSpace.comap (W i.val) inferInstance

private theorem terminalKnown_le (hB : BrownianOn a F μ W) : terminalKnown a F W ≤ mY :=
  sup_le (F.le a) (iSup_le fun i => ((hB.adapted i.val).mono (F.le _)).measurable.comap_le)

private theorem zero_on_terminal [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ) (hmR : Measurable R) (ho : orthogonalIncrements R a F μ W)
    (hz : ∀ A, MeasurableSet[F a] A → (∫ ω in A, R ω ∂μ) = 0) :
    ∀ A, MeasurableSet[terminalKnown a F W] A → (∫ ω in A, R ω ∂μ) = 0 := by
  classical
  let τ := Icc a (1:Level)
  let k (i : τ) := MeasurableSpace.comap (W i.val) inferInstance
  let m (S : Finset τ) := F a ⊔ S.sup k
  have hmempty : m ∅ = F a := by simp [m]
  have hiR := hR.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hzero : (∫ ω, R ω ∂μ) = 0 := by simpa using hz univ .univ
  have hfin (S : Finset τ) : ∀ A, MeasurableSet[m S] A → (∫ ω in A, R ω ∂μ) = 0 := by
    induction S using Finset.induction_on_max with
    | empty => rw [hmempty]; exact hz
    | insert i S hi ih =>
      obtain ⟨s, has, hsi, hm, hs⟩ : ∃ s : Level, a ≤ s ∧ s ≤ i.val ∧ m S ≤ F s ∧
          Measurable[m S] (W s) := by
        by_cases hn : S.Nonempty
        · let j := S.max' hn
          have hj : j ∈ S := S.max'_mem hn
          refine ⟨j.val, j.property.1, (hi j hj).le, sup_le (F.mono j.property.1) ?_, ?_⟩
          · exact Finset.sup_le fun l hl => ((hB.adapted l.val).mono
              (F.mono (show l.val ≤ j.val from S.le_max' l hl))).measurable.comap_le
          · exact Measurable.of_comap_le ((Finset.le_sup (f := k) hj).trans le_sup_right)
        · have he := Finset.not_nonempty_iff_eq_empty.mp hn
          subst S
          refine ⟨a, le_rfl, i.property.1, ?_, ?_⟩
          · simp [m]
          · rw [hmempty]; exact (hB.adapted a).measurable
      let Z (ω : Y) := W i.val ω - W s ω
      let C := MeasurableSpace.comap Z inferInstance
      let := mY
      have hmZ : Measurable[mY] Z := ((hB.adapted _).mono (F.le _)).measurable.sub
        ((hB.adapted _).mono (F.le _)).measurable
      have ht : ∀ A, MeasurableSet[m S ⊔ C] A → (∫ ω in A, R ω ∂μ) = 0 := by
        apply zero_on_sup (mY := mY) (μ := μ) hiR hzero (hm.trans (F.le _)) hmZ.comap_le
        rintro A hA _ ⟨B,hBset,rfl⟩
        exact increment_set_test hB hR hmR ho has hsi (hm _ hA) (ih _ hA) hBset
      have hWi : Measurable[m S ⊔ C] (W i.val) := by
        have he (ω : Y) : Z ω + W s ω = W i.val ω := sub_add_cancel _ _
        rw [← show (fun ω => Z ω + W s ω) = W i.val from funext he]
        exact (Measurable.of_comap_le (show C ≤ m S ⊔ C from le_sup_right)).add
          (hs.mono le_sup_left le_rfl)
      have hle : m (insert i S) ≤ m S ⊔ C := by
        rw [show m (insert i S) = (m S) ⊔ k i by simp [m, Finset.sup_insert, sup_left_comm, sup_comm]]
        exact sup_le le_sup_left hWi.comap_le
      exact fun A hA => ht _ (hle _ hA)
  have hsup : terminalKnown a F W = ⨆ S, m S := by
    apply le_antisymm
    · apply sup_le
      · exact le_iSup_of_le (∅ : Finset τ) (show F a ≤ m ∅ from le_sup_left)
      · refine iSup_le fun i => le_iSup_of_le ({i} : Finset τ) ?_
        exact (Finset.le_sup (f := k) (Finset.mem_singleton_self i)).trans le_sup_right
    · exact iSup_le fun S => sup_le le_sup_left (Finset.sup_le fun i _ =>
        (le_iSup k i).trans le_sup_right)
  have hmono : Monotone m := fun _ _ h => sup_le_sup_left (Finset.sup_mono h) _
  apply zero_on_generateFrom hiR hzero (terminalKnown_le hB)
    (hsup.trans (MeasurableSpace.generateFrom_iUnion_measurableSet m).symm)
    (isPiSystem_iUnion_of_monotone _ (fun S => @MeasurableSpace.isPiSystem_measurableSet Y (m S))
      (fun _ _ h _ hs => hmono h _ hs))
  intro A h
  obtain ⟨S,hs⟩ := mem_iUnion.mp h
  exact hfin S A hs

private theorem orthogonal_of_coordinate [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {R : Y → ℝ} (hR : MemLp R 2 μ)
    (hz : ∀ s t, a ≤ s → s ≤ t → ∀ A, MeasurableSet[F s] A → ∀ i : Fin N,
      (∫ ω in A, R ω * coordinateChange W s t i ω ∂μ) = 0) :
    orthogonalIncrements R a F μ W := by
  intro s t has hst A hA L
  let c (i : Fin N) := L (EuclideanSpace.single i 1)
  have expand (ω : Y) : R ω * L (W t ω-W s ω) =
      ∑ i, c i * (R ω * coordinateChange W s t i ω) := by
    let x := W t ω - W s ω
    have hx : x = ∑ i : Fin N, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    have he := congrArg L hx
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change R ω * L x = _
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change R ω * ((W t ω i-W s ω i) * c i) = c i * (R ω * (W t ω i-W s ω i))
    ring
  simp_rw [expand]
  rw [integral_finsetSum Finset.univ (f := fun i ω => c i * (R ω * coordinateChange W s t i ω))
    (fun i _ => ((hR.integrable_mul
    (coord_memLp hB has hst i)).const_mul (c i)).integrableOn)]
  simp_rw [integral_const_mul, hz s t has hst A hA, mul_zero, Finset.sum_const_zero]

private theorem known_pairing_zero [IsFiniteMeasure μ] {m : MeasurableSpace Y} (hm : m ≤ mY)
    {R H : Y → ℝ} (hr : MemLp R 2 μ) (hh : MemLp H 2 μ) (hmH : StronglyMeasurable[m] H)
    (hz : ∀ A, MeasurableSet[m] A → (∫ ω in A, R ω ∂μ) = 0) :
    (∫ ω, H ω * R ω ∂μ) = 0 := by
  have hi := hr.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have he : condExp m μ R =ᵐ[μ] 0 := by
    symm
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hi
    · exact fun _ _ _ => integrable_zero _ _ _
    · intro A hA _
      simpa using (hz A hA).symm
    · exact stronglyMeasurable_zero.aestronglyMeasurable
  have h := (condExp_mul_of_stronglyMeasurable_left hmH (hh.integrable_mul hr) hi).trans
    ((Filter.EventuallyEq.refl _ H).mul he)
  calc
    _ = ∫ ω, condExp m μ (H * R) ω ∂μ := (integral_condExp hm).symm
    _ = 0 := by simpa using integral_congr_ae h

private theorem terminal_change_in_span [IsProbabilityMeasure μ] (hB : BrownianOn a F μ W)
    {p : Level → Y → ℝ} (hp : Martingale p F μ) (hp2 : ∀ t, MemLp (p t) 2 μ)
    (hm1 : Measurable[terminalKnown a F W] (p 1)) :
    localChange hp2 a 1 (A := univ) MeasurableSet.univ ∈
      testSpan (fun z : localTest N a F a 1 univ => testGain hB z.val) := by
  let y (z : localTest N a F a 1 univ) := testGain hB z.val
  let K := Submodule.span ℝ (range y)
  let H := p 1 - p a
  have hmH : StronglyMeasurable[terminalKnown a F W] H :=
    hm1.stronglyMeasurable.sub ((hp.stronglyMeasurable a).mono le_sup_left)
  have hH := (hp2 1).sub (hp2 a)
  change localChange hp2 a 1 MeasurableSet.univ ∈ K.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro g hg
  have hgp (z : RectangleTest N a F) : inner ℝ g (testGain hB z) = 0 :=
    (K.mem_orthogonal' g).mp hg _ (Submodule.subset_span
      (mem_range_self (f := y) ⟨z, z.starts, z.t.property.2, subset_univ _⟩))
  let v := condExp (F a) μ (g : Y → ℝ)
  let R (ω : Y) := g ω - v ω
  have hv : StronglyMeasurable[F a] v := stronglyMeasurable_condExp
  have hv2 : MemLp v 2 μ := (Lp.memLp g).condExp (by norm_num)
  have hr : MemLp R 2 μ := (Lp.memLp g).sub hv2
  have hmR : Measurable R := (Lp.stronglyMeasurable g).measurable.sub (hv.mono (F.le a)).measurable
  have hgi := (Lp.memLp g).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hz (A : Set Y) (hA : MeasurableSet[F a] A) : (∫ ω in A, R ω ∂μ) = 0 := by
    rw [show (∫ ω in A, R ω ∂μ) = (∫ ω in A, g ω ∂μ) - ∫ ω in A, v ω ∂μ from
      integral_sub hgi.integrableOn integrable_condExp.integrableOn, setIntegral_condExp (F.le a) hgi hA,
      sub_self]
  have ho : orthogonalIncrements R a F μ W := by
    apply orthogonal_of_coordinate hB hr
    intro s t has hst A hA i
    let z : RectangleTest N a F := ⟨s,t,has,hst,A,hA,i⟩
    let d := coordinateChange W s t i
    have hd : MemLp d 2 μ := coord_memLp hB has hst i
    have hgz : (∫ ω in A, g ω * d ω ∂μ) = 0 :=
      (inner_gain_eq hB z (Filter.EventuallyEq.refl _ _)).symm.trans (hgp z)
    have hvz : (∫ ω in A, v ω * d ω ∂μ) = 0 := by
      rw [← integral_indicator (F.le s A hA)]
      have hi' : A.indicator (fun ω => v ω * d ω) = fun ω => A.indicator v ω * d ω :=
        funext fun ω => A.indicator_mul_left (i := ω) v d
      rw [hi']
      exact past_mul_increment hB has hst i ((hv.mono (F.mono has)).measurable.indicator hA)
    change (∫ ω in A, (g ω - v ω) * d ω ∂μ) = 0
    simp_rw [sub_mul]
    rw [integral_sub (f := fun ω => g ω * d ω) (g := fun ω => v ω * d ω)
        ((Lp.memLp g).integrable_mul hd).integrableOn (hv2.integrable_mul hd).integrableOn,
      hgz, hvz, sub_zero]
  have horth := known_pairing_zero (terminalKnown_le hB) hr hH hmH (zero_on_terminal hB hr hmR ho hz)
  change (∫ ω, H ω * R ω ∂μ) = 0 at horth
  have hvp : (∫ ω, H ω * v ω ∂μ) = 0 := by
    have h := terminal_pairing hp a hv ((hp2 1).integrable_mul hv2) (A := univ) .univ
    simp only [setIntegral_univ] at h
    change (∫ ω, (p 1 ω - p a ω) * v ω ∂μ) = 0
    simp_rw [sub_mul]
    rw [integral_sub (f := fun ω => p 1 ω * v ω) (g := fun ω => p a ω * v ω)
      ((hp2 1).integrable_mul hv2) ((hp2 a).integrable_mul hv2), h, sub_self]
  have hrep : ⇑(localChange hp2 a 1 (A := univ) MeasurableSet.univ) =ᵐ[μ] H := by
    change ⇑(cutLp (S := univ) MeasurableSet.univ (hH.toLp H)) =ᵐ[μ] H
    have h := cutLp_ae (ν := μ) (S := univ) MeasurableSet.univ (hH.toLp H)
    rw [indicator_univ] at h
    exact h.trans hH.coeFn_toLp
  rw [L2.inner_def]
  calc
    _ = ∫ ω, H ω * R ω + H ω * v ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrep] with ω he
      rw [he, RCLike.inner_apply, conj_trivial]
      dsimp only [R]
      ring
    _ = 0 := by
      rw [integral_add (f := fun ω => H ω * R ω) (g := fun ω => H ω * v ω)
        (hH.integrable_mul hr) (hH.integrable_mul hv2), horth, hvp, add_zero]

end Brownian

set_option maxHeartbeats 1200000 in
private theorem eventInnovation (hmarked : MarkedLimitStatement)
    (hrestart : RestartInnovationRestartLimitStatement) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ha : a < 1) (hc : X.IsCompatible a) {E : Ω → Configuration D.N → Bool}
    (hE : X.Event E) : ∃ p ζ, X.HasEventInnovation a E p ζ := by
  let P := (X.law : Measure Ω)
  let μ := P.completion
  let F := eventFiltration hc
  let W := X.innovation a
  let p (q : Level) := restartProbability X E (max a q)
  let : IsProbabilityMeasure μ := ⟨X.law.property.measure_univ⟩
  have hB : BrownianOn (Y := NullMeasurableSpace Ω P) a F μ W := by
    refine ⟨innovation_stronglyAdapted hc hρ, fun {s t} has hst =>
      ⟨innovation_increment_law hc has hst, ?_⟩⟩
    change Indep _ (X.past a (max a s)) μ
    rw [max_eq_right has]
    exact indep_increment_past hrestart hN hρ ha hc has hst
  have hF (q : Level) : F (max a q) = F q := by
    change X.past a (max a (max a q)) = _
    rw [max_eq_right (le_max_left a q)]
    rfl
  have hpa (q : Level) : p (max a q) = p q := by
    dsimp only [p]
    rw [max_eq_right (le_max_left a q)]
  have hwa (q : Level) : W (max a q) = W q := by
    funext ω
    dsimp only [W, ElapsedExperiment.innovation]
    rw [max_eq_right (le_max_left a q)]
  have hw0 (ω) : W a ω = 0 := by simp [W, ElapsedExperiment.innovation]
  have hp : Martingale p F μ := restartProbability_martingale hmarked hrestart hN hρ ha hc hE
  have hp2 (q : Level) : MemLp (p q) 2 μ := by
    refine memLp_of_bounded (α := NullMeasurableSpace Ω P) (μ := μ) (a := 0) (b := 1) ?_
      ((hp.stronglyMeasurable q).mono (F.le q)).aestronglyMeasurable 2
    apply Filter.Eventually.of_forall
    intro ω
    let t := max a q
    let K := pinRestartSpin D (X.sample ω).1.1 t (observedField X t ω)
    let : IsProbabilityMeasure K := ((hmarked.2.1.2 D hN hρ).2.2.2.1 _ t _).2
    exact eventSum_mem_Icc K (E ω)
  obtain ⟨ζ, hz, hz2, htested, hcross⟩ := cross_martingales hB hF hw0 hp hp2
  have hsq := square_compensation hF hp hp2 hz hz2
    (fun _ _ _ _ _ hA => (energy_le_variance hB hp hp2 htested hA).1)
  simp_rw [hpa, hwa] at hcross
  simp_rw [hpa] at hsq
  have hentry : X.entry ≤ F a := by
    change X.entry ≤ X.past a (max a a)
    rw [max_self]
    exact (show X.entry ≤ rawPast X a a from le_sup_left).trans (raw_le_augmented _)
  have hraw : rawPast X a 1 ≤ terminalKnown a F W := by
    rw [rawPast_eq_innovations hc hρ]
    apply sup_le (hentry.trans le_sup_left)
    apply measurable_iff_comap_le.mp
    rw [@measurable_pi_iff]
    intro i
    apply Measurable.of_comap_le
    exact (le_iSup (fun j : Icc a (1:Level) => MeasurableSpace.comap (W j.val) inferInstance) i).trans le_sup_right
  have hm1 : Measurable[terminalKnown a F W] (p 1) := by
    dsimp only [p]
    rw [max_eq_right ha.le]
    exact (restartProbability_measurable_raw hmarked hN hρ hc hE ha.le).mono hraw le_rfl
  have he := ((energy_le_variance hB hp hp2 htested (s := a) (t := 1) (A := univ) .univ).2
    (terminal_change_in_span hB hp hp2 hm1)).symm
  simp only [setIntegral_univ] at he
  refine ⟨p, ζ, ?_⟩
  refine ⟨fun q hq => ?_, .of_forall fun ω => ?_, F, fun _ => rfl, hB.adapted,
    fun q r hq hr => hB.increment hq hr, hz, hz2, hp, hsq.2 he, hcross⟩
  · simpa only [p, max_eq_right hq] using
      restartProbability_ae_eq_project hmarked hrestart hN hρ ha hc hE hq
  · exact (restartProbability_continuous (X := X) E ω).comp (continuous_const.max continuous_id)

end SKUpper

public theorem SKUpper.restartInnovationPredictableInnovation_of_deps :
    SKUpper.MarkedLimitStatement → SKUpper.RestartInnovationRestartLimitStatement →
      SKUpper.RestartInnovationPredictableInnovationStatement := by
  intro hmarked hrestart D hN hρ Ω mΩ X a ha hc E hE
  exact SKUpper.eventInnovation hmarked hrestart hN hρ ha hc hE
