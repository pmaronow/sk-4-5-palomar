module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.RestartPredictableCompensatorV2
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2

import QuantitativePaper.VectorTiltedBrownian

@[expose] public section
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

set_option maxHeartbeats 1200000 in
private theorem restartEndpoint_continuous (D : Trial) (g : Couplings D.N × ℝ)
    (x : Level → Field D.N) (hx : Continuous x) (w : VectorWienerPath D.N) :
    Continuous (fun q : Level => vectorNoiseRestartStatePath
      (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) q ((g, x q), w) (1 - (q : ℝ))) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let c := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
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
  change Continuous (fun q : Level => vectorNoiseRestartStatePath d c q ((g, x q), w) (1 - (q : ℝ)))
  simp_rw [he]
  apply continuous_iff_seqContinuous.mpr
  intro qs q hqs
  have hqs' : Tendsto (fun n => (qs n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hqs
  have hY : Continuous (Y q) := continuous_vectorNoiseStatePath (d' q) c 1 _
  let f (n : ℕ) (r : ℝ) := ‖(d' (qs n)).drift r.toNNReal g (Y q r) -
    (d' q).drift r.toNNReal g (Y q r)‖
  have hfm (n : ℕ) : Measurable (f n) := by
    let data (r : ℝ) : ℝ≥0 × ((Couplings D.N × ℝ) × Field D.N) := (r.toNNReal, g, Y q r)
    have hdata : Measurable data := continuous_real_toNNReal.measurable.prodMk
      (measurable_const.prodMk hY.measurable)
    have hh (u : Level) : Measurable (fun r : ℝ => (d' u).drift r.toNNReal g (Y q r)) := by
      let evaluate (z : ℝ≥0 × ((Couplings D.N × ℝ) × Field D.N)) := (d' u).drift z.1 z.2.1 z.2.2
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
  have hbad : {r : ℝ | ¬ ContinuousAt (cdf D) ((q : ℝ) + r)}.Countable :=
    (Paper.parisiCDF_monotone D.profile.val).countable_not_continuousAt.preimage
      (fun _ _ h => add_left_cancel h)
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), ContinuousAt (cdf D) ((q : ℝ) + r) := by
    rw [ae_iff]
    exact hbad.measure_zero _
  have hlim : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      Tendsto (fun n => f n r) atTop (𝓝 0) := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with r hr hrIoc
    have hr0 : 0 ≤ r := hrIoc.1.le
    let data (u : ℝ) : Paper.Overlap × VectorParameter D.N := (projIcc 0 1 zero_le_one u, g, Y q r)
    have hdata : Continuous data := continuous_projIcc.prodMk continuous_const
    let grad (z : Paper.Overlap × VectorParameter D.N) :=
      vectorMeasureGradient D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2
    have hg : Continuous grad := continuous_vectorMeasureGradient _ _ _ (oldTimeBound D)
    have hgrad : Continuous (fun u : ℝ => vectorMeasureGradient D.profile.val D.β (oldTime D)
        (projIcc 0 1 zero_le_one u) g (Y q r)) := by
      change Continuous (grad ∘ data)
      exact hg.comp hdata
    let φ (u : ℝ) := ((1 - oldTime D) * D.β ^ 2 * cdf D u) •
      vectorMeasureGradient D.profile.val D.β (oldTime D) (projIcc 0 1 zero_le_one u) g (Y q r)
    have hφ : ContinuousAt φ ((q : ℝ) + r) :=
      (continuousAt_const.mul hr).smul hgrad.continuousAt
    have hn (u : Level) : (d' u).drift r.toNNReal g (Y q r) = φ ((u : ℝ) + r) := by
      simp only [d', d, vectorTimeShiftDriftData, vectorMeasureDriftData, vectorMeasureDrift,
        NNReal.coe_add, Real.coe_toNNReal _ u.property.1, Real.coe_toNNReal _ hr0, φ, cdf]
    simp only [f, hn]
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (((hφ.tendsto.comp (hqs'.add_const r)).sub
        (tendsto_const_nhds (x := φ ((q : ℝ) + r)))).norm)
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

theorem restartInnovationPredictableV2_of_deps :
    MarkedLimitStatement → RestartInnovationRestartLimitStatement →
    RestartInnovationBrownianDataV2Statement →
    RestartPredictableCompensatorV2Statement → RestartInnovationPredictableInnovationStatement := by
  intro hmarked hrestart hBrownian hComp D hN hρ Ω _ X a ha hX E hE
  obtain ⟨F, hF, hW, hInc⟩ :=
    hBrownian D hρ Ω X a hX
  have hFeq : F = eventFiltration hX := Filtration.ext (funext fun q => hF q)
  let p := fun q => restartProbability X E (max a q)
  have hproj (q : Level) (hq : a ≤ q) :
      p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E) := by
    simpa only [p, max_eq_right hq] using
      restartProbability_ae_eq_project hmarked hrestart hN hρ ha hX hE hq
  have hcont : ∀ᵐ ω ∂(X.law : Measure Ω), Continuous (fun q => p q ω) :=
    .of_forall fun ω => (restartProbability_continuous (X := X) E ω).comp (continuous_const.max continuous_id)
  have hpM : Martingale p F (X.law : Measure Ω).completion := by
    rw [hFeq]
    exact restartProbability_martingale hmarked hrestart hN hρ ha hX hE
  obtain ⟨ζ, hPredictable, hLp, hSquare, hMixed⟩ :=
    hComp D hN hρ Ω X a ha hX E hE F hF hW hInc p hproj hcont hpM
  exact ⟨p, ζ, hproj, hcont, F, hF, hW, hInc, hPredictable, hLp, hpM, hSquare, hMixed⟩

end SKUpper
