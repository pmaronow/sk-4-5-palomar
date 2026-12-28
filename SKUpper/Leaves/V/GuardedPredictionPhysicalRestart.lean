module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.ElapsedPrediction
public import SKUpper.Statements.V.GuardedPredictionRestart
import QuantitativePaper.VectorBrownianConditionalContinuity

noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped Topology symmDiff

namespace SKUpper

private abbrev nullSets {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω :=
  MeasurableSpace.generateFrom {s | P s = 0}

private theorem measurableSet_sup_null_iff {Ω : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) (s : Set Ω) :
    MeasurableSet[m ⊔ nullSets P] s ↔ ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t := by
  constructor
  · have hn : nullSets P ≤ eventuallyMeasurableSpace m (ae P) := by
      apply MeasurableSpace.generateFrom_le
      intro t ht
      exact ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.mpr ht⟩
    exact (sup_le le_eventuallyMeasurableSpace hn) s
  · rintro ⟨t, ht, he⟩
    have hleft : m ≤ m ⊔ nullSets P := le_sup_left
    have hright : nullSets P ≤ m ⊔ nullSets P := le_sup_right
    have hnull : MeasurableSet[m ⊔ nullSets P] (t ∆ s) :=
      hright _ (MeasurableSpace.measurableSet_generateFrom
        (measure_symmDiff_eq_zero_iff.mpr he.symm))
    simpa only [symmDiff_symmDiff_cancel_left] using (hleft _ ht).symmDiff hnull

private theorem condExp_sup_null {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ m₀) (hn : m ⊔ nullSets P ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f P) : P[f | m ⊔ nullSets P] =ᵐ[P] P[f | m] := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hn hf
  · intro s _ _
    exact integrable_condExp.integrableOn
  · intro s hs _
    obtain ⟨t, ht, he⟩ := (measurableSet_sup_null_iff m P s).mp hs
    calc
      ∫ x in s, (P[f | m]) x ∂P = ∫ x in t, (P[f | m]) x ∂P :=
        setIntegral_congr_set he
      _ = ∫ x in t, f x ∂P := setIntegral_condExp hm hf ht
      _ = ∫ x in s, f x ∂P := setIntegral_congr_set he.symm
  · have hg : StronglyMeasurable[m] (P[f | m]) := stronglyMeasurable_condExp
    have hleft : m ≤ m ⊔ nullSets P := le_sup_left
    exact ⟨P[f | m], hg.mono hleft, EventuallyEq.rfl⟩

private theorem ae_disorderTilt (D : Trial) :
    ae (vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s) =
      ae (vectorDisorderBrownianMeasure D.N) := by
  let w := fun z : VectorDisorderBrownianSample D.N =>
    ENNReal.ofReal (vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s z.1)
  change ae ((vectorDisorderBrownianMeasure D.N).withDensity w) = _
  have hw : Measurable w :=
    ((measurable_vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).comp measurable_fst).ennreal_ofReal
  have hwpos (z : VectorDisorderBrownianSample D.N) : w z ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _)
      (vectorMeasureOuterPartition_pos D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)))).ne'
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' hw.aemeasurable (Eventually.of_forall hwpos)).ae_le

private theorem brownianPastRepresentative {n : ℕ} {a : Level} (ha : a < 1)
    (s : Set (VectorDisorderBrownianSample n))
    (hs : MeasurableSet[vectorBrownianFiltration n 1] s)
    (hlater : ∀ r : Level, a < r → ∃ t,
      MeasurableSet[vectorBrownianFiltration n (r : ℝ).toNNReal] t ∧
        s =ᵐ[vectorDisorderBrownianMeasure n] t) :
    ∃ t, MeasurableSet[vectorBrownianFiltration n (a : ℝ).toNNReal] t ∧
      s =ᵐ[vectorDisorderBrownianMeasure n] t := by
  classical
  let P := vectorDisorderBrownianMeasure n
  let F := fun r : Level => vectorBrownianFiltration n (r : ℝ).toNNReal
  let f := s.indicator fun _ => (1 : ℝ)
  have hf : Measurable[vectorBrownianFiltration n 1] f := measurable_const.indicator hs
  have hf₂ : MemLp f 2 P :=
    memLp_indicator_const 2 ((vectorBrownianFiltration n).le _ _ hs) _ (Or.inr (measure_ne_top _ _))
  let g := fun r : Level => conditionalBaseL2 (F r) ((vectorBrownianFiltration n).le _) (hf₂.toLp f)
  have hg : Continuous g := continuous_conditionalBaseL2_of_unitPast f hf hf₂
  have heq (r : Level) (har : a < r) : g r = hf₂.toLp f := by
    obtain ⟨t, ht, hst⟩ := hlater r har
    let k := t.indicator fun _ => (1 : ℝ)
    have hfk : f =ᵐ[P] k := by
      filter_upwards [hst] with z hz
      change s z = t z at hz
      change (if s z then (1 : ℝ) else 0) = if t z then 1 else 0
      simp only [hz]
    have hk : StronglyMeasurable[F r] k := (measurable_const.indicator ht).stronglyMeasurable
    have hki : Integrable k P :=
      (integrable_const _).indicator ((vectorBrownianFiltration n).le _ _ ht)
    apply Lp.ext
    calc
      (g r : VectorDisorderBrownianSample n → ℝ) =ᵐ[P] P[f | F r] :=
        conditionalBaseL2_ae (F r) _ f hf₂
      _ =ᵐ[P] P[k | F r] := condExp_congr_ae hfk
      _ =ᵐ[P] k := EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable ((vectorBrownianFiltration n).le _) hk hki)
      _ =ᵐ[P] f := hfk.symm
      _ =ᵐ[P] hf₂.toLp f := hf₂.coeFn_toLp.symm
  have : (𝓝[Ioi a] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ha⟩
  have hga : g a = hf₂.toLp f :=
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ioi a] a)
      hg.continuousAt.continuousWithinAt tendsto_const_nhds
      (eventuallyEq_of_mem self_mem_nhdsWithin heq)
  have hce : (g a : VectorDisorderBrownianSample n → ℝ) =ᵐ[P] P[f | F a] :=
    conditionalBaseL2_ae (F a) _ f hf₂
  rw [hga] at hce
  refine ⟨{z | P[f | F a] z = 1},
    measurableSet_eq_fun stronglyMeasurable_condExp.measurable measurable_const, ?_⟩
  filter_upwards [hce.symm.trans hf₂.coeFn_toLp] with z hz
  apply propext
  rw [hz]
  by_cases hzS : z ∈ s <;> simp [f, hzS]

private theorem observedPast_mono (D : Trial) : Monotone (observedPast D) := by
  intro a b hab
  unfold observedPast
  refine sup_le_sup_left (iSup_le fun r => ?_) _
  exact le_iSup_of_le (⟨r.val, r.property.trans hab⟩ : {r : Level // r ≤ b}) le_rfl

private theorem augmentedObservedPast_eq (D : Trial) (a : Level)
    (hPast : ∀ q : Level, observedPast D q = brownianPast D q) :
    augmentedPast (physicalLaw D) (observedPast D) a =
      observedPast D a ⊔ nullSets (physicalLaw D) := by
  classical
  by_cases ha : a = 1
  · simp [augmentedPast, ha]
  have ha' : a < (1 : Level) := lt_of_le_of_ne a.property.2 ha
  rw [augmentedPast, ite_eq_right ha]
  apply le_antisymm _ (le_iInf fun r => sup_le_sup_right (observedPast_mono D r.property.le) _)
  intro s hs
  let P := physicalLaw D
  let B := VectorDisorderBrownianSample D.N
  let F := fun r : Level => vectorBrownianFiltration D.N (r : ℝ).toNNReal
  let p : Sample D → B := Prod.fst
  have hrep (r : Level) (har : a < r) :
      ∃ t : Set B, MeasurableSet[F r] t ∧ s =ᵐ[P] p ⁻¹' t := by
    have hr : MeasurableSet[observedPast D r ⊔ nullSets P] s :=
      MeasurableSpace.measurableSet_iInf.mp hs ⟨r, har⟩
    obtain ⟨u, hu, hsu⟩ := (measurableSet_sup_null_iff (observedPast D r) P s).mp hr
    rw [hPast r] at hu
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
    exact ⟨t, ht, hsu⟩
  obtain ⟨s₁, hs₁, hss₁⟩ := hrep 1 ha'
  let Q := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  have hp : MeasurePreserving p P Q :=
    measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hcomp {t u : Set B} (ht : MeasurableSet t) (hu : MeasurableSet u) :
      t =ᵐ[vectorDisorderBrownianMeasure D.N] u ↔ p ⁻¹' t =ᵐ[P] p ⁻¹' u := by
    have hae : ae Q = ae (vectorDisorderBrownianMeasure D.N) := ae_disorderTilt D
    rw [← hae, ← hp.map_eq, ← measure_symmDiff_eq_zero_iff,
      Measure.map_apply hp.measurable (ht.symmDiff hu), preimage_symmDiff,
      measure_symmDiff_eq_zero_iff]
  have hsUnit : MeasurableSet[vectorBrownianFiltration D.N 1] s₁ := by
    change MeasurableSet[vectorBrownianFiltration D.N (((1 : Level) : ℝ).toNNReal)] s₁ at hs₁
    have hone : ((1 : Level) : ℝ).toNNReal = 1 := by
      change (1 : ℝ).toNNReal = 1
      simp
    rwa [hone] at hs₁
  have hs₁m : MeasurableSet s₁ := (vectorBrownianFiltration D.N).le _ _ hs₁
  obtain ⟨t, ht, hst⟩ := brownianPastRepresentative ha' s₁ hsUnit (fun r har => by
    obtain ⟨u, hu, hsu⟩ := hrep r har
    exact ⟨u, hu, (hcomp hs₁m ((vectorBrownianFiltration D.N).le _ _ hu)).mpr
      (hss₁.symm.trans hsu)⟩)
  apply (measurableSet_sup_null_iff (observedPast D a) P s).mpr
  refine ⟨p ⁻¹' t, ?_, hss₁.trans ((hcomp hs₁m ((vectorBrownianFiltration D.N).le _ _ ht)).mp hst)⟩
  rw [hPast a]
  exact MeasurableSpace.measurableSet_comap.mpr ⟨t, ht, rfl⟩

private abbrev elapsedPrefix (D : Trial) (a r : Level) : MeasurableSpace (Sample D) :=
  ⨆ u : {u : Level // a ≤ u ∧ u ≤ r},
    MeasurableSpace.comap (elapsedField D u.val) inferInstance

private theorem elapsedField_comap (D : Trial) (q : Level) :
    MeasurableSpace.comap (elapsedField D q) inferInstance =
      MeasurableSpace.comap (fun z : Sample D => vectorMeasureState D.profile.val D.β
        (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1) inferInstance :=
  (MeasurableSpace.comap_comp (f := @WithLp.ofLp 2 (Fin D.N → ℝ))
    (g := fun z : Sample D => vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)).symm

private theorem elapsedField_le_observedPast (D : Trial) {q r : Level} (hqr : q ≤ r) :
    MeasurableSpace.comap (elapsedField D q) inferInstance ≤ observedPast D r := by
  rw [elapsedField_comap]
  exact le_sup_of_le_right (le_iSup_of_le (⟨q, hqr⟩ : {v : Level // v ≤ r}) le_rfl)

private theorem observedPast_sup_elapsedPrefix (D : Trial) {a r : Level} (har : a ≤ r) :
    observedPast D a ⊔ elapsedPrefix D a r = observedPast D r := by
  apply le_antisymm
  · exact sup_le (observedPast_mono D har)
      (iSup_le fun u => elapsedField_le_observedPast D u.property.2)
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun u => ?_)
    rcases le_total u.val a with hua | hau
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup_of_le ⟨u.val, hua⟩ le_rfl))
    · exact le_sup_of_le_right
        (le_iSup_of_le (⟨u.val, hau, u.property⟩ : {v : Level // a ≤ v ∧ v ≤ r})
          (elapsedField_comap D u.val).ge)

set_option maxHeartbeats 1000000 in
public theorem guardedPredictionPhysicalRestartNative_of_deps : SpinMomentsBracketsStatement → ElapsedPredictionStatement →
    GuardedPredictionPhysicalRestartStatement := by
  classical
  intro hSpin _ D a hN hρ
  let P := physicalLaw D
  let Ω := NullMeasurableSpace (Sample D) P
  have : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let X : ElapsedExperiment D Ω :=
    { law := ⟨P.completion, inferInstance⟩
      sample := fun z => z
      entry := @augmentedPast (Sample D) inferInstance P (observedPast D) a }
  have hPast := (hSpin.1 D hN hρ).1
  have hent : X.entry = observedPast D a ⊔ nullSets P := augmentedObservedPast_eq D a hPast
  have hsamp : Measurable X.sample := fun _ hs => hs.nullMeasurableSet
  have hraw (q : Level) : observedPast D q ≤ (inferInstance : MeasurableSpace (Sample D)) := by
    rw [hPast q]
    exact vectorSpinPast_le D.N _
  have hrawCompleted : observedPast D a ≤ (inferInstance : MeasurableSpace Ω) :=
    (hraw a).trans fun _ hs => hs.nullMeasurableSet
  have hentry : X.entry ≤ (inferInstance : MeasurableSpace Ω) := by
    rw [hent]
    exact sup_le hrawCompleted
      (MeasurableSpace.generateFrom_le fun _ hs => NullMeasurableSet.of_null hs)
  have hfuture : Measurable (X.futureRecord a) := by
    apply Measurable.prodMk _ (measurable_snd.comp hsamp)
    refine Measurable.of_eval fun q => ?_
    have hfield : Measurable (elapsedField D q.val) :=
      Measurable.of_comap_le ((elapsedField_le_observedPast D le_rfl).trans (hraw q.val))
    exact hfield.comp hsamp
  have hm : X.entryPast a = observedPast D a := MeasurableSpace.comap_id
  refine ⟨X, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨hsamp, ?_, ?_, hentry, hfuture, ?_⟩
    · change P.completion.map X.sample = P
      ext s hs
      rw [Measure.map_apply hsamp hs]
      rfl
    · change X.entryPast a ≤ X.entry
      rw [hm, hent]
      exact le_sup_left
    · intro E hE
      change P.completion[elapsedIndicator (X.futureRecord a ⁻¹' E) | X.entry] =ᵐ[P.completion]
        P.completion[elapsedIndicator (X.futureRecord a ⁻¹' E) | X.entryPast a]
      rw [hent, hm]
      apply @condExp_sup_null Ω (observedPast D a) (inferInstance : MeasurableSpace Ω)
        P.completion inferInstance hrawCompleted (hent ▸ hentry)
      exact (integrable_const (1 : ℝ)).indicator (hfuture hE)
  · intro b hab
    change augmentedPast P.completion (fun r => X.entry ⊔ elapsedPrefix D a r) b =
      @augmentedPast (Sample D) inferInstance P (observedPast D) b
    have hjoin (r : Level) (har : a ≤ r) :
        X.entry ⊔ elapsedPrefix D a r ⊔ nullSets P.completion =
          observedPast D r ⊔ nullSets P := by
      have hjoinRaw :
          observedPast D a ⊔ nullSets P ⊔ elapsedPrefix D a r ⊔ nullSets P =
            observedPast D r ⊔ nullSets P := by
        rw [sup_right_comm (observedPast D a) (nullSets P) (elapsedPrefix D a r),
          sup_assoc, sup_idem, observedPast_sup_elapsedPrefix D har]
      let nulls := nullSets P
      exact (congrArg (fun m : MeasurableSpace (Sample D) =>
        m ⊔ elapsedPrefix D a r ⊔ nulls) hent).trans hjoinRaw
    unfold augmentedPast
    split_ifs with hb
    · exact hjoin b hab
    · exact iInf_congr fun r => hjoin r.val (hab.trans r.property.le)

end SKUpper
