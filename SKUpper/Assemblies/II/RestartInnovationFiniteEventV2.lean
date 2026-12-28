module
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
import QuantitativePaper.VectorTiltedBrownian
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 600000

@[instance_reducible]
private def elapsedRawPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

private theorem elapsedRawPast_mono {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : Monotone (elapsedRawPast X a) := by
  intro q r hqr
  apply sup_le_sup_left _ X.entry
  refine iSup_le fun u => ?_
  exact le_iSup_of_le ⟨u.val, u.property.1, u.property.2.trans hqr⟩ le_rfl

private theorem elapsedRawPast_le_past {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : elapsedRawPast X a q ≤ X.past a q := by
  change _ ≤ augmentedPast (X.law : Measure Ω) (elapsedRawPast X a) q
  unfold augmentedPast
  split_ifs
  · exact le_sup_left
  · exact le_iInf fun r => (elapsedRawPast_mono X a r.property.le).trans le_sup_left

private theorem elapsedPast_mono {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : Monotone (X.past a) := by
  intro q r hqr
  let completeAt (t : Level) := elapsedRawPast X a t ⊔
    MeasurableSpace.generateFrom {E : Set Ω | (X.law : Measure Ω) E = 0}
  change (if q = 1 then completeAt q else ⨅ t : {t : Level // q < t}, completeAt t.val) ≤
    (if r = 1 then completeAt r else ⨅ t : {t : Level // r < t}, completeAt t.val)
  rcases eq_or_lt_of_le hqr with rfl | hqr
  · exact le_rfl
  · have hq : q ≠ 1 := ne_of_lt (hqr.trans_le (show r ≤ 1 from r.property.2))
    rw [ite_eq_right hq]
    by_cases hr : r = 1
    · rw [ite_eq_left hr]
      exact iInf_le (fun t : {t : Level // q < t} => completeAt t.val) ⟨r, hqr⟩
    · rw [ite_eq_right hr]
      refine le_iInf fun t => ?_
      exact iInf_le (fun u : {u : Level // q < u} => completeAt u.val)
        ⟨t.val, hqr.trans t.property⟩

private def elapsedState {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (q : Level) (ω : Ω) : Field D.N :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal (X.sample ω).1

private theorem elapsedState_measurable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) {a q r : Level} (har : a ≤ r) (hrq : r ≤ q) :
    @Measurable Ω (Field D.N) (elapsedRawPast X a q) inferInstance (elapsedState X r) := by
  have h : @Measurable Ω (Fin D.N → ℝ) (elapsedRawPast X a q) inferInstance
      (fun ω => elapsedField D r (X.sample ω)) := by
    apply Measurable.of_comap_le
    exact (le_iSup (fun u : {u : Level // a ≤ u ∧ u ≤ q} =>
      MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance)
      ⟨r, har, hrq⟩).trans (le_sup_right (a := X.entry))
  exact (WithLp.measurable_toLp 2 _).comp h

private theorem elapsedRawPast_le {D : Trial} {Ω : Type} [m : MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) (q : Level) :
    elapsedRawPast X a q ≤ m := by
  refine sup_le hX.2.2.2.1 (iSup_le fun u => ?_)
  have hv : Measurable (fun z : ({t : Level // a ≤ t} → Fin D.N → ℝ) × Configuration D.N =>
      z.1 ⟨u.val, u.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
  exact (hv.comp hX.2.2.2.2.1).comap_le

private theorem elapsedPast_le_completion {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) (q : Level) :
    X.past a q ≤ NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) := by
  have h (r : Level) : elapsedRawPast X a r ⊔
      MeasurableSpace.generateFrom {E : Set Ω | (X.law : Measure Ω) E = 0} ≤
        NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)) := by
    refine sup_le (fun s hs => (elapsedRawPast_le hX r s hs).nullMeasurableSet) ?_
    exact MeasurableSpace.generateFrom_le fun s hs => NullMeasurableSet.of_null hs
  let completeAt (r : Level) := elapsedRawPast X a r ⊔
    MeasurableSpace.generateFrom {E : Set Ω | (X.law : Measure Ω) E = 0}
  change (if q = 1 then completeAt q else ⨅ t : {t : Level // q < t}, completeAt t.val) ≤ _
  split_ifs with hq
  · exact h q
  · have hq1 : q < 1 := lt_of_le_of_ne (show q ≤ 1 from q.property.2) hq
    exact (iInf_le (fun t : {t : Level // q < t} => completeAt t.val) ⟨1, hq1⟩).trans (h 1)

private def elapsedFiltration {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) :
    Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))) where
  seq q := X.past a (max a q)
  mono' := (elapsedPast_mono X a).comp (monotone_const.max monotone_id)
  le' q := elapsedPast_le_completion hX (max a q)

private def elapsedClamp (a q : Level) (haq : a ≤ q) (t : ℝ) : Level :=
  let z := projIcc (a : ℝ) (q : ℝ) (show (a : ℝ) ≤ q from haq) t
  ⟨z.val, a.property.1.trans z.property.1, z.property.2.trans q.property.2⟩

private theorem elapsedClamp_continuous (a q : Level) (haq : a ≤ q) :
    Continuous (elapsedClamp a q haq) :=
  (continuous_subtype_val.comp continuous_projIcc).subtype_mk _

private theorem elapsedOld_measurable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) :
    @Measurable Ω (Couplings D.N × ℝ) X.entry inferInstance (fun ω => (X.sample ω).1.1) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap ((fun z : Sample D => z.1.1) ∘ X.sample) inferInstance ≤ X.entry
  rw [← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono (le_sup_left : _ ≤ observedPast D a)).trans hX.2.2.1

private def stateAt (D : Trial) (q : Level) (z : VectorDisorderBrownianSample D.N) :
    Field D.N :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z

private def driftAlong (D : Trial) (q : Level) (t : ℝ)
    (z : VectorDisorderBrownianSample D.N) : Field D.N :=
  (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D)).drift
    t.toNNReal z.1 (stateAt D (elapsedClamp 0 q q.property.1 t) z)

private theorem recoverBrownian (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (z : VectorDisorderBrownianSample D.N) :
    disorderVectorBrownian (q : ℝ).toNNReal z =
      (Real.sqrt ((1 - oldTime D) * D.β ^ 2))⁻¹ •
        (stateAt D q z - ∫ t in (0 : ℝ)..(q : ℝ), driftAlong D q t z) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  have hσ : σ ≠ 0 := by
    apply ne_of_gt (Real.sqrt_pos_of_pos (mul_pos ?_ (sq_pos_of_pos D.positiveBeta)))
    simpa [oldTime] using hρ
  have hq : (q : ℝ).toNNReal ≤ 1 := by
    simpa only [← Real.toNNReal_one] using Real.toNNReal_mono q.property.2
  have hstate : stateAt D q z = σ • disorderVectorBrownian (q : ℝ).toNNReal z +
      ∫ t in (0 : ℝ)..(q : ℝ), d.drift t.toNNReal z.1
        (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) t.toNNReal z) := by
    simpa only [stateAt, vectorMeasureState, d, σ, zero_add, Real.coe_toNNReal _ q.property.1] using
      vectorAdditiveState_equation d σ 0 1 (q : ℝ).toNNReal hq z
  have hInt : (∫ t in (0 : ℝ)..(q : ℝ), driftAlong D q t z) =
      ∫ t in (0 : ℝ)..(q : ℝ), d.drift t.toNNReal z.1
        (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) t.toNNReal z) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le q.property.1] at ht
    have hc : ((elapsedClamp 0 q q.property.1 t : Level) : ℝ) = t := by
      change (projIcc (0 : ℝ) (q : ℝ) q.property.1 t : ℝ) = t
      rw [projIcc_of_mem q.property.1 ht]
    change d.drift t.toNNReal z.1
      (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        ((elapsedClamp 0 q q.property.1 t : Level) : ℝ).toNNReal z) = _
    rw [hc]
  change _ = σ⁻¹ • _
  rw [hInt, hstate, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hσ, one_smul]

private theorem stateAt_continuous (D : Trial) (z : VectorDisorderBrownianSample D.N) :
    Continuous (fun r : Level => stateAt D r z) :=
  (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) z).comp
    (continuous_real_toNNReal.comp continuous_subtype_val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem driftAlong_measurable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (y : Ω → VectorDisorderBrownianSample D.N) (q : Level)
    (hg : Measurable (fun ω => (y ω).1))
    (hstate : ∀ r : Level, r ≤ q → Measurable (fun ω => stateAt D r (y ω))) :
    Measurable (fun u : ℝ × Ω => driftAlong D q u.1 (y u.2)) := by
  let clamp := elapsedClamp 0 q q.property.1
  let Y (t : ℝ) (ω : Ω) := stateAt D (clamp t) (y ω)
  have hcont : ∀ ω : Ω, Continuous (fun t : ℝ => Y t ω) := fun ω =>
    (stateAt_continuous D (y ω)).comp (elapsedClamp_continuous 0 q q.property.1)
  have hmeas (t : ℝ) : Measurable (Y t) :=
    hstate (clamp t) (projIcc (0 : ℝ) (q : ℝ) q.property.1 t).property.2
  have hmState : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable hcont hmeas
  have hg' : Measurable (fun u : ℝ × Ω => (y u.2).1) := hg.comp measurable_snd
  have ht : Measurable (fun u : ℝ × Ω => u.1.toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_fst
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  unfold driftAlong
  exact d.measurable.comp (ht.prodMk (hg'.prodMk hmState))

private theorem brownian_measurable_of_state {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (y : Ω → VectorDisorderBrownianSample D.N) (hρ : 0 < D.ρ) (q : Level)
    (hg : Measurable (fun ω => (y ω).1))
    (hstate : ∀ r : Level, r ≤ q → Measurable (fun ω => stateAt D r (y ω))) :
    Measurable (fun ω => disorderVectorBrownian (q : ℝ).toNNReal (y ω)) := by
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  have hmInt : Measurable (fun ω => ∫ t in (0 : ℝ)..(q : ℝ), driftAlong D q t (y ω)) := by
    simp only [intervalIntegral.integral_of_le q.property.1]
    exact (driftAlong_measurable y q hg hstate).stronglyMeasurable.integral_prod_left'.measurable
  have hm : Measurable (fun ω => σ⁻¹ •
      (stateAt D q (y ω) - ∫ t in (0 : ℝ)..(q : ℝ), driftAlong D q t (y ω))) :=
    ((hstate q le_rfl).sub hmInt).const_smul σ⁻¹
  exact (funext fun ω => recoverBrownian D hρ q (y ω)).symm ▸ hm

private theorem elapsedState_measurable_before_entry {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a r : Level} (hX : X.IsCompatible a) (hr : r ≤ a) :
    @Measurable Ω (Field D.N) X.entry inferInstance (elapsedState X r) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap ((fun z : Sample D => stateAt D r z.1) ∘ X.sample) inferInstance ≤ X.entry
  rw [← MeasurableSpace.comap_comp]
  have hraw : MeasurableSpace.comap (fun z : Sample D => stateAt D r z.1) inferInstance ≤
      observedPast D a := by
    exact (le_iSup (fun u : {u : Level // u ≤ a} =>
      MeasurableSpace.comap (fun z : Sample D => stateAt D u.val z.1) inferInstance)
      ⟨r, hr⟩).trans le_sup_right
  exact (MeasurableSpace.comap_mono hraw).trans hX.2.2.1

private theorem elapsedInnovation_adapted {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a : Level} (hX : X.IsCompatible a) (hρ : 0 < D.ρ) :
    StronglyAdapted (elapsedFiltration hX) (X.innovation a) := by
  intro q
  by_cases haq : a ≤ q
  · have hg : @Measurable Ω (Couplings D.N × ℝ) (elapsedRawPast X a q) inferInstance
        (fun ω => (X.sample ω).1.1) := (elapsedOld_measurable hX).mono le_sup_left le_rfl
    have hstate (r : Level) (hr : r ≤ q) :
        @Measurable Ω (Field D.N) (elapsedRawPast X a q) inferInstance (elapsedState X r) := by
      by_cases hra : r ≤ a
      · exact (elapsedState_measurable_before_entry hX hra).mono le_sup_left le_rfl
      · exact elapsedState_measurable X (le_of_not_ge hra) hr
    have hW (r : Level) (hr : r ≤ q) :=
      @brownian_measurable_of_state D Ω (elapsedRawPast X a q) (fun ω => (X.sample ω).1)
        hρ r hg (fun s hs => hstate s (hs.trans hr))
    have hm := ((hW q le_rfl).sub (hW a haq)).mono (elapsedRawPast_le_past X a q) le_rfl
    have hEq : X.innovation a q = fun ω =>
        disorderVectorBrownian (q : ℝ).toNNReal (X.sample ω).1 -
          disorderVectorBrownian (a : ℝ).toNNReal (X.sample ω).1 := by
      funext ω
      unfold ElapsedExperiment.innovation
      rw [max_eq_right haq]
    change StronglyMeasurable[X.past a (max a q)] (X.innovation a q)
    rw [max_eq_right haq, hEq]
    exact hm.stronglyMeasurable
  · have he : X.innovation a q = 0 := by
      funext ω
      simp [ElapsedExperiment.innovation, max_eq_left (le_of_not_ge haq)]
    rw [he]
    exact stronglyMeasurable_const

private theorem elapsedInnovation_increment_hasLaw {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    {X : ElapsedExperiment D Ω} {a q r : Level} (hX : X.IsCompatible a)
    (haq : a ≤ q) (hqr : q ≤ r) :
    HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
      (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
      (X.law : Measure Ω).completion := by
  let Ωc := NullMeasurableSpace Ω (X.law : Measure Ω)
  let K : Ωc → Sample D := X.sample
  have hmeas : Measurable K :=
    fun s hs => (hX.1 hs).nullMeasurableSet
  have hsample : HasLaw K (physicalLaw D) (X.law : Measure Ω).completion := by
    refine ⟨hmeas.aemeasurable, ?_⟩
    apply Measure.ext
    intro s hs
    calc
      _ = (X.law : Measure Ω).completion (K ⁻¹' s) := Measure.map_apply hmeas hs
      _ = (X.law : Measure Ω) (X.sample ⁻¹' s) := rfl
      _ = ((X.law : Measure Ω).map X.sample) s := (Measure.map_apply hX.1 hs).symm
      _ = (physicalLaw D) s := congrArg (fun P : Measure (Sample D) => P s) hX.2.1
  have hfst := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).hasLaw.comp hsample
  have hinc := (hasLaw_disorderVectorBrownianIncrement_tilted (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) (q : ℝ).toNNReal (r : ℝ).toNNReal
    (Real.toNNReal_mono (show (q : ℝ) ≤ r from hqr))).comp hfst
  apply hinc.congr
  apply Eventually.of_forall
  intro ω
  simp only [K, Function.comp_apply, disorderVectorBrownianIncrement, ElapsedExperiment.innovation,
    max_eq_right haq, max_eq_right (haq.trans hqr)]
  abel

open scoped BigOperators Classical

theorem restartInnovationAdaptedLawV2 : RestartInnovationAdaptedLawV2Statement := by
  intro D hρ Ω _ X a hX
  exact ⟨elapsedFiltration hX, fun _ => rfl, elapsedInnovation_adapted hX hρ,
    fun _ _ haq hqr => elapsedInnovation_increment_hasLaw hX haq hqr⟩

theorem restartInnovationBrownianDataV2_of_completedPastIndependence
    (hIndep : RestartInnovationCompletedPastIndependenceV2Statement) :
    RestartInnovationBrownianDataV2Statement := by
  intro D hρ Ω _ X a hX
  obtain ⟨F, hF, hAdapted, hLaw⟩ := restartInnovationAdaptedLawV2 D hρ Ω X a hX
  refine ⟨F, hF, hAdapted, fun q r haq hqr => ⟨hLaw q r haq hqr, ?_⟩⟩
  rw [hF q, max_eq_right haq]
  exact hIndep D hρ Ω X a hX q r haq hqr

def restartEventEntryPiece {Ω S : Type}
    (E : Ω → S → Bool) (selected : S → Bool) : Set Ω :=
  {ω | E ω = selected}

theorem restartEventEntryPieces {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (E : Ω → Configuration D.N → Bool) (hE : X.Event E) :
    (∀ selected, MeasurableSet[X.entry] (restartEventEntryPiece E selected)) ∧
      Pairwise (fun s t => Disjoint (restartEventEntryPiece E s) (restartEventEntryPiece E t)) ∧
      (⋃ selected, restartEventEntryPiece E selected) = univ ∧
      X.eventIndicator E = ∑ selected, (restartEventEntryPiece E selected).indicator
        (X.eventIndicator (fun _ => selected)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro selected
    rw [show restartEventEntryPiece E selected = ⋂ σ, {ω | E ω σ = selected σ} by
      ext ω
      simp only [restartEventEntryPiece, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h σ => congrFun h σ, funext⟩]
    exact MeasurableSet.iInter fun σ => (hE σ) (measurableSet_singleton (selected σ))
  · intro s t hst
    apply Set.disjoint_left.mpr
    intro ω hs ht
    exact hst (hs.symm.trans ht)
  · apply eq_univ_of_forall
    intro ω
    exact mem_iUnion.mpr ⟨E ω, rfl⟩
  · funext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (E ω)]
    · exact (Set.indicator_of_mem (show ω ∈ restartEventEntryPiece E (E ω) from rfl) _).symm
    · intro s _ hs
      exact Set.indicator_of_notMem (show ω ∉ restartEventEntryPiece E s from fun he => hs he.symm) _
    · simp

private theorem restartEntry_le_past {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : X.entry ≤ X.past a q :=
  le_sup_left.trans (elapsedRawPast_le_past X a q)

theorem restartEntryEventProjection {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) :
    X.project a q (X.eventIndicator E) =ᵐ[(X.law : Measure Ω)] fun ω =>
      ∑ selected, (restartEventEntryPiece E selected).indicator
        (X.project a q (X.eventIndicator (fun _ => selected))) ω := by
  classical
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  have : IsFiniteMeasure μ := ⟨show P univ < ∞ from measure_lt_top P univ⟩
  obtain ⟨hentry, _, _, hsplit⟩ := restartEventEntryPieces X E hE
  have hF (s : Configuration D.N → Bool) :
      MeasurableSet[X.past a q] (restartEventEntryPiece E s) :=
    restartEntry_le_past X a q _ (hentry s)
  have hpast := elapsedPast_le_completion hX q
  have hind (s : Configuration D.N → Bool) :
      Integrable (α := Ωc) (X.eventIndicator (fun _ => s)) μ := by
    have hm : Measurable (α := Ωc) (fun ω => (X.sample ω).2) :=
      (measurable_snd.comp hX.1).nullMeasurable.measurable'
    have hs : Measurable (α := Ωc) (X.eventIndicator (fun _ => s)) :=
      (measurable_of_finite (fun σ : Configuration D.N => if s σ then (1 : ℝ) else 0)).comp hm
    refine (integrable_const (1 : ℝ)).mono' hs.aestronglyMeasurable (.of_forall fun ω => ?_)
    by_cases h : s (X.sample ω).2 = true <;> simp [ElapsedExperiment.eventIndicator, h]
  have hInt (s : Configuration D.N → Bool) :
      Integrable (α := Ωc) ((restartEventEntryPiece E s).indicator (X.eventIndicator (fun _ => s))) μ :=
    (hind s).indicator (hpast _ (hF s))
  change μ[X.eventIndicator E | X.past a q] =ᵐ[μ] _
  rw [hsplit]
  refine (condExp_finsetSum (fun s _ => hInt s) (X.past a q)).trans ?_
  have hI (s : Configuration D.N → Bool) :
      μ[(restartEventEntryPiece E s).indicator (X.eventIndicator (fun _ => s)) | X.past a q] =ᵐ[μ]
        (restartEventEntryPiece E s).indicator (μ[X.eventIndicator (fun _ => s) | X.past a q]) :=
    condExp_indicator (hind s) (hF s)
  filter_upwards [ae_all_iff.mpr hI] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun s _ => hω s)

theorem restartEntryPieces_martingale {Ω S : Type} [m : MeasurableSpace Ω] [Fintype S]
    (μ : Measure Ω) (F : Filtration Level m) (A : S → Set Ω) (p : S → Level → Ω → ℝ)
    (hA : ∀ s q, MeasurableSet[F q] (A s)) (hp : ∀ s, Martingale (p s) F μ) :
    Martingale (fun q ω => ∑ s, (A s).indicator (p s q) ω) F μ := by
  classical
  let u (s : S) (q : Level) := (A s).indicator (p s q)
  have hu (s : S) : Martingale (u s) F μ := by
    refine ⟨fun q => ((hp s).stronglyMeasurable q).indicator (hA s q), ?_⟩
    intro q r hqr
    refine (condExp_indicator ((hp s).integrable r) (hA s q)).trans ?_
    filter_upwards [(hp s).condExp_ae_eq hqr] with ω hω
    simp only [u, Set.indicator_apply, hω]
  refine ⟨fun q => Finset.stronglyMeasurable_fun_sum _ (fun s _ => (hu s).stronglyMeasurable q), ?_⟩
  intro q r hqr
  have hsum (t : Level) : (fun ω => ∑ s, u s t ω) = ∑ s, u s t := by
    funext ω
    simp only [Finset.sum_apply]
  change μ[(fun ω => ∑ s, u s r ω) | F q] =ᵐ[μ] fun ω => ∑ s, u s q ω
  rw [hsum r, hsum q]
  refine (condExp_finsetSum (fun s _ => (hu s).integrable r) (F q)).trans ?_
  filter_upwards [ae_all_iff.mpr (fun s => (hu s).condExp_ae_eq hqr)] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun s _ => hω s)

private theorem finiteEntryChoice_sum {Ω S V : Type} [Fintype S] [AddCommMonoid V]
    (select : Ω → S) (f : S → Ω → V) (ω : Ω) :
    (∑ s, ({u | select u = s} : Set Ω).indicator (f s) ω) = f (select ω) ω := by
  classical
  rw [Finset.sum_eq_single (select ω)]
  · exact Set.indicator_of_mem (show ω ∈ {u | select u = select ω} from rfl) _
  · intro s _ hs
    exact Set.indicator_of_notMem (show ω ∉ {u | select u = s} from fun he => hs he.symm) _
  · simp

private theorem restartEntryChoice_martingale {Ω S : Type} [m : MeasurableSpace Ω] [Fintype S]
    (μ : Measure Ω) (F : Filtration Level m) (select : Ω → S) (p : S → Level → Ω → ℝ)
    (hA : ∀ s q, MeasurableSet[F q] {ω | select ω = s})
    (hp : ∀ s, Martingale (p s) F μ) :
    Martingale (fun q ω => p (select ω) q ω) F μ := by
  have heq : (fun q ω => ∑ s, ({u | select u = s} : Set Ω).indicator (p s q) ω) =
      (fun q ω => p (select ω) q ω) :=
    funext fun q => funext (finiteEntryChoice_sum select (fun s => p s q))
  rw [← heq]
  exact restartEntryPieces_martingale μ F (fun s => {ω | select ω = s}) p hA hp

private theorem restartEntryChoice_predictable {Ω S : Type} [m : MeasurableSpace Ω] [Fintype S]
    {V : Type} [NormedAddCommGroup V] (F : Filtration Level m)
    (select : Ω → S) (ζ : S → Level → Ω → V)
    (hA : ∀ s, MeasurableSet[F ⊥] {ω | select ω = s})
    (hζ : ∀ s, IsStronglyPredictable F (ζ s)) :
    IsStronglyPredictable F (fun q ω => ζ (select ω) q ω) := by
  classical
  let sel (v : Level × Ω) := select v.2
  have hP (s : S) : MeasurableSet[F.predictable] {u | sel u = s} := by
    let A : Set Ω := {ω | select ω = s}
    have hEq : {u | sel u = s} = ({⊥} : Set Level) ×ˢ A ∪ Set.Ioi ⊥ ×ˢ A := by
      ext u
      by_cases h : u.1 = ⊥
      · simp [A, sel, h]
      · have ht : (⊥ : Level) < u.1 := bot_lt_iff_ne_bot.mpr h
        simp [A, sel, h, ht]
    rw [hEq]
    exact (measurableSet_predictable_singleton_bot_prod (𝓕 := F) (hA s)).union
      (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := (⊥ : Level)) (hA s))
  have heq : Function.uncurry (fun q ω => ζ (select ω) q ω) =
      fun u : Level × Ω => ∑ s, ({v | sel v = s} : Set (Level × Ω)).indicator
        (Function.uncurry (ζ s)) u :=
    funext fun u => (finiteEntryChoice_sum sel (fun s => Function.uncurry (ζ s)) u).symm
  unfold IsStronglyPredictable
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ (fun s _ => (hζ s).indicator (hP s))

private theorem restartEntryChoice_memLp {Ω S V : Type} [MeasurableSpace Ω] [Fintype S]
    [NormedAddCommGroup V] (μ : Measure Ω) (select : Ω → S) (f : S → Ω → V)
    (hA : ∀ s, MeasurableSet {ω | select ω = s}) (hf : ∀ s, MemLp (f s) 2 μ) :
    MemLp (fun ω => f (select ω) ω) 2 μ := by
  classical
  have heq : (fun ω => f (select ω) ω) =
      fun ω => ∑ s, ({u | select u = s} : Set Ω).indicator (f s) ω :=
    funext fun ω => (finiteEntryChoice_sum select f ω).symm
  rw [heq]
  exact memLp_finsetSum _ (fun s _ => (hf s).indicator (hA s))

theorem restartEntryHasEventInnovation {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (brownian : RestartInnovationBrownianDataV2Statement) (hρ : 0 < D.ρ)
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E)
    (p : (Configuration D.N → Bool) → Level → Ω → ℝ)
    (ζ : (Configuration D.N → Bool) → Level → Ω → Field D.N)
    (hInv : ∀ s, X.HasEventInnovation a (fun _ => s) (p s) (ζ s)) :
    X.HasEventInnovation a E (fun q ω => p (E ω) q ω) (fun q ω => ζ (E ω) q ω) := by
  classical
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  let W := X.innovation a
  obtain ⟨F, hF, hW, hLaw⟩ := brownian D hρ Ω X a hX
  have hEntry (s : Configuration D.N → Bool) : MeasurableSet[X.entry] {ω | E ω = s} :=
    (restartEventEntryPieces X E hE).1 s
  have hA (s : Configuration D.N → Bool) (q : Level) : MeasurableSet[F q] {ω | E ω = s} := by
    rw [hF]
    exact restartEntry_le_past X a _ _ (hEntry s)
  have hconst (s : Configuration D.N → Bool) :
      IsStronglyPredictable F (ζ s) ∧
      MemLp (α := Level × Ωc) (Function.uncurry (ζ s)) 2 ((elapsedMeasure a 1).prod μ) ∧
      Martingale (p s) F μ ∧
      Martingale (fun q ω => (p s q ω)^2 - ∫ r in (a : ℝ)..(max a q : Level),
        ‖ζ s (projIcc 0 1 zero_le_one r) ω‖^2) F μ ∧
      ∀ i : Fin D.N,
        Martingale (fun q ω => p s q ω * W q ω i - ∫ r in (a : ℝ)..(max a q : Level),
          ζ s (projIcc 0 1 zero_le_one r) ω i) F μ := by
    obtain ⟨_, _, G, hG, _, _, hPred, hLp, hM, hSq, hCross⟩ := hInv s
    have he : G = F := Filtration.ext (funext fun q => (hG q).trans (hF q).symm)
    subst G
    exact ⟨hPred, hLp, hM, hSq, hCross⟩
  refine ⟨?_, ?_, F, hF, hW, hLaw, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    filter_upwards [restartEntryEventProjection X a q hX E hE,
      ae_all_iff.mpr (fun s => (hInv s).1 q hq)] with ω hProj hP
    exact (hP (E ω)).trans ((finiteEntryChoice_sum E
      (fun s => X.project a q (X.eventIndicator (fun _ => s))) ω).symm.trans hProj.symm)
  · filter_upwards [ae_all_iff.mpr (fun s => (hInv s).2.1)] with ω hCont
    exact hCont (E ω)
  · exact restartEntryChoice_predictable F E ζ (fun s => hA s ⊥) (fun s => (hconst s).1)
  · exact restartEntryChoice_memLp ((elapsedMeasure a 1).prod μ)
      (fun u : Level × Ωc => E u.2) (fun s => Function.uncurry (ζ s))
      (fun s => measurable_snd (F.le ⊥ _ (hA s ⊥))) (fun s => (hconst s).2.1)
  · exact restartEntryChoice_martingale μ F E p hA (fun s => (hconst s).2.2.1)
  · exact restartEntryChoice_martingale μ F E
      (fun s q ω => (p s q ω)^2 - ∫ r in (a : ℝ)..(max a q : Level),
        ‖ζ s (projIcc 0 1 zero_le_one r) ω‖^2) hA (fun s => (hconst s).2.2.2.1)
  · intro i
    exact restartEntryChoice_martingale μ F E
      (fun s q ω => p s q ω * W q ω i - ∫ r in (a : ℝ)..(max a q : Level),
        ζ s (projIcc 0 1 zero_le_one r) ω i) hA (fun s => (hconst s).2.2.2.2 i)

private theorem restartEntryChoice_project {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E)
    (f : (Configuration D.N → Bool) → Ω → ℝ)
    (hf : ∀ s, Integrable (f s) (X.law : Measure Ω).completion) :
    X.project a q (fun ω => f (E ω) ω) =ᵐ[(X.law : Measure Ω)]
      fun ω => X.project a q (f (E ω)) ω := by
  classical
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  have hA (s : Configuration D.N → Bool) : MeasurableSet[X.past a q] {ω | E ω = s} :=
    restartEntry_le_past X a q _ ((restartEventEntryPieces X E hE).1 s)
  have hm := elapsedPast_le_completion hX q
  have hsplit : (fun ω => f (E ω) ω) =
      ∑ s, ({u | E u = s} : Set Ω).indicator (f s) := by
    funext ω
    simp only [Finset.sum_apply]
    exact (finiteEntryChoice_sum E f ω).symm
  change μ[(fun ω => f (E ω) ω) | X.past a q] =ᵐ[μ] fun ω => μ[f (E ω) | X.past a q] ω
  rw [hsplit]
  refine (condExp_finsetSum (fun s _ => (hf s).indicator (hm _ (hA s))) (X.past a q)).trans ?_
  have hcond (s : Configuration D.N → Bool) :
      μ[({u | E u = s} : Set Ω).indicator (f s) | X.past a q] =ᵐ[μ]
        ({u | E u = s} : Set Ω).indicator (μ[f s | X.past a q]) :=
    condExp_indicator (hf s) (hA s)
  have hall : ∀ᵐ ω : Ωc ∂μ, ∀ s : Configuration D.N → Bool,
      μ[({u | E u = s} : Set Ω).indicator (f s) | X.past a q] ω =
        ({u | E u = s} : Set Ω).indicator (μ[f s | X.past a q]) ω :=
    ae_all_iff.mpr (fun s => hcond s)
  refine hall.mono fun ω hω => ?_
  let g (s : Configuration D.N → Bool) : Ωc → ℝ :=
    μ[({u | E u = s} : Set Ω).indicator (f s) | X.past a q]
  change (∑ s, g s) ω = _
  calc
    _ = ∑ s, g s ω := Finset.sum_apply ω Finset.univ g
    _ = ∑ s, ({u | E u = s} : Set Ω).indicator (μ[f s | X.past a q]) ω :=
      Finset.sum_congr rfl (fun s _ => hω s)
    _ = _ := finiteEntryChoice_sum E (fun s => μ[f s | X.past a q]) ω

private theorem restartSpinFunction_integrable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (hX : Measurable X.sample) (f : Configuration D.N → ℝ) :
    Integrable (fun ω => f (X.sample ω).2) (X.law : Measure Ω).completion := by
  classical
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  have : IsFiniteMeasure μ := ⟨show P univ < ∞ from measure_lt_top P univ⟩
  have hspin : Measurable (α := Ωc) (fun ω => (X.sample ω).2) :=
    (measurable_snd.comp hX).nullMeasurable.measurable'
  have hf := (measurable_of_finite f).comp hspin
  refine (integrable_const (μ := μ) (∑ σ, ‖f σ‖)).mono' hf.aestronglyMeasurable
    (.of_forall fun ω => ?_)
  exact Finset.single_le_sum (fun σ _ => norm_nonneg (f σ)) (Finset.mem_univ (X.sample ω).2)

private theorem restartEntryChoice_covariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) (i : Fin D.N) :
    X.eventCovariance a q E i =ᵐ[(X.law : Measure Ω)] fun ω =>
      X.eventCovariance a q (fun _ => E ω) i ω := by
  have hp : X.project a q (X.eventIndicator E) =ᵐ[(X.law : Measure Ω)]
      fun ω => X.project a q (X.eventIndicator (fun _ => E ω)) ω :=
    restartEntryChoice_project X a q hX E hE (fun s => X.eventIndicator (fun _ => s))
      (fun s => restartSpinFunction_integrable X hX.1 (fun σ => if s σ then 1 else 0))
  have hcross :
      X.project a q (fun ω => X.eventIndicator E ω * X.spinCoordinate i ω) =ᵐ[(X.law : Measure Ω)]
        fun ω => X.project a q (fun u => X.eventIndicator (fun _ => E ω) u * X.spinCoordinate i u) ω :=
    restartEntryChoice_project X a q hX E hE
      (fun s ω => X.eventIndicator (fun _ => s) ω * X.spinCoordinate i ω)
      (fun s => restartSpinFunction_integrable X hX.1
        (fun σ => (if s σ then 1 else 0) * (Paper.spinSign (σ i) / Real.sqrt D.N)))
  filter_upwards [hp, hcross] with ω hp hcross
  simp only [ElapsedExperiment.eventCovariance, hp, hcross]

private theorem restartConstantCovariance_integrable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (s : Configuration D.N → Bool) (i : Fin D.N) :
    Integrable (X.eventCovariance a q (fun _ => s) i) (X.law : Measure Ω).completion := by
  let P := (X.law : Measure Ω)
  let Ωc := NullMeasurableSpace Ω P
  let μ : Measure Ωc := P.completion
  have hbounded : ∀ᵐ ω ∂μ, ‖X.spinCoordinate i ω‖ ≤ (Real.sqrt D.N)⁻¹ := .of_forall fun ω => by
    simp [ElapsedExperiment.spinCoordinate, norm_div, Real.norm_eq_abs, Paper.abs_spinSign,
      abs_of_nonneg (Real.sqrt_nonneg _), one_div]
  have hcond : ∀ᵐ ω ∂μ, ‖X.project a q (X.spinCoordinate i) ω‖ ≤ (Real.sqrt D.N)⁻¹ :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := X.past a q) hbounded
  unfold ElapsedExperiment.eventCovariance
  exact integrable_condExp.sub
    (integrable_condExp.mul_bdd integrable_condExp.aestronglyMeasurable hcond)

private theorem restartEntryChoice_project_covariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a z r : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E) (i : Fin D.N) :
    X.project a z (X.eventCovariance a r E i) =ᵐ[(X.law : Measure Ω)] fun ω =>
      X.project a z (X.eventCovariance a r (fun _ => E ω) i) ω :=
  (condExp_congr_ae (m := X.past a z) (μ := (X.law : Measure Ω).completion)
    (restartEntryChoice_covariance X a r hX E hE i)).trans
    (restartEntryChoice_project X a z hX E hE
      (fun s => X.eventCovariance a r (fun _ => s) i)
      (fun s => restartConstantCovariance_integrable X a r s i))

theorem restartEntryHasStrictFutureScore {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (hX : X.IsCompatible a)
    (E : Ω → Configuration D.N → Bool) (hE : X.Event E)
    (p : (Configuration D.N → Bool) → Level → Ω → ℝ)
    (ζ : (Configuration D.N → Bool) → Level → Ω → Field D.N)
    (hScore : ∀ s, X.HasStrictFutureScore a b (fun _ => s) (p s) (ζ s)) :
    X.HasStrictFutureScore a b E (fun q ω => p (E ω) q ω) (fun q ω => ζ (E ω) q ω) := by
  classical
  choose C J hCm hJm hC hJ hScore using hScore
  let C' (u : Level × Ω) := C (E u.2) u
  let J' (u : Level × Level × Ω) := J (E u.2.2) u
  have hA (s : Configuration D.N → Bool) : MeasurableSet {ω | E ω = s} :=
    hX.2.2.2.1 _ ((restartEventEntryPieces X E hE).1 s)
  have hC'm : Measurable C' := by
    rw [show C' = fun u : Level × Ω => ∑ s, ({v : Level × Ω | E v.2 = s}).indicator (C s) u
      from funext fun u => (finiteEntryChoice_sum (fun v : Level × Ω => E v.2) C u).symm]
    exact Finset.measurable_fun_sum _ (fun s _ => (hCm s).indicator (measurable_snd (hA s)))
  have hJ'm : Measurable J' := by
    rw [show J' = fun u : Level × Level × Ω => ∑ s,
      ({v : Level × Level × Ω | E v.2.2 = s}).indicator (J s) u
      from funext fun u => (finiteEntryChoice_sum (fun v : Level × Level × Ω => E v.2.2) J u).symm]
    exact Finset.measurable_fun_sum _ (fun s _ => (hJm s).indicator (measurable_snd.snd (hA s)))
  refine ⟨C', J', hC'm, hJ'm, ?_, ?_, ?_⟩
  · intro q haq i
    filter_upwards [ae_all_iff.mpr (fun s => hC s q haq i),
      restartEntryChoice_covariance X a q hX E hE i] with ω hh he
    exact (hh (E ω)).trans he.symm
  · intro z r haz hzr i
    filter_upwards [ae_all_iff.mpr (fun s => hJ s z r haz hzr i),
      restartEntryChoice_project_covariance X a z r hX E hE i] with ω hh he
    exact (hh (E ω)).trans he.symm
  · filter_upwards [ae_all_iff.mpr hScore] with u hu
    exact hu (E u.2)

theorem restartInnovationFiniteEventScoreV2_of_deps
    (indep : RestartInnovationCompletedPastIndependenceV2Statement)
    (constant : RestartInnovationConstantFiniteEventV2Statement) :
    RestartInnovationFiniteEventScoreStatement := by
  intro D hN hρ hFinite Ω _ X a b hab hX E hE
  have hbrown := restartInnovationBrownianDataV2_of_completedPastIndependence indep
  have hh := constant hbrown D hN hρ hFinite Ω X a b hab hX
  choose p ζ hInv hScore using hh
  exact ⟨fun q ω => p (E ω) q ω, fun q ω => ζ (E ω) q ω,
    restartEntryHasEventInnovation hbrown hρ X a hX E hE p ζ hInv,
    restartEntryHasStrictFutureScore X a b hX E hE p ζ hScore⟩

end SKUpper
