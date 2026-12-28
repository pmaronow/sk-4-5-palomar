module
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 600000

private theorem completedEventRepresentative {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (G : MeasurableSpace Ω) {S : Set Ω}
    (hS : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}] S) :
    ∃ T : Set Ω, MeasurableSet[G] T ∧ S =ᵐ[P] T := by
  have hle : G ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0} ≤
      eventuallyMeasurableSpace G (ae P) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hU =>
      ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hU⟩)
  exact hle S hS

private theorem indep_augmented_of_continuous_right {Ω : Type}
    [m : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) [IsFiniteMeasure P]
    (G : Level → MeasurableSpace Ω) (hG : ∀ t, G t ≤ m)
    (f : Level → Ω → Field n) (hf : ∀ t, Measurable (f t))
    {q r : Level} (hqr : q < r)
    (hc : ∀ ω, ContinuousAt (fun t => f t ω) q)
    (hraw : ∀ t, q < t → t < r → Indep ((inferInstance : MeasurableSpace (Field n)).comap (f t))
      (G t) P) :
    Indep ((inferInstance : MeasurableSpace (Field n)).comap (f q))
      (augmentedPast P G q) P.completion := by
  let mc : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Pc : @Measure Ω mc := P.completion
  let : @IsFiniteMeasure Ω mc Pc := ⟨measure_lt_top P univ⟩
  let completeAt (t : Level) := G t ⊔ MeasurableSpace.generateFrom {S : Set Ω | P S = 0}
  have hm : m ≤ mc := le_eventuallyMeasurableSpace
  have hfc (t : Level) : Measurable[mc] (f t) := (hf t).mono hm le_rfl
  have hpast (t : Level) (ht : q < t) : @augmentedPast Ω m P G q ≤ completeAt t := by
    have hq : q ≠ 1 := ne_of_lt (hqr.trans_le (show r ≤ 1 from r.property.2))
    change (if q = 1 then completeAt q else ⨅ u : {u : Level // q < u}, completeAt u.val) ≤ _
    rw [ite_eq_right hq]
    exact iInf_le (fun u : {u : Level // q < u} => completeAt u.val) ⟨t, ht⟩
  change @Indep Ω _ (@augmentedPast Ω m P G q) mc Pc
  refine (Indep_iff _ _ _).2 fun U S hU hS => ?_
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hU
  have hclosed : completeAt r ≤ mc :=
    sup_le ((hG r).trans hm) (MeasurableSpace.generateFrom_le fun _ hz =>
      NullMeasurableSet.of_null hz)
  have hSc : MeasurableSet[mc] S := hclosed S (hpast r hqr S hS)
  have hmap (t : Level) (ht : q < t) (htr : t < r) :
      (Pc.restrict S).map (f t) = Pc S • Pc.map (f t) := by
    obtain ⟨T, hT, he⟩ := @completedEventRepresentative Ω m P (G t) S (hpast t ht S hS)
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply (hfc t) hB, Measure.restrict_apply (hfc t hB),
      Measure.smul_apply, Measure.map_apply (hfc t) hB]
    change P (f t ⁻¹' B ∩ S) = P S * P (f t ⁻¹' B)
    have he' : f t ⁻¹' B ∩ S =ᵐ[P] f t ⁻¹' B ∩ T := by
      filter_upwards [he] with ω hω
      change (ω ∈ f t ⁻¹' B ∧ ω ∈ S) = (ω ∈ f t ⁻¹' B ∧ ω ∈ T)
      rw [hω]
    rw [measure_congr he', measure_congr he, mul_comm]
    exact (Indep_iff _ _ _).1 (hraw t ht htr) _ _
      (MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩) hT
  have hmapq : (Pc.restrict S).map (f q) = Pc S • Pc.map (f q) := by
    let : IsFiniteMeasure (Pc S • Pc.map (f q)) :=
      (Pc.map (f q)).smul_finite (measure_lt_top Pc S).ne
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    let L := 𝓝[>] q
    let : L.NeBot := nhdsGT_neBot_of_exists_gt ⟨r, hqr⟩
    have hlim (Q : @Measure Ω mc) [IsFiniteMeasure Q] :
        Tendsto (fun t => ∫ ω, φ (f t ω) ∂Q) L (𝓝 (∫ ω, φ (f q ω) ∂Q)) :=
      tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
        (.of_forall fun t => (φ.continuous.measurable.comp (hfc t)).aestronglyMeasurable)
        (.of_forall fun t => .of_forall fun ω => φ.norm_coe_le_norm (f t ω))
        (integrable_const _) (.of_forall fun ω =>
          ((φ.continuous.continuousAt.comp (hc ω)).tendsto).mono_left nhdsWithin_le_nhds)
    have hleft := hlim (Pc.restrict S)
    have hright := (tendsto_const_nhds (x := (Pc S).toReal)).mul (hlim Pc)
    have hfactor (t : Level) (ht : q < t) (htr : t < r) :
        (∫ ω, φ (f t ω) ∂(Pc.restrict S)) = (Pc S).toReal * ∫ ω, φ (f t ω) ∂Pc := by
      rw [← integral_map (hfc t).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
        hmap t ht htr, integral_smul_measure,
        integral_map (hfc t).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
      rfl
    have hlt : ∀ᶠ t in L, q < t := eventually_mem_nhdsWithin (s := Ioi q) (a := q)
    have hle : ∀ᶠ t in L, t < r := by
      have h : ∀ᶠ t in 𝓝 q, t < r := Iio_mem_nhds hqr
      exact h.filter_mono nhdsWithin_le_nhds
    have heq : (fun t => ∫ ω, φ (f t ω) ∂(Pc.restrict S)) =ᶠ[L]
        (fun t => (Pc S).toReal * ∫ ω, φ (f t ω) ∂Pc) := by
      filter_upwards [hlt, hle] with t ht htr using hfactor t ht htr
    have hlimq := tendsto_nhds_unique_of_eventuallyEq hleft hright heq
    rw [integral_map (hfc q).aemeasurable φ.continuous.measurable.aestronglyMeasurable,
      integral_smul_measure,
      integral_map (hfc q).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    exact hlimq
  have hfinal := congrArg (fun Q : Measure (Field n) => Q A) hmapq
  rw [Measure.map_apply (hfc q) hA, Measure.restrict_apply (hfc q hA),
    Measure.smul_apply, Measure.map_apply (hfc q) hA] at hfinal
  exact hfinal.trans (mul_comm _ _)

@[instance_reducible] def restartRawPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  X.entry ⊔ ⨆ u : {u : Level // a ≤ u ∧ u ≤ q},
    MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance

def RestartInnovationRawPastIndependenceV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (Ω : Type) [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level), X.IsCompatible a →
    ∀ q r : Level, a ≤ q → q < r →
      Indep (MeasurableSpace.comap (fun ω => X.innovation a r ω - X.innovation a q ω) inferInstance)
        (restartRawPast X a q) (X.law : Measure Ω)

theorem restartInnovationCompletedPastIndependenceV2_of_raw
    (hraw : RestartInnovationRawPastIndependenceV2Statement) :
    RestartInnovationCompletedPastIndependenceV2Statement := by
  intro D hρ Ω m X a hX q r haq hqr
  rcases eq_or_lt_of_le hqr with rfl | hqr
  · let P := (X.law : Measure Ω)
    let mc : MeasurableSpace Ω := @NullMeasurableSpace.instMeasurableSpace Ω m P
    let Pc : @Measure Ω mc := P.completion
    let : @IsProbabilityMeasure Ω mc Pc := ⟨@measure_univ Ω m P _⟩
    have hzero : (fun ω => @ElapsedExperiment.innovation D Ω m X a q ω -
        @ElapsedExperiment.innovation D Ω m X a q ω) =
        fun _ : Ω => (0 : Field D.N) := funext fun _ => sub_self _
    change @Indep Ω ((inferInstance : MeasurableSpace (Field D.N)).comap
      (fun ω => @ElapsedExperiment.innovation D Ω m X a q ω -
        @ElapsedExperiment.innovation D Ω m X a q ω)) (@ElapsedExperiment.past D Ω m X a q) mc Pc
    rw [hzero, bot_unique ((measurable_const (a := (0 : Field D.N)) :
      Measurable[⊥] (fun _ : Ω => (0 : Field D.N))).comap_le)]
    exact indep_bot_left _
  · let f (t : Level) (ω : Ω) := X.innovation a r ω - X.innovation a t ω
    have hG (t : Level) : restartRawPast X a t ≤ m := by
      refine sup_le hX.2.2.2.1 (iSup_le fun u => ?_)
      have hv : Measurable (fun z : ({v : Level // a ≤ v} → Fin D.N → ℝ) × Configuration D.N =>
          z.1 ⟨u.val, u.property.1⟩) := (measurable_pi_apply _).comp measurable_fst
      exact (hv.comp hX.2.2.2.2.1).comap_le
    have hv (t : Level) : Measurable (X.innovation a t) :=
      ((measurable_disorderVectorBrownian _).comp (measurable_fst.comp hX.1)).sub
        ((measurable_disorderVectorBrownian _).comp (measurable_fst.comp hX.1))
    have hpath (ω : Ω) : Continuous (fun t => X.innovation a t ω) := by
      unfold ElapsedExperiment.innovation
      exact ((continuous_disorderVectorBrownian (X.sample ω).1).comp
        (continuous_real_toNNReal.comp (continuous_subtype_val.comp
          (continuous_const.max continuous_id)))).sub continuous_const
    refine indep_augmented_of_continuous_right (X.law : Measure Ω) (restartRawPast X a)
      hG f (fun t => (hv r).sub (hv t)) hqr
      (fun ω => (continuous_const.sub (hpath ω)).continuousAt) ?_
    intro t hqt htr
    exact hraw D hρ Ω X a hX t r (haq.trans hqt.le) htr

end SKUpper
