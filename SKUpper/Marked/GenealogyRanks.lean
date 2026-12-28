module
public import SKUpper.Marked.GenealogyCharges

public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
  infer_instance

private theorem measurable_freeQuantile (D : Trial) : Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

theorem measurable_choiceAddress (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    Measurable (choiceAddress D T) := by
  apply measurable_fun_sum
  · exact measurable_of_countable _
  · exact measurable_fst.prodMk ((measurable_freeQuantile D).comp measurable_snd)

private theorem legalAddress_fiber {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    {z | legalAddress T (i,z)} = {T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i) := by
  ext z
  rfl

private theorem measurable_legalAddress_fiber {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    MeasurableSet {z | legalAddress T (i,z)} := by
  rw [legalAddress_fiber]
  exact (measurableSet_singleton _).union measurableSet_Ioo

private theorem measurable_legalChoice (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    MeasurableSet {b | legalChoice D T b} := by
  rw [measurableSet_sum_iff]
  constructor
  · exact MeasurableSet.univ
  · change MeasurableSet {z : Fin (v+1) × ℝ |
      z.2 ∈ Ioo 0 (1-D.s) ∧
        (freeQuantile D z.2 = T.level z.1 ∨
          T.level (T.parent z.1) < freeQuantile D z.2 ∧ freeQuantile D z.2 < T.level z.1)}
    have hq : Measurable (fun z : Fin (v+1) × ℝ => freeQuantile D z.2) :=
      (measurable_freeQuantile D).comp measurable_snd
    have hl : Measurable (fun z : Fin (v+1) × ℝ => T.level z.1) :=
      (measurable_of_countable T.level).comp measurable_fst
    have hp : Measurable (fun z : Fin (v+1) × ℝ => T.level (T.parent z.1)) :=
      (measurable_of_countable (T.level ∘ T.parent)).comp measurable_fst
    have hqR := measurable_subtype_coe.comp hq
    have hlR := measurable_subtype_coe.comp hl
    have hpR := measurable_subtype_coe.comp hp
    exact (measurable_snd measurableSet_Ioo).inter
      ((measurableSet_eq_fun hq hl).union ((measurableSet_lt hpR hqR).inter (measurableSet_lt hqR hlR)))

private theorem addressRankMeasure_ae_legal (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    ∀ᵐ b ∂addressRankMeasure D T, legalChoice D T b := by
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i hi
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (measurable_legalChoice D T)).mpr trivial
  · have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hi.aemeasurable (measurable_legalChoice D T)]
    have hm : MeasurableSet {w | legalAddress T (i, freeQuantile D w)} :=
      measurable_freeQuantile D (measurable_legalAddress_fiber T i)
    have hr : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae (s := {w | legalAddress T (i, freeQuantile D w)}) hr,
      ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hz
    exact ⟨hw, hz⟩

private theorem map_rankFiber (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    (((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map
        (fun w => (Sum.inr (i,w) : AddressChoice v))).map (choiceAddress D T) =
      freeMeasure D {T.level i} • Measure.dirac (i, T.level i) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map (fun q => (i,q)) := by
  have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map (measurable_choiceAddress D T) hi]
  change ((freeRanks D.s).restrict ((freeQuantile D) ⁻¹' {z | legalAddress T (i,z)})).map
    ((fun q => (i,q)) ∘ freeQuantile D) = _
  rw [← Measure.map_map hm (measurable_freeQuantile D),
    ← Measure.restrict_map (measurable_freeQuantile D) (measurable_legalAddress_fiber T i)]
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hd : Disjoint ({T.level i} : Set Level) (Ioo (T.level (T.parent i)) (T.level i)) :=
    by simp [disjoint_singleton_left]
  rw [hmap, legalAddress_fiber, Measure.restrict_union hd measurableSet_Ioo,
    Measure.map_add _ _ hm, Measure.restrict_singleton, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]

theorem addressRankMeasure_map (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    (addressRankMeasure D T).map (choiceAddress D T) = addressMeasure D T := by
  have hf := measurable_choiceAddress D T
  unfold addressRankMeasure addressMeasure
  rw [Measure.map_finset_sum' hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf,
    map_rankFiber]
  have hs : 0 ≤ ((outgoingCount T i : ℝ)-1) * cdf D (T.level i) :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast outgoingCount_pos T i)) (Paper.parisiCDF_nonneg _ _)
  rw [vertexCharge, ENNReal.ofReal_add measureReal_nonneg hs, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), add_smul]
  change _ • Measure.dirac (i,T.level i) + (_ • Measure.dirac (i,T.level i) + _) =
    (_ • Measure.dirac (i,T.level i) + _ • Measure.dirac (i,T.level i)) + _
  ac_rfl

theorem addressRankMeasureLaw : AddressRankMeasureStatement := by
  intro D v k T _
  exact ⟨measurable_choiceAddress D T, addressRankMeasure_ae_legal D T, addressRankMeasure_map D T⟩

end SKUpper
