module
public import SKUpper.Definitions.Partitions
public import QuantitativeFollowup.SupportingPrintedFreeQuantile

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace SKUpper.Geometry

theorem endpointWidth_pos (D : Trial) : 0 < endpointWidth D.N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _

theorem bottomWidth_pos (D : Trial) (hρ : 0 < D.ρ) :
    0 < bottomWidth D.N D.ρ := by
  have hT := endpointWidth_pos D
  unfold bottomWidth bandScale hardStart
  positivity

theorem bandScale_pos (D : Trial) (hρ : 0 < D.ρ) :
    0 < bandScale D.N D.ρ := by
  have hT := endpointWidth_pos D
  unfold bandScale hardStart
  positivity

def hardFirstParentIndices (D : Trial) (μ : Profile D.s) (cuts : CutData) : List ℕ :=
  (List.range ⌈(1-D.s)/endpointWidth D.N⌉₊).filter
    (fun j => decide (0 < (firstParentRanks D μ cuts j).real univ))

theorem hardFirstParentIndices_nodup (D : Trial) (μ : Profile D.s) (cuts : CutData) :
    (hardFirstParentIndices D μ cuts).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem firstParentRanks_zero_of_outside (D : Trial) (μ : Profile D.s) (cuts : CutData)
    (j : ℕ) (hj : ⌈(1-D.s)/endpointWidth D.N⌉₊ ≤ j) :
    firstParentRanks D μ cuts j = 0 := by
  apply Measure.restrict_eq_zero.mpr
  unfold freeRanks
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have he : {w | ⌊w / endpointWidth D.N⌋₊ = j ∧
      ¬increasingBlock (atProfile D μ) j ∧ freeQuantile D w ∈ cuts.retained} ∩
      Ioo 0 (1-D.s) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨⟨hJ, _, _⟩, hw0, hw⟩
    have hw' : w/endpointWidth D.N < (1-D.s)/endpointWidth D.N :=
      div_lt_div_of_pos_right hw (endpointWidth_pos D)
    have hbound : ⌊w/endpointWidth D.N⌋₊ < ⌈(1-D.s)/endpointWidth D.N⌉₊ := by
      rw [Nat.lt_ceil]
      exact (Nat.floor_le (div_nonneg hw0.le (endpointWidth_pos D).le)).trans_lt hw'
    exact (hJ ▸ hbound).not_ge hj
  rw [he, measure_empty]

theorem mem_hardFirstParentIndices (D : Trial) (μ : Profile D.s) (cuts : CutData) (j : ℕ) :
    j ∈ hardFirstParentIndices D μ cuts ↔ 0 < (firstParentRanks D μ cuts j).real univ := by
  simp only [hardFirstParentIndices, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  by_contra! hj
  rw [firstParentRanks_zero_of_outside D μ cuts j hj] at hp
  simp [Measure.real] at hp

theorem retained_branches (D : Trial) (μ : Profile D.s) (cuts : CutData) :
    retainedConstant D μ cuts + retainedIncreasing D μ cuts =
      (freeMeasure D).restrict cuts.retained := by
  let f := freeQuantile D
  let rank := fun w : ℝ => ⌊w / endpointWidth D.N⌋₊
  let A : Set ℕ := {j | increasingBlock (atProfile D μ) j}
  let M := f ⁻¹' cuts.retained
  let Q := rank ⁻¹' A
  have hf : Measurable f :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hr : Measurable rank := Nat.measurable_floor.comp (measurable_id.div_const _)
  have hQ : MeasurableSet Q := hr (Set.to_countable A).measurableSet
  have hM : MeasurableSet M := hf cuts.retainedBorel
  have hdis : Disjoint (Qᶜ ∩ M) (Q ∩ M) := disjoint_compl_left.mono inter_subset_left inter_subset_left
  have hcover : (Qᶜ ∩ M) ∪ (Q ∩ M) = M := by
    ext w
    simp only [mem_union, mem_inter_iff, mem_compl_iff]
    tauto
  have hmap : (freeRanks D.s).map f = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  change ((freeRanks D.s).restrict (Qᶜ ∩ M)).map f +
    ((freeRanks D.s).restrict (Q ∩ M)).map f = _
  rw [← Measure.map_add _ _ hf, ← Measure.restrict_union hdis (hQ.inter hM), hcover,
    ← Measure.restrict_map hf cuts.retainedBorel, hmap]

theorem retainedConstant_sum_parents (D : Trial) (μ : Profile D.s) (cuts : CutData) :
    retainedConstant D μ cuts =
      ((hardFirstParentIndices D μ cuts).map fun j =>
        (firstParentRanks D μ cuts j).map (freeQuantile D)).sum := by
  let f := freeQuantile D
  let rank := fun w : ℝ => ⌊w / endpointWidth D.N⌋₊
  let P : ℕ → Prop := fun j => ¬increasingBlock (atProfile D μ) j
  let A := {w | P (rank w) ∧ f w ∈ cuts.retained}
  let F := fun j => {w | rank w = j ∧ P j ∧ f w ∈ cuts.retained}
  let m := freeRanks D.s
  let parents := hardFirstParentIndices D μ cuts
  let part := fun j => (firstParentRanks D μ cuts j).map f
  have hf : Measurable f :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hr : Measurable rank := Nat.measurable_floor.comp (measurable_id.div_const _)
  have hB (j : ℕ) : MeasurableSet (F j) := by
    change MeasurableSet ((rank ⁻¹' {j}) ∩ ({_w | P j} ∩ (f ⁻¹' cuts.retained)))
    exact (hr (measurableSet_singleton _)).inter
      ((show MeasurableSet ({_w : ℝ | P j}) by by_cases h : P j <;> simp [h]).inter
        (hf cuts.retainedBorel))
  have hdis : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hn
    rw [Set.disjoint_left]
    rintro w ⟨hi, _, _⟩ ⟨hj, _, _⟩
    exact hn (hi.symm.trans hj)
  have hCover : A = ⋃ j : ℕ, F j := by
    ext w
    rw [mem_iUnion]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨rank w, rfl, h1, h2⟩
    · rintro ⟨j, hj, h1,h2⟩
      exact ⟨hj.symm ▸ h1, h2⟩
  have htotal : retainedConstant D μ cuts = Measure.sum part := by
    change (m.restrict A).map f = Measure.sum part
    rw [hCover, Measure.restrict_iUnion hdis hB, Measure.map_sum hf.aemeasurable]
    rfl
  have hpzero (j : ℕ) (hj : j ∉ parents) : part j = 0 := by
    have hnot := (mem_hardFirstParentIndices D μ cuts j).not.mp hj
    have hfin : firstParentRanks D μ cuts j univ ≠ ∞ := by
      apply ne_of_lt
      calc
        firstParentRanks D μ cuts j univ ≤ m univ := Measure.restrict_le_self _
        _ < ∞ := by simp [m, freeRanks]
    have hmass : firstParentRanks D μ cuts j univ = 0 := by
      have hr0 : (firstParentRanks D μ cuts j).real univ = 0 :=
        le_antisymm (le_of_not_gt hnot) ENNReal.toReal_nonneg
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr0
      exact hr0.resolve_right hfin
    have he : firstParentRanks D μ cuts j = 0 := Measure.measure_univ_eq_zero.mp hmass
    simp [part, he]
  have hsplit := Measure.sum_add_sum_compl (↑parents.toFinset : Set ℕ) part
  have hz : (Measure.sum fun (j : ↥((↑parents.toFinset : Set ℕ)ᶜ)) => part j) = 0 := by
    have he : (fun (j : ↥((↑parents.toFinset : Set ℕ)ᶜ)) => part j) = fun _ => 0 := by
      funext j
      exact hpzero j (fun h => j.property (List.mem_toFinset.mpr h))
    rw [he, Measure.sum_zero]
  rw [hz, add_zero] at hsplit
  have hfinsum := Measure.sum_coe_finset parents.toFinset part
  refine htotal.trans (hsplit.symm.trans (hfinsum.trans ?_))
  change (parents.toFinset.1.map part).sum = _
  rw [List.toFinset_val, List.dedup_eq_self.mpr (hardFirstParentIndices_nodup D μ cuts)]
  rfl

end SKUpper.Geometry
