module
public import SKUpper.Definitions.Grafts
public import Paper.ParisiGridScheme

public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
  infer_instance

theorem outgoingCount_pos {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    0 < outgoingCount T i := by
  unfold outgoingCount
  by_cases hi : T.level i < 1
  · obtain ⟨j, hj, hp⟩ := T.continues i hi
    have h : 0 < (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hp⟩⟩
    omega
  · have ht : T.level i = 1 :=
      le_antisymm (show (T.level i : ℝ) ≤ 1 from (T.level i).property.2) (le_of_not_gt hi)
    obtain ⟨a, ha⟩ := T.occupied i ht
    have h : 0 < (Finset.univ.filter (fun a => T.terminal a = i)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    omega

theorem vertexCharge_nonneg (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    0 ≤ vertexCharge D T i := by
  unfold vertexCharge
  have hn : (1 : ℝ) ≤ (outgoingCount T i : ℝ) := by exact_mod_cast outgoingCount_pos T i
  exact add_nonneg measureReal_nonneg
    (mul_nonneg (sub_nonneg.mpr hn) (Paper.parisiCDF_nonneg _ _))

private theorem freeMeasure_Iic (D : Trial) (q : Level) :
    (freeMeasure D).real (Iic q) = cdf D q - D.s :=
  QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s q
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ D.profile.property q.property

private theorem root_atom (D : Trial) : (freeMeasure D).real {0} = cdf D (0 : Level) - D.s := by
  have he : Iic (0 : Level) = {0} := by
    ext x
    exact ⟨fun hx => le_antisymm hx (show (0 : ℝ) ≤ x from x.property.1), fun h => h.le⟩
  rw [← he]
  exact freeMeasure_Iic D 0

private theorem atom_add_open (D : Trial) (a b : Level) (h : a < b) :
    (freeMeasure D).real {b} + (freeMeasure D).real (Ioo a b) = cdf D b - cdf D a := by
  have hs : Disjoint ({b} : Set Level) (Ioo a b) := by simp [disjoint_singleton_left]
  rw [← measureReal_union hs measurableSet_Ioo (measure_ne_top _ _) (measure_ne_top _ _)]
  have hIoc : {b} ∪ Ioo a b = Ioc a b := by
    ext x
    simp only [mem_union, mem_singleton_iff, mem_Ioo, mem_Ioc]
    constructor
    · rintro (rfl | hx)
      · exact ⟨h, le_rfl⟩
      · exact ⟨hx.1, hx.2.le⟩
    · intro hx
      exact (lt_or_eq_of_le hx.2).elim (fun hh => Or.inr ⟨hx.1, hh⟩) Or.inl
  rw [hIoc]
  have hc := measureReal_union (μ := freeMeasure D)
    (Iic_disjoint_Ioc (a := a) (b := a) (c := b) le_rfl) measurableSet_Ioc
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [Iic_union_Ioc_eq_Iic h.le, freeMeasure_Iic, freeMeasure_Iic] at hc
  linarith

private theorem sum_parent_fiber {v k : ℕ} (T : MarkedSkeleton v k) (w : Fin (v+1) → ℝ) :
    (∑ i, ((Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card : ℝ) * w i) =
      ∑ j, if j = 0 then 0 else w (T.parent j) := by
  calc
    _ = ∑ i : Fin (v+1), ∑ j : Fin (v+1), if j ≠ 0 ∧ T.parent j = i then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j = 0
      · simp [h]
      · simp [h, eq_comm]

private theorem sum_label_fiber {v k : ℕ} (T : MarkedSkeleton v k) (w : Fin (v+1) → ℝ) :
    (∑ i, ((Finset.univ.filter (fun a => T.terminal a = i)).card : ℝ) * w i) =
      ∑ a, w (T.terminal a) := by
  calc
    _ = ∑ i : Fin (v+1), ∑ a : Fin k, if T.terminal a = i then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp

theorem sum_outgoingCount_weight {v k : ℕ} (T : MarkedSkeleton v k) (w : Fin (v+1) → ℝ) :
    (∑ i, (outgoingCount T i : ℝ) * w i) =
      (∑ j, if j = 0 then 0 else w (T.parent j)) + ∑ a, w (T.terminal a) := by
  simp only [outgoingCount, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [sum_parent_fiber, sum_label_fiber]

private theorem addressMeasure_real_univ (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    (addressMeasure D T).real univ =
      ∑ i, (vertexCharge D T i +
        (freeMeasure D).real (Ioo (T.level (T.parent i)) (T.level i))) := by
  have h (i : Fin (v+1)) :
      (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map
          (fun q => (i,q))) univ =
        ENNReal.ofReal (vertexCharge D T i) + freeMeasure D (Ioo (T.level (T.parent i)) (T.level i)) := by
    have hm : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, Measure.map_apply hm .univ,
      preimage_univ, Measure.restrict_apply_univ]
  unfold addressMeasure Measure.real
  rw [Measure.finsetSum_apply]
  simp_rw [h]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (vertexCharge_nonneg D T i)]

private theorem charge_add_incoming (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    vertexCharge D T i + (freeMeasure D).real (Ioo (T.level (T.parent i)) (T.level i)) =
      (outgoingCount T i : ℝ) * cdf D (T.level i) -
        if i = 0 then D.s else cdf D (T.level (T.parent i)) := by
  unfold vertexCharge
  by_cases hi : i = 0
  · subst i
    simp only [T.rootLevel, T.rootParent, Ioo_self, measureReal_empty, add_zero, ite_true,
      root_atom]
    ring
  · have h := atom_add_open D _ _ (T.parentEarlier i hi).2
    simp only [hi, ite_false]
    linarith

theorem addressMass : AddressMassStatement := by
  intro D v k T _
  refine ⟨vertexCharge_nonneg D T, ?_⟩
  rw [addressMeasure_real_univ]
  simp_rw [charge_add_incoming, Finset.sum_sub_distrib]
  rw [sum_outgoingCount_weight]
  have hs : (∑ i : Fin (v+1), if i = 0 then D.s else cdf D (T.level (T.parent i))) =
      (∑ i : Fin (v+1), if i = 0 then 0 else cdf D (T.level (T.parent i))) + D.s := by
    calc
      _ = ∑ i : Fin (v+1), ((if i = 0 then 0 else cdf D (T.level (T.parent i))) +
          (if i = 0 then D.s else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = 0 <;> simp [h]
      _ = _ := by simp [Finset.sum_add_distrib]
  have ht : (∑ a, cdf D (T.level (T.terminal a))) = (k : ℝ) := by
    simp [T.ends, cdf, Paper.parisiCDF_eq_one_of_one_le]
  rw [hs, ht]
  ring

end SKUpper
