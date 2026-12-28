module
public import SKUpper.Definitions.Addresses
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Statements.III.TaggedCumulantSumsParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

private local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
  infer_instance

private theorem outgoingCount_pos {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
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

private theorem vertexCharge_nonneg {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) : 0 ≤ vertexCharge D T i := by
  unfold vertexCharge
  have hn : (1 : ℝ) ≤ (outgoingCount T i : ℝ) := by exact_mod_cast outgoingCount_pos T i
  exact add_nonneg measureReal_nonneg
    (mul_nonneg (sub_nonneg.mpr hn) (Paper.parisiCDF_nonneg _ _))

private theorem freeMeasure_Iic (D : Trial) (q : Level) :
    (freeMeasure D).real (Iic q) = cdf D q - D.s :=
  QuantitativeFollowup.parisiFreeMeasure_real_cdf D.profile.val D.s q
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ D.profile.property q.property

private theorem root_atom (D : Trial) :
    (freeMeasure D).real {0} = cdf D (0 : Level) - D.s := by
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

private theorem charge_add_incoming (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v + 1)) :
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

private theorem sum_parent_fiber {v k : ℕ} (T : MarkedSkeleton v k) (w : Fin (v + 1) → ℝ) :
    (∑ i, ((Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card : ℝ) * w i) =
      ∑ j, if j = 0 then 0 else w (T.parent j) := by
  calc
    _ = ∑ i : Fin (v + 1), ∑ j : Fin (v + 1),
          if j ≠ 0 ∧ T.parent j = i then w i else 0 := by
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

private theorem sum_label_fiber {v k : ℕ} (T : MarkedSkeleton v k) (w : Fin (v + 1) → ℝ) :
    (∑ i, ((Finset.univ.filter (fun a => T.terminal a = i)).card : ℝ) * w i) =
      ∑ a, w (T.terminal a) := by
  calc
    _ = ∑ i : Fin (v + 1), ∑ a : Fin k,
          if T.terminal a = i then w i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp

private theorem sum_outgoingCount_weight {v k : ℕ} (T : MarkedSkeleton v k)
    (w : Fin (v + 1) → ℝ) :
    (∑ i, (outgoingCount T i : ℝ) * w i) =
      (∑ j, if j = 0 then 0 else w (T.parent j)) + ∑ a, w (T.terminal a) := by
  simp only [outgoingCount, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [sum_parent_fiber, sum_label_fiber]

private theorem ascend_shift {v k : ℕ} (T : MarkedSkeleton v k)
    (j : Fin (v + 1)) (h : ℕ) :
    ascend T j (h + 1) = ascend T (T.parent j) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
      change T.parent (ascend T j (h + 1)) = T.parent (ascend T (T.parent j) h)
      exact congrArg T.parent ih

private theorem ascend_root {v k : ℕ} (T : MarkedSkeleton v k) (h : ℕ) :
    ascend T (0 : Fin (v + 1)) h = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [ascend, ih, T.rootParent]

private theorem ascend_depth_bound {v k : ℕ} (T : MarkedSkeleton v k) :
    ∀ (j i : Fin (v + 1)) (h : ℕ), ascend T j h = i → i ≠ 0 → h + i.val ≤ j.val := by
  intro j i h
  induction h generalizing j i with
  | zero =>
      intro he hi
      simp [ascend] at he
      subst i
      omega
  | succ h ih =>
      intro he hi
      have he' : T.parent (ascend T j h) = i := by
        simpa [ascend] using he
      have ha : ascend T j h ≠ 0 := by
        intro hz
        apply hi
        calc
          i = T.parent (ascend T j h) := he'.symm
          _ = 0 := by rw [hz, T.rootParent]
      have hlt : i.val < (ascend T j h).val := by
        have hlt' := (T.parentEarlier (ascend T j h) ha).1
        change (T.parent (ascend T j h)).val < (ascend T j h).val at hlt'
        rw [he'] at hlt'
        exact hlt'
      have hb := ih j (ascend T j h) rfl ha
      omega

private theorem onAncestry_parent_iff {v k : ℕ} (T : MarkedSkeleton v k)
    {i j : Fin (v + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
    onAncestry T i j ↔ i = j ∨ onAncestry T i (T.parent j) := by
  constructor
  · rintro ⟨h, hh, he⟩
    cases h with
    | zero =>
        left
        simpa [ascend] using he.symm
    | succ h =>
        right
        refine ⟨h, ?_, ?_⟩
        · omega
        · rw [← ascend_shift T j h]
          exact he
  · rintro (rfl | ⟨h, hh, he⟩)
    · exact ⟨0, by omega, by simp [ascend]⟩
    · have hbound := ascend_depth_bound T (T.parent j) i h he hi
      have hparent := (T.parentEarlier j hj).1
      have hparentVal : (T.parent j).val < j.val := by
        change (T.parent j).val < j.val at hparent
        exact hparent
      have hval : 0 < i.val := by
        have hne : i.val ≠ 0 := by
          intro hz
          apply hi
          exact Fin.ext hz
        omega
      refine ⟨h + 1, ?_, ?_⟩
      · omega
      · rw [ascend_shift T j h]
        exact he

private theorem onAncestry_not_root {v k : ℕ} (T : MarkedSkeleton v k)
    {i : Fin (v + 1)} (hi : i ≠ 0) : ¬ onAncestry T i 0 := by
  rintro ⟨h, hh, he⟩
  apply hi
  exact he.symm.trans (ascend_root T h)

private theorem onAncestry_not_parent {v k : ℕ} (T : MarkedSkeleton v k)
    {i : Fin (v + 1)} (hi : i ≠ 0) : ¬ onAncestry T i (T.parent i) := by
  rintro ⟨h, hh, he⟩
  have hb := ascend_depth_bound T (T.parent i) i h he hi
  have hlt := (T.parentEarlier i hi).1
  change (T.parent i).val < i.val at hlt
  omega

private theorem addressMeasure_real_ancestry {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    (addressMeasure D T).real {z | onAncestry T i z.1} =
      ∑ j : Fin (v + 1), if onAncestry T i j then
        vertexCharge D T j + (freeMeasure D).real (Ioo (T.level (T.parent j)) (T.level j)) else 0 := by
  classical
  let E : Set (Fin (v + 1) × Level) := {z | onAncestry T i z.1}
  let S : Set (Fin (v + 1)) := {j | onAncestry T i j}
  have hS : MeasurableSet S := Set.toFinite S |>.measurableSet
  have hE : MeasurableSet E := by
    change MeasurableSet (Prod.fst ⁻¹' S)
    exact hS.preimage measurable_fst
  have hmap (j : Fin (v + 1)) : Measurable (fun q : Level => (j, q)) :=
    measurable_const.prodMk measurable_id
  have hpre (j : Fin (v + 1)) :
      (fun q : Level => (j, q)) ⁻¹' E =
        if onAncestry T i j then Set.univ else ∅ := by
    by_cases hj : onAncestry T i j <;> simp [E, hj]
  have hterm (j : Fin (v + 1)) :
      (ENNReal.ofReal (vertexCharge D T j) • Measure.dirac (j, T.level j) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent j)) (T.level j))).map
          (fun q => (j, q))) E =
      if onAncestry T i j then
        ENNReal.ofReal (vertexCharge D T j) +
          (freeMeasure D) (Ioo (T.level (T.parent j)) (T.level j)) else 0 := by
    by_cases hj : onAncestry T i j
    · rw [Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (by simpa [E] using hj), smul_eq_mul,
        Measure.map_apply (hmap j) hE, Measure.restrict_apply (by measurability), hpre j]
      simp [E, hj]
    · rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
        smul_eq_mul, Measure.map_apply (hmap j) hE,
        Measure.restrict_apply (by measurability), hpre j]
      simp [E, hj]
  have hfiniteTerm (j : Fin (v + 1)) : IsFiniteMeasure
      (ENNReal.ofReal (vertexCharge D T j) • Measure.dirac (j, T.level j) +
        ((freeMeasure D).restrict (Ioo (T.level (T.parent j)) (T.level j))).map
          (fun q => (j, q))) := by
    refine ⟨?_⟩
    rw [Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      Measure.map_apply (hmap j) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    apply ENNReal.add_lt_top.mpr
    constructor
    · exact ENNReal.mul_lt_top (by simp) (by simp)
    · exact measure_lt_top (freeMeasure D) _
  unfold addressMeasure Measure.real
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun j hj => by
    letI := hfiniteTerm j
    exact measure_ne_top _ _)]
  rw [Finset.sum_congr rfl]
  intro j hj
  rw [hterm j]
  by_cases h : onAncestry T i j
  · simp only [if_pos h, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.toReal_ofReal (vertexCharge_nonneg D T j), Measure.real]
  · simp [h]

private theorem ancestry_charge_sum {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    {i : Fin (v + 1)} (hi : i ≠ 0) :
    (addressMeasure D T).real {z | onAncestry T i z.1} =
      (subtreeLabelCount T i : ℝ) - cdf D (T.level (T.parent i)) := by
  classical
  let A : Fin (v + 1) → Prop := fun j => onAncestry T i j
  have hroot : ¬ A 0 := onAncestry_not_root T hi
  have hbase : ¬ A (T.parent i) := onAncestry_not_parent T hi
  have hself : A i := by
    exact ⟨0, by omega, by simp [ascend]⟩
  have hcharges :
      (∑ j : Fin (v + 1), if A j then
        vertexCharge D T j + (freeMeasure D).real (Ioo (T.level (T.parent j)) (T.level j)) else 0) =
      (∑ j, if A j then (outgoingCount T j : ℝ) * cdf D (T.level j) else 0) -
        ∑ j, if A j then cdf D (T.level (T.parent j)) else 0 := by
    calc
      _ = ∑ j : Fin (v + 1), if A j then
            (outgoingCount T j : ℝ) * cdf D (T.level j) - cdf D (T.level (T.parent j)) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases ha : A j
          · have hj0 : j ≠ 0 := by
              intro hzero
              apply hroot
              simpa [hzero] using ha
            simp only [if_pos ha]
            rw [charge_add_incoming]
            simp [hj0]
          · simp [ha]
      _ = ∑ j : Fin (v + 1),
          ((if A j then (outgoingCount T j : ℝ) * cdf D (T.level j) else 0) -
            (if A j then cdf D (T.level (T.parent j)) else 0)) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases ha : A j <;> simp [ha]
      _ = _ := by rw [Finset.sum_sub_distrib]
  have hweight :
      (∑ j : Fin (v + 1), if A j then (outgoingCount T j : ℝ) * cdf D (T.level j) else 0) =
        (∑ j, if j = 0 then 0 else if A (T.parent j) then
          cdf D (T.level (T.parent j)) else 0) +
          ∑ a : Fin k, if A (T.terminal a) then cdf D (T.level (T.terminal a)) else 0 := by
    have hw : (∑ j : Fin (v + 1), (outgoingCount T j : ℝ) *
        (if A j then cdf D (T.level j) else 0)) =
        (∑ j, if j = 0 then 0 else if A (T.parent j) then
          cdf D (T.level (T.parent j)) else 0) +
          ∑ a : Fin k, if A (T.terminal a) then cdf D (T.level (T.terminal a)) else 0 := by
      simpa [A] using sum_outgoingCount_weight T (fun j =>
        if A j then cdf D (T.level j) else 0)
    calc
      _ = ∑ j : Fin (v + 1), (outgoingCount T j : ℝ) *
          (if A j then cdf D (T.level j) else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases ha : A j <;> simp [ha]
      _ = _ := hw
  have hparentBoundary :
      (∑ j : Fin (v + 1), if j = 0 then 0 else if A (T.parent j) then
        cdf D (T.level (T.parent j)) else 0) + cdf D (T.level (T.parent i)) =
      ∑ j, if A j then cdf D (T.level (T.parent j)) else 0 := by
    have hpoint : ∀ j : Fin (v + 1),
        (if j = 0 then 0 else if A (T.parent j) then
          cdf D (T.level (T.parent j)) else 0) +
          (if j = i then cdf D (T.level (T.parent i)) else 0) =
        (if A j then cdf D (T.level (T.parent j)) else 0) := by
      intro j
      by_cases hj0 : j = 0
      · subst j
        have h0i : (0 : Fin (v + 1)) ≠ i := by
          intro h
          exact hi h.symm
        simp [hroot, h0i]
      · by_cases hji : j = i
        · subst j
          simp [hself, hbase, hi]
        · have hiff := onAncestry_parent_iff T hi hj0
          have hji' : i ≠ j := by simpa [eq_comm] using hji
          have hiff' : A j ↔ A (T.parent j) := by
            simpa [A, hji'] using hiff
          by_cases ha : A j
          · have hp : A (T.parent j) := (hiff.mp ha).resolve_left hji'
            simp [hj0, hji, ha, hp]
          · have hp : ¬ A (T.parent j) := by
              intro hp
              exact ha ((hiff'.mpr hp))
            simp [hj0, hji, ha, hp]
    have hsum :
        (∑ j : Fin (v + 1), (if j = 0 then 0 else if A (T.parent j) then
          cdf D (T.level (T.parent j)) else 0)) +
          (∑ j : Fin (v + 1), (if j = i then cdf D (T.level (T.parent i)) else 0)) =
          (∑ j : Fin (v + 1), (if A j then cdf D (T.level (T.parent j)) else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j
    have hsingle : (∑ j : Fin (v + 1), if j = i then cdf D (T.level (T.parent i)) else 0) =
        cdf D (T.level (T.parent i)) := by simp
    simpa [hsingle] using hsum
  have hlabels :
      (∑ a : Fin k, if A (T.terminal a) then cdf D (T.level (T.terminal a)) else 0) =
        (subtreeLabelCount T i : ℝ) := by
    simp [subtreeLabelCount, A, T.ends, cdf, Paper.parisiCDF_eq_one_of_one_le]
  rw [addressMeasure_real_ancestry]
  rw [hcharges, hweight, hlabels]
  linarith [hparentBoundary]

public theorem taggedCumulantSumsOutsidePartnerCancellation_of_deps :
    AddressMassStatement → FieldClusterDegreeStatement →
      TaggedCumulantSumsOutsidePartnerCancellationStatement := by
  intro _haddress _hcluster
  constructor
  · intro D v k T i hi
    exact ancestry_charge_sum D T hi
  · intro D v k T q inside hq hinside hparent
    classical
    have hqInterior : (T.level q : ℝ) < 1 := by
      simpa [physicalInterior] using hq.2
    let children : Finset (Fin (v + 1)) :=
      Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = q)
    let outside : Finset (Fin (v + 1)) :=
      Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = q ∧ j ≠ inside)
    have hterminal : (Finset.univ.filter (fun a : Fin k => T.terminal a = q)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _ hta
      have h1 : (T.level q : ℝ) = 1 := by
        rw [← hta, T.ends]
        norm_num
      linarith
    have houtgoing : outgoingCount T q = children.card := by
      unfold outgoingCount
      simp [children, hterminal]
    have hinsideMem : inside ∈ children := by
      simp [children, hinside, hparent]
    have houtsideEq : outside = children.erase inside := by
      ext j
      simp [outside, children, and_assoc, and_left_comm, and_comm]
    have houtsideCard : outside.card + 1 = outgoingCount T q := by
      rw [houtsideEq, Finset.card_erase_of_mem hinsideMem, houtgoing]
      have hpos : 0 < children.card := Finset.card_pos.mpr ⟨inside, hinsideMem⟩
      omega
    have hgapSum : outsideChildGap D T q inside = (outside.card : ℝ) * cdf D (T.level q) := by
      unfold outsideChildGap
      change Finset.sum outside (fun j =>
        (subtreeLabelCount T j : ℝ) - strictSubtreeCharge D T j) = _
      calc
        _ = Finset.sum outside (fun _ => cdf D (T.level q)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ≠ 0 ∧ T.parent j = q ∧ j ≠ inside := by
            simpa [outside, and_assoc] using hj
          have hs : strictSubtreeCharge D T j =
              (subtreeLabelCount T j : ℝ) - cdf D (T.level (T.parent j)) :=
            ancestry_charge_sum D T hj'.1
          rw [hs, hj'.2.1]
          ring
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have houtsideCast : (outside.card : ℝ) + 1 = (outgoingCount T q : ℝ) := by
      exact_mod_cast houtsideCard
    have hd : outsideChildGap D T q inside =
        ((outgoingCount T q : ℝ) - 1) * cdf D (T.level q) := by
      rw [hgapSum]
      have hc : (outside.card : ℝ) = (outgoingCount T q : ℝ) - 1 := by linarith
      rw [hc]
    change outsideChildGap D T q inside =
        ((outgoingCount T q : ℝ) - 1) * cdf D (T.level q) ∧
      2 * (outsideChildGap D T q inside - vertexCharge D T q) =
        -2 * (freeMeasure D).real {T.level q} ∧
      ∀ w : ℝ,
        (2 * (vertexCharge D T q - outsideChildGap D T q inside)) * w =
          (2 * (freeMeasure D).real {T.level q}) * w
    refine ⟨hd, ?_⟩
    constructor
    · rw [hd]
      unfold vertexCharge
      ring
    · intro w
      rw [hd]
      unfold vertexCharge
      ring

end SKUpper
