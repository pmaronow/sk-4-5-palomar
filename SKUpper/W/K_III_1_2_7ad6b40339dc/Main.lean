module
public import SKUpper.Statements.III.CompensatedSourceParts
import QuantitativeFollowup.VectorDeficitFirstVariation
import QuantitativeFollowup.FreeMeasureContact

noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper

private theorem floor_mem (D : Trial) : D.s ∈ Icc (0 : ℝ) 1 :=
  ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩

private theorem free_finite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite _ _

private theorem free_cdf (D : Trial) (q : Level) :
    (freeMeasure D).real (Iic q) = cdf D q - D.s :=
  parisiFreeMeasure_real_cdf D.profile.val D.s q (floor_mem D) D.profile.property q.property

private theorem free_root (D : Trial) :
    cdf D (0 : Level) - (freeMeasure D).real ({0} : Set Level) = D.s := by
  have h : Iic (0 : Level) = {0} := by
    ext q
    exact ⟨fun hq => le_antisymm hq (Subtype.coe_le_coe.mp q.property.1),
      fun hq => (mem_singleton_iff.mp hq).le⟩
  have hc := free_cdf D 0
  rw [h] at hc
  linarith

private theorem cdf_one (D : Trial) : cdf D (1 : Level) = 1 :=
  Paper.parisiCDF_eq_one_of_one_le D.profile.val le_rfl

private theorem vertex_formula {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    vertexCharge D T i = (outgoingCount T i : ℝ) * cdf D (T.level i) -
      (cdf D (T.level i) - (freeMeasure D).real {T.level i}) := by
  unfold vertexCharge
  ring

private theorem vertex_terminal {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) (hi : T.level i = 1) :
    vertexCharge D T i = (outgoingCount T i : ℝ) -
      (D.profile.val : Measure Level).real (Iio (T.level i)) := by
  let μ : Measure Level := D.profile.val
  have hsplit : (ENNReal.ofReal D.s • Measure.dirac (0 : Level)) + freeMeasure D = μ :=
    root_add_parisiFreeMeasure D.profile.val D.s (floor_mem D) D.profile.property
  have h01 : (0 : Level) ≠ 1 := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have hatom : μ {1} = freeMeasure D {1} := by
    rw [← hsplit, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply]
    simp [h01]
  have hpartition : Iio (1 : Level) ∪ {1} = univ := by
    ext q
    simp only [mem_union, mem_Iio, mem_singleton_iff, mem_univ, iff_true]
    exact lt_or_eq_of_le (Subtype.coe_le_coe.mp q.property.2)
  have hdis : Disjoint (Iio (1 : Level)) {1} := by
    simp [Set.disjoint_singleton_right]
  have hsum := measureReal_union (μ := μ) hdis (measurableSet_singleton (1 : Level))
  have htotal : μ.real univ = 1 := by simp [μ, Measure.real]
  have hatom' : μ.real {1} = (freeMeasure D).real {1} := congrArg ENNReal.toReal hatom
  rw [hpartition, htotal, hatom'] at hsum
  rw [vertex_formula, hi, cdf_one]
  change (outgoingCount T i : ℝ) * 1 - (1 - (freeMeasure D).real {1}) =
    (outgoingCount T i : ℝ) - μ.real (Iio 1)
  linarith

private theorem outgoing_pos {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    1 ≤ outgoingCount T i := by
  unfold outgoingCount
  have hle : T.level i ≤ 1 := Subtype.coe_le_coe.mp (T.level i).property.2
  rcases lt_or_eq_of_le hle with h | h
  · obtain ⟨j, hj, hp⟩ := T.continues i h
    have hp' : 0 < (Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj, hp]⟩
    omega
  · obtain ⟨a, ha⟩ := T.occupied i h
    have hp' : 0 < (Finset.univ.filter (fun a => T.terminal a = i)).card :=
      Finset.card_pos.mpr ⟨a, by simp [ha]⟩
    omega

private theorem structural_nonneg {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) :
    0 ≤ ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast outgoing_pos T i))
    (Paper.parisiCDF_nonneg _ _)

private theorem charge_nonneg {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : 0 ≤ vertexCharge D T i :=
  add_nonneg measureReal_nonneg (structural_nonneg D T i)

private theorem open_free_mass (D : Trial) {a b : Level} (hab : a < b) :
    (freeMeasure D).real (Ioo a b) =
      cdf D b - cdf D a - (freeMeasure D).real {b} := by
  let _ := free_finite D
  have h₁ := measureReal_union (μ := freeMeasure D)
    (Iic_disjoint_Ioc le_rfl : Disjoint (Iic a) (Ioc a b)) measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hab.le, free_cdf, free_cdf] at h₁
  have h₂ := measureReal_union (μ := freeMeasure D)
    (show Disjoint (Ioo a b) {b} by simp [Set.disjoint_singleton_right])
    (measurableSet_singleton b)
  have hs : Ioo a b ∪ {b} = Ioc a b := by
    ext x
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro (⟨hx, hx'⟩ | rfl)
      · exact ⟨hx, hx'.le⟩
      · exact ⟨hab, le_rfl⟩
    · rintro ⟨hx, hx'⟩
      rcases lt_or_eq_of_le hx' with h | rfl
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr rfl
  rw [hs] at h₂
  linarith

private theorem sum_outgoing_cdf {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    (∑ i, (outgoingCount T i : ℝ) * cdf D (T.level i)) =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ 0), cdf D (T.level (T.parent j))) + k := by
  classical
  have fibers {α : Type} (A : Finset α) (f : α → Fin (v+1)) :
      (∑ i : Fin (v+1), (((A.filter (fun a => f a = i)).card : ℕ) : ℝ) * cdf D (T.level i)) =
        ∑ a ∈ A, cdf D (T.level (f a)) := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := A) (t := Finset.univ) (g := f) (fun _ _ => Finset.mem_univ _)
      (fun a => cdf D (T.level (f a)))
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ a ∈ A.filter (fun a => f a = i), cdf D (T.level i) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
  unfold outgoingCount
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have hfilter (i : Fin (v+1)) :
      Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i) =
        (Finset.univ.filter (fun j => j ≠ 0)).filter (fun j => T.parent j = i) :=
    (Finset.filter_filter _ _ _).symm
  simp only [hfilter]
  rw [fibers _ T.parent, fibers Finset.univ T.terminal]
  have h1 : cdf D 1 = 1 := cdf_one D
  simp [T.ends, h1]

private theorem address_mass : AddressMassStatement := by
  intro D v k T _
  refine ⟨charge_nonneg D T, ?_⟩
  let _ := free_finite D
  let edge (i : Fin (v+1)) := Ioo (T.level (T.parent i)) (T.level i)
  have hclosed : (addressMeasure D T).real univ =
      ∑ i, (vertexCharge D T i + (freeMeasure D).real (edge i)) := by
    unfold addressMeasure Measure.real
    simp only [Measure.finsetSum_apply, Measure.add_apply,
      Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    have he (i : Fin (v+1)) :
        (((freeMeasure D).restrict (edge i)).map (fun q : Level => (i,q))) univ =
          freeMeasure D (edge i) := by
      have hf : Measurable (fun q : Level => (i, q)) := measurable_const.prodMk measurable_id
      rw [Measure.map_apply hf MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]
    simp only [show ∀ i : Fin (v+1), Ioo (T.level (T.parent i)) (T.level i) = edge i from
      fun _ => rfl, he]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.toReal_ofReal (charge_nonneg D T i)]
    · intro i _
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top _ _⟩
  have hpoint (i : Fin (v+1)) :
      vertexCharge D T i + (freeMeasure D).real (edge i) =
        (outgoingCount T i : ℝ) * cdf D (T.level i) -
          if i = 0 then D.s else cdf D (T.level (T.parent i)) := by
    rw [vertex_formula]
    by_cases hi : i = 0
    · subst i
      simp only [T.rootParent, T.rootLevel, edge, Ioo_self, measureReal_empty, add_zero,
        ite_true, free_root]
    · rw [ite_eq_right hi, open_free_mass D (T.parentEarlier i hi).2]
      ring
  rw [hclosed, Finset.sum_congr rfl (fun i _ => hpoint i), Finset.sum_sub_distrib,
    sum_outgoing_cdf]
  have hrest :
      (∑ i : Fin (v+1), (if i = 0 then D.s else cdf D (T.level (T.parent i)))) =
        D.s + ∑ i ∈ Finset.univ.filter (fun i => i ≠ 0), cdf D (T.level (T.parent i)) := by
    rw [Finset.sum_ite]
    simp [Finset.filter_eq']
  rw [hrest]
  ring

private theorem choice_measurable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    Measurable (choiceAddress D T) :=
  (measurable_of_countable _).sumElim
    (measurable_fst.prodMk ((parisiFreeQuantile_measurable _ _).comp measurable_snd))

private theorem address_ranks : AddressRankMeasureStatement := by
  intro D v k T _
  have hchoice := choice_measurable D T
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  let A (i : Fin (v+1)) : Set Level := {T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)
  have hA (i) : MeasurableSet (A i) := (measurableSet_singleton _).union measurableSet_Ioo
  have hstruct (i) : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
    measurable_inr.comp (measurable_const.prodMk measurable_id)
  have hlegal : MeasurableSet {b : AddressChoice v | legalChoice D T b} := by
    apply measurableSet_sum_iff.mpr
    refine ⟨MeasurableSet.univ, ?_⟩
    have he : Sum.inr ⁻¹' {b : AddressChoice v | legalChoice D T b} =
        Prod.snd ⁻¹' Ioo 0 (1-D.s) ∩
          ⋃ i : Fin (v+1), {i} ×ˢ (freeQuantile D ⁻¹' A i) := by
      ext x
      rcases x with ⟨i,w⟩
      simp [legalChoice, legalAddress, A]
    rw [he]
    exact (measurable_snd measurableSet_Ioo).inter
      (MeasurableSet.iUnion fun i => (measurableSet_singleton _).prod (hQ (hA i)))
  refine ⟨hchoice, ?_, ?_⟩
  · unfold addressRankMeasure
    apply ae_finsetSum_measure_iff.mpr
    intro i _
    apply ae_add_measure_iff.mpr
    constructor
    · exact Measure.ae_smul_measure ((ae_dirac_iff (a := Sum.inl i) hlegal).mpr trivial) _
    · rw [ae_map_iff (hstruct i).aemeasurable hlegal]
      have hm : {w : ℝ | legalAddress T (i, freeQuantile D w)} = freeQuantile D ⁻¹' A i := by rfl
      rw [hm]
      filter_upwards [ae_restrict_mem (hQ (hA i)),
        ae_restrict_of_ae (ae_restrict_mem (μ := volume) (s := Ioo 0 (1-D.s)) measurableSet_Ioo)]
        with w hw hdom
      exact ⟨hdom, hw⟩
  · unfold addressRankMeasure addressMeasure
    rw [Measure.map_finset_sum' hchoice.aemeasurable]
    apply Finset.sum_congr rfl
    intro i _
    have hm : {w : ℝ | legalAddress T (i, freeQuantile D w)} = freeQuantile D ⁻¹' A i := by rfl
    have hsplit : (freeMeasure D).restrict (A i) =
        (freeMeasure D) {T.level i} • Measure.dirac (T.level i) +
          (freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i)) := by
      unfold A
      rw [Measure.restrict_union (by simp [Set.disjoint_singleton_left])
        measurableSet_Ioo, Measure.restrict_singleton]
    have hqmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
      parisiFreeQuantile_printed_open_map _ _
    have hprod : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
    rw [Measure.map_add _ _ hchoice, Measure.map_smul _ hchoice.aemeasurable, Measure.map_dirac' hchoice,
      Measure.map_map hchoice (hstruct i), hm]
    change _ + (((freeRanks D.s).restrict (freeQuantile D ⁻¹' A i)).map
      ((fun q : Level => (i,q)) ∘ freeQuantile D)) = _
    rw [← Measure.map_map hprod hQ, ← Measure.restrict_map hQ (hA i), hqmap, hsplit,
      Measure.map_add _ _ hprod, Measure.map_smul _ hprod.aemeasurable, Measure.map_dirac' hprod, ← add_assoc]
    simp only [choiceAddress]
    rw [← add_smul]
    change (ENNReal.ofReal _ + (freeMeasure D) {T.level i}) • _ + _ = _
    rw [vertexCharge, ENNReal.ofReal_add measureReal_nonneg (structural_nonneg D T i)]
    let _ := free_finite D
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
      add_comm (ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)))]

private theorem native_depth_le {j : ℕ} (U : FiniteTerminalGenealogy j)
    {p : List FieldStep} {d : ℕ} (h : fieldNodeDepth U p = some d) : d ≤ j := by
  induction U generalizing p with
  | leaf =>
    cases p with
    | nil => simp [fieldNodeDepth] at h; omega
    | cons s p => simp [fieldNodeDepth] at h
  | advance U ih =>
    cases p with
    | nil => simp [fieldNodeDepth] at h; omega
    | cons s p =>
      cases s <;> simp [fieldNodeDepth] at h
      exact (ih h).trans (Nat.le_succ _)
  | fork U V ihU ihV =>
    cases p with
    | nil => simp [fieldNodeDepth] at h; omega
    | cons s p =>
      cases s <;> simp [fieldNodeDepth] at h
      · exact ihU h
      · exact ihV h

private theorem native_prefix {j : ℕ} (U : FiniteTerminalGenealogy j)
    {p r : List FieldStep} {d : ℕ} (hp : p <+: r) (hr : fieldNodeDepth U r = some d) :
    ∃ e, fieldNodeDepth U p = some e ∧ d ≤ e := by
  obtain ⟨s, rfl⟩ := hp
  induction U generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨0, rfl, native_depth_le _ hr⟩
    | cons a p => simp [fieldNodeDepth] at hr
  | advance U ih =>
    cases p with
    | nil => exact ⟨_, rfl, native_depth_le _ hr⟩
    | cons a p =>
      cases a <;> simp [fieldNodeDepth] at hr ⊢
      exact ih hr
  | fork U V ihU ihV =>
    cases p with
    | nil => exact ⟨_, rfl, native_depth_le _ hr⟩
    | cons a p =>
      cases a <;> simp [fieldNodeDepth] at hr ⊢
      · exact ihU hr
      · exact ihV hr

private theorem terminal_valid {j : ℕ} (U : FiniteTerminalGenealogy j) (a : SpinAddress U) :
    fieldNodeDepth U (terminalNode U a) = some 0 := by
  induction U with
  | leaf => rfl
  | advance U ih => exact ih a
  | fork U V ihU ihV =>
    rcases a with a | a
    · exact ihU a
    · exact ihV a

private theorem terminal_extension {j : ℕ} (U : FiniteTerminalGenealogy j)
    {p : List FieldStep} (hp : ∃ d, fieldNodeDepth U p = some d) :
    ∃ a : SpinAddress U, p <+: terminalNode U a := by
  induction U generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨PUnit.unit, List.nil_prefix⟩
    | cons s p => simp [fieldNodeDepth] at hp
  | @advance j U ih =>
    cases p with
    | nil =>
      obtain ⟨a, _⟩ := ih (p := []) ⟨j, by simp [fieldNodeDepth]⟩
      exact ⟨a, List.nil_prefix⟩
    | cons s p =>
      cases s <;> simp [fieldNodeDepth] at hp
      obtain ⟨a, ha⟩ := ih hp
      exact ⟨a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩⟩
  | @fork j U V ihU ihV =>
    cases p with
    | nil =>
      obtain ⟨a, _⟩ := ihU (p := []) ⟨j, by simp [fieldNodeDepth]⟩
      exact ⟨Sum.inl a, List.nil_prefix⟩
    | cons s p =>
      cases s <;> simp [fieldNodeDepth] at hp
      · obtain ⟨a, ha⟩ := ihU hp
        exact ⟨Sum.inl a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩⟩
      · obtain ⟨a, ha⟩ := ihV hp
        exact ⟨Sum.inr a, List.cons_prefix_cons.mpr ⟨rfl, ha⟩⟩

section Contraction

variable {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
  (C : FieldContraction T G)

private theorem native_point_le {p r : List FieldStep} (hp : p <+: r)
    (hr : ∃ d, fieldNodeDepth G.tree r = some d) : (C.point p).2 ≤ (C.point r).2 := by
  obtain ⟨d, hd⟩ := hr
  obtain ⟨e, he, hde⟩ := native_prefix G.tree hp hd
  rw [(C.location _ _ he).2, (C.location _ _ hd).2]
  exact G.schedule.1 hde

private theorem native_edge {p : List FieldStep} {s : FieldStep}
    (h : ∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d) :
    C.point (p ++ [s]) = C.point p ∨
      samePositiveSegment T (C.point p) (C.point (p ++ [s])) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he, _⟩ := native_prefix G.tree (show p <+: p ++ [s] from ⟨_, rfl⟩) hd
  have hEdge := C.edge p s e d he hd
  split at hEdge
  · exact Or.inl hEdge
  · exact Or.inr hEdge

private theorem native_constant {p r : List FieldStep} (hp : p <+: r)
    (hr : ∃ d, fieldNodeDepth G.tree r = some d)
    (heq : (C.point p).2 = (C.point r).2) : C.point r = C.point p := by
  obtain ⟨suffix, rfl⟩ := hp
  induction suffix using List.reverseRecOn with
  | nil => simp
  | append_singleton s a ih =>
    rw [← List.append_assoc] at *
    have hs : p ++ s <+: (p ++ s) ++ [a] := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ := hr
    obtain ⟨e, he, _⟩ := native_prefix G.tree hs hd
    have hmid : (C.point p).2 = (C.point (p ++ s)).2 := by
      apply le_antisymm (native_point_le C ⟨_, rfl⟩ ⟨e, he⟩)
      exact (native_point_le C hs ⟨d, hd⟩).trans_eq heq.symm
    rcases native_edge C ⟨d, hd⟩ with he' | he'
    · exact he'.trans (ih ⟨e, he⟩ hmid)
    · exact False.elim (he'.1.ne (hmid.symm.trans heq))

private theorem native_reach_vertex {p r : List FieldStep} {j : Fin (v+1)}
    (hp : p <+: r) (hr : ∃ d, fieldNodeDepth G.tree r = some d) (hEnd : (C.point r).2 = 1)
    (hj : (C.point p).1 = j) :
    ∃ t, p <+: t ∧ (∃ d, fieldNodeDepth G.tree t = some d) ∧
      C.point t = (j, T.level j) := by
  obtain ⟨suffix, rfl⟩ := hp
  induction suffix generalizing p with
  | nil =>
    rw [List.append_nil] at hr hEnd
    have hj1 : T.level j = 1 := by
      obtain ⟨d, hd⟩ := hr
      have hupper : (C.point p).2 ≤ T.level j := by
        have h := (C.location p d hd).1
        unfold legalAddress at h
        rw [hj] at h
        exact h.elim le_of_eq (fun h => h.2.le)
      rw [hEnd] at hupper
      exact le_antisymm (Subtype.coe_le_coe.mp (T.level j).property.2) hupper
    exact ⟨p, List.prefix_refl _, hr, Prod.ext hj (hEnd.trans hj1.symm)⟩
  | cons a s ih =>
    have hpref : p <+: p ++ a :: s := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ := hr
    obtain ⟨e, he, _⟩ := native_prefix G.tree hpref hd
    by_cases hv : (C.point p).2 = T.level j
    · exact ⟨p, List.prefix_refl _, ⟨e, he⟩, Prod.ext hj hv⟩
    have ht : p ++ [a] <+: p ++ a :: s := ⟨s, by simp⟩
    obtain ⟨e', he', _⟩ := native_prefix G.tree ht hd
    have hj' : (C.point (p ++ [a])).1 = j := by
      rcases native_edge C ⟨e', he'⟩ with h | ⟨_, h | h⟩
      · rw [h, hj]
      · exact h.symm.trans hj
      · exact (hv (by simpa only [hj] using h.1)).elim
    have hr' : ∃ d, fieldNodeDepth G.tree ((p ++ [a]) ++ s) = some d :=
      ⟨d, by simpa using hd⟩
    have hEnd' : (C.point ((p ++ [a]) ++ s)).2 = 1 := by simpa using hEnd
    obtain ⟨t, hpt, ht', hval⟩ := ih hj' hr' hEnd'
    exact ⟨t, (show p <+: p ++ [a] from ⟨_, rfl⟩).trans hpt, ht', hval⟩

private theorem native_extends_to_vertex {p : List FieldStep} {j : Fin (v+1)}
    (hp : ∃ d, fieldNodeDepth G.tree p = some d) (hj : (C.point p).1 = j) :
    ∃ t, p <+: t ∧ (∃ d, fieldNodeDepth G.tree t = some d) ∧
      C.point t = (j, T.level j) := by
  obtain ⟨a, ha⟩ := terminal_extension G.tree hp
  let i := G.labels.symm a
  have hterminal := C.terminals i
  rw [G.labels.apply_symm_apply] at hterminal
  exact native_reach_vertex C ha ⟨0, terminal_valid G.tree a⟩
    (congrArg Prod.snd hterminal) hj

private theorem native_entry {j : Fin (v+1)} (hj : j ≠ 0)
    {r : List FieldStep} (hr : ∃ d, fieldNodeDepth G.tree r = some d)
    (he : (C.point r).1 = j) :
    ∃ p s, (∃ d, fieldNodeDepth G.tree p = some d) ∧
      (∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d) ∧
      C.point p = (T.parent j, T.level (T.parent j)) ∧ (C.point (p ++ [s])).1 = j := by
  induction r using List.reverseRecOn with
  | nil => exact (hj (by simpa only [C.root] using he.symm)).elim
  | append_singleton p s ih =>
    obtain ⟨d, hd⟩ := hr
    obtain ⟨e, he', _⟩ := native_prefix G.tree (show p <+: p ++ [s] from ⟨_, rfl⟩) hd
    by_cases hprev : (C.point p).1 = j
    · exact ih ⟨e, he'⟩ hprev
    · rcases native_edge C ⟨d, hd⟩ with h | ⟨_, h | h⟩
      · exact (hprev ((congrArg Prod.fst h).symm.trans he)).elim
      · exact (hprev (h.trans he)).elim
      · rw [he] at h
        refine ⟨p, s, ⟨e, he'⟩, ⟨d, hd⟩, Prod.ext h.2.2.symm ?_, he⟩
        exact h.1.trans (congrArg T.level h.2.2.symm)

private theorem prefix_of_length_le {p r t : List FieldStep}
    (hp : p <+: t) (hr : r <+: t) (hlen : p.length ≤ r.length) : p <+: r := by
  rcases List.prefix_or_prefix_of_prefix hp hr with h | h
  · exact h
  · rw [h.eq_of_length_le hlen]

private theorem native_exit_unique {p r : List FieldStep} {s t : FieldStep}
    {i j : Fin (v+1)} (hij : T.level i < T.level j)
    (hp : C.point p = (i, T.level i)) (hr : C.point r = (i, T.level i))
    (hs : ∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d)
    (ht : ∃ d, fieldNodeDepth G.tree (r ++ [t]) = some d)
    (hsj : (C.point (p ++ [s])).1 = j) (htj : (C.point (r ++ [t])).1 = j) :
    p ++ [s] = r ++ [t] := by
  obtain ⟨u, hsu, ⟨du, hdu⟩, hu⟩ := native_extends_to_vertex C hs hsj
  obtain ⟨w, htw, ⟨dw, hdw⟩, hw⟩ := native_extends_to_vertex C ht htj
  obtain ⟨a, b, c, e, hab, hac, he, heu, _⟩ := C.zeroOnly u w du dw hdu hdw (hu.trans hw.symm)
  have hau : a <+: u := ⟨b, hab.symm⟩
  have haw : a <+: w := ⟨c, hac.symm⟩
  have ha : (C.point a).2 = T.level j :=
    ((C.location a e he).2.trans heu).trans ((C.location u du hdu).2.symm.trans (congrArg Prod.snd hu))
  have exit_prefix (p : List FieldStep) (s : FieldStep) (u : List FieldStep)
      (hpu : p ++ [s] <+: u) (hau : a <+: u) (hp : C.point p = (i, T.level i))
      (hs : ∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d) : p ++ [s] <+: a := by
    have hpp : p <+: p ++ [s] := ⟨_, rfl⟩
    apply prefix_of_length_le hpu hau
    by_contra! h
    have hle : a.length ≤ p.length := by
      simp only [List.length_append, List.length_singleton] at h
      omega
    have hpv : ∃ d, fieldNodeDepth G.tree p = some d := by
      obtain ⟨d, hd⟩ := hs
      obtain ⟨e, he, _⟩ := native_prefix G.tree hpp hd
      exact ⟨e, he⟩
    have hle' := native_point_le C (prefix_of_length_le hau (hpp.trans hpu) hle) hpv
    rw [ha, hp] at hle'
    exact hij.not_ge hle'
  have hsa := exit_prefix p s u hsu hau hp hs
  have hta := exit_prefix r t w htw haw hr ht
  have hlen (p r : List FieldStep) (s t : FieldStep)
      (hsa : p ++ [s] <+: a) (hta : r ++ [t] <+: a)
      (hp : C.point p = (i, T.level i)) (hr : C.point r = (i, T.level i))
      (hs : ∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d)
      (ht : ∃ d, fieldNodeDepth G.tree (r ++ [t]) = some d)
      (hsj : (C.point (p ++ [s])).1 = j) : r.length ≤ p.length := by
    by_contra! h
    have hpre : p ++ [s] <+: r := prefix_of_length_le hsa (List.IsPrefix.trans ⟨_, rfl⟩ hta)
      (by simpa using h)
    obtain ⟨d, hd⟩ := ht
    obtain ⟨e, he, _⟩ := native_prefix G.tree (show r <+: r ++ [t] from ⟨_, rfl⟩) hd
    have htime := native_point_le C hpre ⟨e, he⟩
    rw [hr] at htime
    rcases native_edge C hs with hsame | hstep
    · rw [hsame, hp] at hsj
      exact hij.ne (congrArg T.level hsj)
    · exact hstep.1.not_ge (by simpa only [hp] using htime)
  have hpr := hlen p r s t hsa hta hp hr hs ht hsj
  have hrp := hlen r p t s hta hsa hr hp ht hs htj
  exact (prefix_of_length_le hsa hta (by simpa using hrp)).eq_of_length (by
    simp [le_antisymm hrp hpr])

end Contraction

private theorem cluster_degree : FieldClusterDegreeStatement := by
  intro k v G T C paths hNodup hpaths i
  classical
  let B : List (List FieldStep) := paths.filter (fun p => decide (C.point p = (i, T.level i)))
  let S := B.toFinset
  have mem_cluster (p : List FieldStep) :
      p ∈ S ↔ (∃ d, fieldNodeDepth G.tree p = some d) ∧ C.point p = (i, T.level i) := by
    simp only [S, B, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hpaths]
    cases fieldNodeDepth G.tree p <;> simp
  obtain ⟨p, d, hp, hp'⟩ := C.onto i
  obtain ⟨top, htop, hmin⟩ := S.exists_min_image List.length ⟨p, (mem_cluster p).mpr ⟨⟨d, hp⟩, hp'⟩⟩
  have htop_prefix (r : List FieldStep) (hr : r ∈ S) : top <+: r := by
    obtain ⟨⟨d, hd⟩, htopval⟩ := (mem_cluster top).mp htop
    obtain ⟨⟨e, he⟩, hrval⟩ := (mem_cluster r).mp hr
    obtain ⟨u, a, b, f, htop', hr', hf, hfd, _⟩ :=
      C.zeroOnly top r d e hd he (htopval.trans hrval.symm)
    have hu : u <+: top := ⟨a, htop'.symm⟩
    have htime := ((C.location u f hf).2.trans hfd).trans (C.location top d hd).2.symm
    have hpoint := native_constant C hu ⟨d, hd⟩ htime
    have hmem := (mem_cluster u).mpr ⟨⟨f, hf⟩, hpoint.symm.trans htopval⟩
    have hEq := hu.eq_of_length_le (hmin _ hmem)
    exact hEq ▸ (show u <+: r from ⟨b, hr'.symm⟩)

  let steps (p : List FieldStep) :=
    (([FieldStep.advance, .left, .right].filter
      (fun a => (fieldNodeDepth G.tree (p ++ [a])).isSome)).toFinset)
  have mem_steps (p : List FieldStep) (s : FieldStep) :
      s ∈ steps p ↔ ∃ d, fieldNodeDepth G.tree (p ++ [s]) = some d := by
    simp only [steps, List.mem_toFinset, List.mem_filter]
    have hs : s ∈ [FieldStep.advance, .left, .right] := by cases s <;> simp
    simp only [hs, true_and]
    cases fieldNodeDepth G.tree (p ++ [s]) <;> simp
  let edges := S.sigma steps
  let target (x : Sigma (fun _ : List FieldStep => FieldStep)) := x.1 ++ [x.2]
  have target_inj : Function.Injective target := by
    rintro ⟨p, s⟩ ⟨r, t⟩ h
    have ⟨hpr, hst⟩ := List.append_inj' h (by simp)
    cases hpr
    cases List.singleton_inj.mp hst
    rfl
  have mem_edges (x : Sigma (fun _ : List FieldStep => FieldStep)) :
      x ∈ edges ↔ x.1 ∈ S ∧ (∃ d, fieldNodeDepth G.tree (target x) = some d) := by
    simp only [edges, Finset.mem_sigma, mem_steps, target]
  let inside := edges.filter (fun x => C.point (target x) = (i, T.level i))
  let outside := edges.filter (fun x => C.point (target x) ≠ (i, T.level i))
  have internal_count : inside.card = (S.erase top).card := by
    refine Finset.card_bij (fun x _ => target x) ?_ (fun _ _ _ _ h => target_inj h) ?_
    · intro x hx
      obtain ⟨he, hval⟩ := Finset.mem_filter.mp hx
      obtain ⟨hs, hv⟩ := (mem_edges x).mp he
      apply Finset.mem_erase.mpr
      refine ⟨?_, (mem_cluster _).mpr ⟨hv, hval⟩⟩
      intro h
      have hle := hmin _ hs
      rw [← h] at hle
      simp [target] at hle
    · intro r hr
      obtain ⟨hrne, hrs⟩ := Finset.mem_erase.mp hr
      obtain ⟨⟨d, hd⟩, hrv⟩ := (mem_cluster r).mp hrs
      cases r using List.reverseRecOn with
      | nil =>
        exact (hrne (List.eq_nil_of_length_eq_zero (by
          have := (htop_prefix [] hrs).length_le
          simpa using this)).symm).elim
      | append_singleton p s =>
        refine ⟨⟨p, s⟩, Finset.mem_filter.mpr ⟨(mem_edges _).mpr ⟨?_, ⟨d, hd⟩⟩, hrv⟩, rfl⟩
        have hp : p <+: p ++ [s] := ⟨_, rfl⟩
        obtain ⟨e, he, _⟩ := native_prefix G.tree hp hd
        have hlen : top.length ≤ p.length := by
          have ht := htop_prefix _ hrs
          have hlt := ht.length_le
          have hne : top.length ≠ (p ++ [s]).length := fun h => hrne (ht.eq_of_length h).symm
          simp only [List.length_append, List.length_singleton] at hlt hne
          omega
        have hprefix := prefix_of_length_le (htop_prefix _ hrs) hp hlen
        have htopv := ((mem_cluster top).mp htop).2
        have h₁ := native_point_le C hprefix ⟨e, he⟩
        have h₂ := native_point_le C hp ⟨d, hd⟩
        rw [htopv] at h₁
        rw [hrv] at h₂
        have htime : (C.point top).2 = (C.point p).2 := by
          rw [htopv]
          exact le_antisymm h₁ h₂
        exact (mem_cluster _).mpr ⟨⟨e, he⟩, (native_constant C hprefix ⟨e, he⟩ htime).trans htopv⟩
  let children := Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)
  have exit_child (x : Sigma (fun _ : List FieldStep => FieldStep)) (hx : x ∈ outside) :
      (C.point (target x)).1 ∈ children := by
    obtain ⟨he, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hs, hd, hpath⟩ := (mem_edges x).mp he
    have hq := ((mem_cluster _).mp hs).2
    rcases native_edge C ⟨hd, hpath⟩ with h | ⟨hlt, heq | hpar⟩
    · exact (hne (h.trans hq)).elim
    · have hl := (C.location _ _ hpath).1
      have hupper : (C.point (target x)).2 ≤ T.level (C.point (target x)).1 :=
        hl.elim le_of_eq (fun h => h.2.le)
      rw [← heq, hq] at hupper
      rw [hq] at hlt
      exact (hlt.not_ge hupper).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar.2.1, hpar.2.2.trans (congrArg Prod.fst hq)⟩
  have external_count : outside.card = children.card := by
    refine Finset.card_bij (fun x _ => (C.point (target x)).1) exit_child ?_ ?_
    · intro x hx y hy hxy
      have hmem := (Finset.mem_filter.mp (exit_child x hx)).2
      have hlt := (T.parentEarlier _ hmem.1).2
      rw [hmem.2] at hlt
      obtain ⟨hsx, hvx⟩ := (mem_edges x).mp (Finset.mem_filter.mp hx).1
      obtain ⟨hsy, hvy⟩ := (mem_edges y).mp (Finset.mem_filter.mp hy).1
      apply target_inj
      exact native_exit_unique C hlt ((mem_cluster _).mp hsx).2
        ((mem_cluster _).mp hsy).2 hvx hvy rfl hxy.symm
    · intro j hj
      obtain ⟨hne, hpar⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨r, d, hr, hrv⟩ := C.onto j
      obtain ⟨p, s, hp, hps, hval, hj'⟩ := native_entry C hne ⟨d, hr⟩ (congrArg Prod.fst hrv)
      rw [hpar] at hval
      refine ⟨⟨p, s⟩, Finset.mem_filter.mpr ⟨(mem_edges _).mpr ⟨(mem_cluster _).mpr ⟨hp, hval⟩, hps⟩, ?_⟩, hj'⟩
      intro h
      have hl := (T.parentEarlier j hne).2
      rw [hpar] at hl
      exact hl.ne (congrArg T.level ((congrArg Prod.fst h).symm.trans hj'))
  have edge_count := Finset.card_filter_add_card_filter_not (s := edges)
    (p := fun x => C.point (target x) = (i, T.level i))
  change inside.card + outside.card = edges.card at edge_count
  rw [internal_count, external_count] at edge_count
  have hS := Finset.card_erase_add_one htop
  have hstep (p : List FieldStep) :
      (steps p).card = ([FieldStep.advance, .left, .right].filter
        (fun a => (fieldNodeDepth G.tree (p ++ [a])).isSome)).length := by
    apply List.toFinset_card_of_nodup
    exact (show ([FieldStep.advance, .left, .right] : List FieldStep).Nodup by decide).filter _
  let terminalLabels (p : List FieldStep) :=
    Finset.univ.filter (fun a : Fin k => terminalNode G.tree (G.labels a) = p)
  have label_count :
      (∑ p ∈ S, (terminalLabels p).card) = (Finset.univ.filter (fun a => T.terminal a = i)).card := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter
      Finset.univ S (fun a : Fin k => terminalNode G.tree (G.labels a))
    change (∑ p ∈ S, (terminalLabels p).card) = _ at hh
    rw [hh]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cluster,
      C.terminals, Prod.mk.injEq]
    constructor
    · exact fun h => h.2.1
    · intro h
      exact ⟨⟨0, terminal_valid G.tree (G.labels a)⟩, h, (T.ends a).symm.trans (congrArg T.level h)⟩
  have sum_degree :
      (∑ p ∈ S, nativeChildren G p) = edges.card +
        (Finset.univ.filter (fun a => T.terminal a = i)).card := by
    have hn (p : List FieldStep) : nativeChildren G p = (steps p).card + (terminalLabels p).card := by
      rw [hstep]
      rfl
    simp only [hn, Finset.sum_add_distrib, label_count, edges, Finset.card_sigma]
  change (outgoingCount T i : ℤ) = 1 + (B.map (fun p => (nativeChildren G p : ℤ) - 1)).sum
  rw [← List.sum_toFinset _ (hNodup.filter _)]
  change (outgoingCount T i : ℤ) = 1 + ∑ p ∈ S, ((nativeChildren G p : ℤ) - 1)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_degree]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, outgoingCount, Nat.cast_add]
  change (children.card : ℤ) + _ = _
  omega

private theorem rank_mono (μ : Paper.ParisiMeasure) (s : ℝ) :
    Monotone (parisiFreeQuantile μ s) := by
  intro x y h
  exact parisiQuantile_monotone μ (add_le_add_right h s)

private theorem rank_le_iff (D : Trial) (μ : Paper.ParisiMeasure)
    {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) (x : Level) :
    parisiFreeQuantile μ D.s w ≤ x ↔ D.s+w ≤ Paper.parisiCDF μ x := by
  have hsw : D.s+w ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [D.floorRange.1, hw.1], by linarith [hw.2]⟩
  exact (parisiQuantile_le_iff μ (D.s+w) x x.property).trans (by rw [quantileLevel_eq hsw])

private theorem ramp_strict (D : Trial) (hN : 2 ≤ D.N) {base : ℝ → ℝ}
    {x y : ℝ} (hxy : x < y) (hbase : base x ≤ base y) :
    rampedCenter D base x < rampedCenter D base y := by
  have hrpos : 0 < rampWeight D.N := by unfold rampWeight; positivity
  have hrle : rampWeight D.N ≤ 1 := by
    unfold rampWeight
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ D.N by omega))
      (by norm_num)
  have hden : 0 < 1-D.s := by linarith [D.floorRange.2]
  exact add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hrle))
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hrpos) hden)

private theorem middle_center_strict (D : Trial) (hN : 2 ≤ D.N) :
    StrictMono (middleCenter D) := by
  intro x y hxy
  exact ramp_strict D hN hxy (rank_mono D.profile.val D.s hxy.le)

private theorem hard_base_on_block (D : Trial) (hρ : 0 < D.ρ) (j : ℕ) {x y : ℝ}
    (hx : ⌊x / endpointWidth D.N⌋₊ = j) (hy : ⌊y / endpointWidth D.N⌋₊ = j)
    (hx' : blockLeft D.N j < x) (hxy : x ≤ y) : hardBase D x ≤ hardBase D y := by
  have hy' := hx'.trans_le hxy
  have hd : 0 < endpointWidth D.N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _
  have hden : 0 < centerSlopeDenom D.N D.ρ := div_pos hρ (pow_pos hd 2)
  have hQ : (freeQuantile D x : ℝ) ≤ freeQuantile D y :=
    rank_mono D.profile.val D.s hxy
  unfold hardBase
  rw [hx, hy]
  simp only [hx', hy', and_true]
  split
  · exact add_le_add (add_le_add_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden.le) _)
      (min_le_min (sub_le_sub_right hQ _) le_rfl)
  · exact le_rfl

private theorem hard_center_strict (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hC : IsCenter D.s (hardCenter D)) : StrictMonoOn (hardCenter D) (Ioo 0 (1-D.s)) := by
  intro a ha b hb hab
  let w := (a+b)/2
  have haw : a < w := by dsimp [w]; linarith
  have hwb : w < b := by dsimp [w]; linarith
  have hw0 : 0 ≤ w := (ha.1.trans haw).le
  let d := endpointWidth D.N
  have hd : 0 < d := by dsimp [d, endpointWidth]; positivity
  let j := ⌊w / d⌋₊
  have hj : blockLeft D.N j ≤ w := by
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hw0 hd.le))
  have hj' : w < blockLeft D.N (j+1) := by
    apply (div_lt_iff₀ hd).mp
    simpa [j] using Nat.lt_floor_add_one (w/d)
  let z := min b (blockLeft D.N (j+1))
  have hwz : w < z := lt_min hwb hj'
  let x := (2*w+z)/3
  let y := (w+2*z)/3
  have hwx : w < x := by dsimp [x]; linarith
  have hxy : x < y := by dsimp [x,y]; linarith
  have hyz : y < z := by dsimp [y]; linarith
  have hxb : x < b := hxy.trans (hyz.trans_le (min_le_left _ _))
  have hyb : y < b := hyz.trans_le (min_le_left _ _)
  have hxI : x ∈ Ioo 0 (1-D.s) := ⟨ha.1.trans (haw.trans hwx), hxb.trans hb.2⟩
  have hyI : y ∈ Ioo 0 (1-D.s) := ⟨hxI.1.trans hxy, hyb.trans hb.2⟩
  have hfloor {r : ℝ} (hr : blockLeft D.N j ≤ r) (hr' : r < blockLeft D.N (j+1)) :
      ⌊r / d⌋₊ = j := by
    have hr0 : 0 ≤ r := (mul_nonneg (Nat.cast_nonneg j) hd.le).trans hr
    apply (Nat.floor_eq_iff (div_nonneg hr0 hd.le)).mpr
    exact ⟨(le_div_iff₀ hd).mpr hr, by
      simpa using (div_lt_iff₀ hd).mpr hr'⟩
  have hlx := hj.trans_lt hwx
  have huy := hyz.trans_le (min_le_right _ _)
  have hxs := hfloor hlx.le (hxy.trans huy)
  have hys := hfloor (hlx.trans hxy).le huy
  exact (hC.2.1 ha hxI (haw.trans hwx).le).trans_lt
    ((ramp_strict D hN hxy (hard_base_on_block D hρ j hxs hys hlx hxy.le)).trans_le
      (hC.2.1 hyI hb hyb.le))

private theorem atom_rank_interval (D : Trial) (q : Level)
    (hq : freeMeasure D {q} ≠ 0) :
    ∃ u ∈ Ioo 0 (1-D.s), ∃ v ∈ Ioo 0 (1-D.s),
      u < v ∧ freeQuantile D u = q ∧ freeQuantile D v = q ∧
        ENNReal.ofReal (v-u) ≤ freeMeasure D {q} := by
  let A := freeQuantile D ⁻¹' ({q} : Set Level) ∩ Ioo 0 (1-D.s)
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  have hmass : freeMeasure D {q} = volume A := by
    rw [← (show (freeRanks D.s).map (freeQuantile D) = freeMeasure D from
      parisiFreeQuantile_printed_open_map _ _), Measure.map_apply hQ (measurableSet_singleton q)]
    exact Measure.restrict_apply (hQ (measurableSet_singleton q))
  have hA : A.Nontrivial := by
    apply Set.not_subsingleton_iff.mp
    intro hs
    apply hq
    rw [hmass]
    exact hs.countable.measure_zero volume
  obtain ⟨u, hu, v, hv, huv⟩ := hA
  have build (u v : ℝ) (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
      ∃ u ∈ Ioo 0 (1-D.s), ∃ v ∈ Ioo 0 (1-D.s),
        u < v ∧ freeQuantile D u = q ∧ freeQuantile D v = q ∧
          ENNReal.ofReal (v-u) ≤ freeMeasure D {q} := by
    have hqu : freeQuantile D u = q := hu.1
    have hqv : freeQuantile D v = q := hv.1
    refine ⟨u, hu.2, v, hv.2, huv, hqu, hqv, ?_⟩
    rw [hmass, ← Real.volume_Ioo]
    apply measure_mono
    intro w hw
    have hmono := rank_mono D.profile.val D.s
    have h₁ : freeQuantile D u ≤ freeQuantile D w := hmono hw.1.le
    have h₂ : freeQuantile D w ≤ freeQuantile D v := hmono hw.2.le
    rw [hqu] at h₁
    rw [hqv] at h₂
    exact ⟨le_antisymm h₂ h₁, hu.2.1.trans hw.1, hw.2.trans hv.2.2⟩
  rcases lt_or_gt_of_ne huv with h | h
  · exact build u v hu hv h
  · exact build v u hv hu h

private theorem move_free_atom (D : Trial) (q y : Level) (δ : ℝ)
    (hδ : ENNReal.ofReal δ ≤ freeMeasure D {q}) :
    ∃ (ν : Profile D.s) (B : Measure Level),
      (D.profile.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac q ∧
      (ν.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac y := by
  let M := ENNReal.ofReal δ • Measure.dirac q
  let R := (freeMeasure D) - M
  have hle : M ≤ freeMeasure D := by
    calc
      M ≤ (freeMeasure D) {q} • Measure.dirac q := by
        apply Measure.le_iff.mpr
        intro A _
        exact mul_le_mul_of_nonneg_right hδ bot_le
      _ = (freeMeasure D).restrict {q} := (Measure.restrict_singleton _ _).symm
      _ ≤ freeMeasure D := Measure.restrict_le_self
  let _ : IsFiniteMeasure M := ⟨by
    simp only [M, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _),
      mul_one, ENNReal.ofReal_lt_top]⟩
  have hR : R + M = freeMeasure D := Measure.sub_add_cancel_of_le hle
  let B := ENNReal.ofReal D.s • Measure.dirac (0 : Level) + R
  have hB : (D.profile.val : Measure Level) = B + M := by
    dsimp only [B]
    rw [add_assoc, hR]
    exact (root_add_parisiFreeMeasure D.profile.val D.s (floor_mem D) D.profile.property).symm
  let ν := B + ENNReal.ofReal δ • Measure.dirac y
  have hmass : ν univ = 1 := calc
    _ = (D.profile.val : Measure Level) univ := by
      rw [hB]
      simp only [ν, M, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    _ = 1 := measure_univ
  let _ : IsProbabilityMeasure ν := ⟨hmass⟩
  have hfloor : ν.toProbabilityMeasure ∈ scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ ν {zeroOverlap}
    have hdom : ENNReal.ofReal D.s • Measure.dirac (0 : Level) ≤ ν :=
      (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
    have h := Measure.le_iff.mp hdom {zeroOverlap} (measurableSet_singleton _)
    have hzero : zeroOverlap = (0 : Level) := rfl
    simpa [hzero, Measure.smul_apply, smul_eq_mul] using h
  exact ⟨⟨ν.toProbabilityMeasure, hfloor⟩, B, hB, rfl⟩

private theorem moved_integral (D : Trial) (ν : Profile D.s) (B : Measure Level)
    (q y : Level) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : (D.profile.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac q)
    (hν : (ν.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac y)
    {f : Level → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂(ν.val : Measure Level)) - (∫ x, f x ∂(D.profile.val : Measure Level)) =
      δ * (f y - f q) := by
  have hdom : B ≤ (D.profile.val : Measure Level) := hμ.symm ▸ Measure.le_add_right le_rfl
  have hi : Integrable f B := (Paper.integrable_overlap_continuous hf D.profile.val).mono_measure hdom
  have hdir (z : Level) : Integrable f (ENNReal.ofReal δ • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [hν, hμ, integral_add_measure hi (hdir y), integral_add_measure hi (hdir q),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hδ, smul_eq_mul, smul_eq_mul]
  ring

private theorem moved_cdf (D : Trial) (ν : Profile D.s) (B : Measure Level)
    (q y : Level) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : (D.profile.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac q)
    (hν : (ν.val : Measure Level) = B + ENNReal.ofReal δ • Measure.dirac y)
    (x : Level) :
    Paper.parisiCDF ν.val x = cdf D x +
      δ * ((if y ≤ x then 1 else 0) - (if q ≤ x then 1 else 0)) := by
  have hdom : B ≤ (D.profile.val : Measure Level) := hμ.symm ▸ Measure.le_add_right le_rfl
  have hB : B (Iic x) ≠ ∞ := ne_of_lt ((Measure.le_iff.mp hdom _ measurableSet_Iic).trans_lt
    (measure_lt_top _ _))
  have hel (z : Level) :
      (B + ENNReal.ofReal δ • Measure.dirac z).real (Iic x) =
        B.real (Iic x) + δ*(if z ≤ x then 1 else 0) := by
    rw [measureReal_add_apply hB (by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    unfold Measure.real
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ, Measure.dirac_apply]
    by_cases hz : z ≤ x <;> simp [hz]
  change (ν.val : Measure Level).real (Iic x) = (D.profile.val : Measure Level).real (Iic x) + _
  rw [hν, hμ, hel, hel]
  ring

private theorem rank_integral (D : Trial) (μ : Profile D.s) {f : Level → ℝ} (hf : Continuous f) :
    (∫ w, f (parisiFreeQuantile μ.val D.s w) ∂freeRanks D.s) =
      (∫ x, f x ∂(μ.val : Measure Level)) - D.s * f 0 := by
  have ha := integral_root_add_free μ.val D.s (floor_mem D) μ.property f hf
  have hm : (freeRanks D.s).map (parisiFreeQuantile μ.val D.s) = parisiFreeMeasure μ.val D.s :=
    parisiFreeQuantile_printed_open_map _ _
  rw [← hm, integral_map (parisiFreeQuantile_measurable _ _).aemeasurable
    hf.measurable.aestronglyMeasurable] at ha
  change _ = D.s * f (0 : Level) + _ at ha
  linarith

private theorem rank_cost_integrable (D : Trial) (μ : Paper.ParisiMeasure) {C : ℝ → ℝ}
    (hC : Measurable C) (hCrange : ∀ w ∈ Ioo 0 (1-D.s), C w ∈ Icc 0 1) :
    Integrable (fun w => ((parisiFreeQuantile μ D.s w : ℝ)-C w)^2) (freeRanks D.s) := by
  have hQ := measurable_subtype_coe.comp (parisiFreeQuantile_measurable μ D.s)
  let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by
    rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  apply (integrable_const (1 : ℝ)).mono' ((hQ.sub hC).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
  have hc := hCrange w hw
  have hq := (parisiFreeQuantile μ D.s w).property
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |(parisiFreeQuantile μ D.s w : ℝ)-C w| ≤ |(1 : ℝ)| := by
    rw [abs_one]
    exact abs_le.mpr ⟨by linarith [hq.1, hc.2], by linarith [hq.2, hc.1]⟩
  simpa using sq_le_sq.mpr habs

private theorem rank_cost_change (D : Trial) (μ : Profile D.s) {C : ℝ → ℝ}
    (hC : IsCenter D.s C) (c : ℝ) (hc : c ∈ Icc 0 1)
    (hbound : ∀ w ∈ Ioo 0 (1-D.s), (c-C w) *
      ((parisiFreeQuantile μ.val D.s w : ℝ) - (freeQuantile D w : ℝ)) ≤ 0) :
    (∫ w, ((parisiFreeQuantile μ.val D.s w : ℝ) - C w)^2 ∂freeRanks D.s) -
        (∫ w, ((freeQuantile D w : ℝ) - C w)^2 ∂freeRanks D.s) ≤
      (∫ x : Level, ((x : ℝ)-c)^2 ∂(μ.val : Measure Level)) -
        (∫ x : Level, ((x : ℝ)-c)^2 ∂(D.profile.val : Measure Level)) := by
  let f (x : Level) := ((x : ℝ)-c)^2
  have hf : Continuous f := (continuous_subtype_val.sub continuous_const).pow 2
  have h := rank_integral D μ hf
  have h' := rank_integral D D.profile hf
  change (∫ w, f (freeQuantile D w) ∂freeRanks D.s) = _ at h'
  have hd : (∫ x, f x ∂(μ.val : Measure Level)) -
      (∫ x, f x ∂(D.profile.val : Measure Level)) =
      (∫ w, f (parisiFreeQuantile μ.val D.s w) ∂freeRanks D.s) -
        (∫ w, f (freeQuantile D w) ∂freeRanks D.s) := by
    linarith only [h, h']
  change _ ≤ (∫ x, f x ∂(μ.val : Measure Level)) - (∫ x, f x ∂(D.profile.val : Measure Level))
  rw [hd]
  simp only [freeQuantile, f]
  rw [← integral_sub (rank_cost_integrable D μ.val hC.1 hC.2.2)
      (rank_cost_integrable D D.profile.val hC.1 hC.2.2)]
  rw [← integral_sub (rank_cost_integrable D μ.val (C := fun _ => c) measurable_const (fun _ _ => hc))
      (rank_cost_integrable D D.profile.val (C := fun _ => c) measurable_const (fun _ _ => hc))]
  refine integral_mono_ae
    ((rank_cost_integrable D μ.val hC.1 hC.2.2).sub (rank_cost_integrable D D.profile.val hC.1 hC.2.2))
    ((rank_cost_integrable D μ.val (C := fun _ => c) measurable_const (fun _ _ => hc)).sub
      (rank_cost_integrable D D.profile.val (C := fun _ => c) measurable_const (fun _ _ => hc))) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
  have hb := hbound w hw
  unfold freeQuantile at hb
  nlinarith only [hb]

private theorem rank_transfer_bound (D : Trial) (μ : Paper.ParisiMeasure)
    {C : ℝ → ℝ} (hC : IsCenter D.s C) {q y : Level} {t e a : ℝ}
    (ht : t ∈ Ioo 0 (1-D.s)) (he : e ∈ Ioo 0 (1-D.s)) (hq : freeQuantile D e = q)
    (ha : 0 ≤ a)
    (hside : (q < y ∧ a < e-t) ∨ (y < q ∧ a < t-e))
    (hm : ∀ x : Level, Paper.parisiCDF μ x = cdf D x +
      a * ((if y ≤ x then 1 else 0) - (if q ≤ x then 1 else 0))) :
    ∀ w ∈ Ioo 0 (1-D.s), (C t-C w) *
      ((parisiFreeQuantile μ D.s w : ℝ) - (freeQuantile D w : ℝ)) ≤ 0 := by
  intro w hw
  let x := freeQuantile D w
  let z := parisiFreeQuantile μ D.s w
  have hFx : D.s+w ≤ cdf D x := (rank_le_iff D D.profile.val hw x).mp le_rfl
  have hFz : D.s+w ≤ Paper.parisiCDF μ z := (rank_le_iff D μ hw z).mp le_rfl
  change (C t-C w) * ((z : ℝ) - (x : ℝ)) ≤ 0
  rcases hside with ⟨hy, hgap⟩ | ⟨hy, hgap⟩
  · have hle (r : Level) : Paper.parisiCDF μ r ≤ cdf D r := by
      rw [hm]
      by_cases hk : y ≤ r
      · simp [hk, hy.le.trans hk]
      · by_cases hj : q ≤ r <;> simp [hk, hj, ha]
    have hxz : x ≤ z := (rank_le_iff D D.profile.val hw z).mpr (hFz.trans (hle z))
    by_cases hwt : w ≤ t
    · have hxe : x ≤ q := by
        rw [← hq]
        exact rank_mono D.profile.val D.s (hwt.trans (by linarith))
      have hzx : z ≤ x := by
        apply (rank_le_iff D μ hw x).mpr
        rcases lt_or_eq_of_le hxe with hlt | hxq
        · rw [hm]
          simpa [not_le.mpr hlt, not_le.mpr (hlt.trans hy)] using hFx
        · have heQ : D.s+e ≤ cdf D q := (rank_le_iff D D.profile.val he q).mp hq.le
          rw [hxq, hm]
          simp only [le_refl, ite_true, not_le.mpr hy, ite_false]
          linarith
      rw [le_antisymm hzx hxz, sub_self, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hC.2.1 ht hw (le_of_not_ge hwt))) (sub_nonneg.mpr hxz)
  · have hle (r : Level) : cdf D r ≤ Paper.parisiCDF μ r := by
      rw [hm]
      by_cases hk : q ≤ r
      · simp [hk, hy.le.trans hk]
      · by_cases hj : y ≤ r <;> simp [hk, hj, ha]
    have hzx : z ≤ x := (rank_le_iff D μ hw x).mpr (hFx.trans (hle x))
    by_cases htw : t ≤ w
    · have hxz : x ≤ z := by
        apply (rank_le_iff D D.profile.val hw z).mpr
        by_cases hqz : q ≤ z
        · simpa [hm, hqz, hy.le.trans hqz, cdf] using hFz
        · have hzq : z < q := lt_of_not_ge hqz
          have hFlt : cdf D z < D.s+e := by
            apply lt_of_not_ge
            intro h
            have hz := (rank_le_iff D D.profile.val he z).mpr h
            change freeQuantile D e ≤ z at hz
            rw [hq] at hz
            exact hzq.not_ge hz
          have hUpper : Paper.parisiCDF μ z ≤ cdf D z + a := by
            rw [hm]
            by_cases h : y ≤ z <;> simp [h, hqz, ha]
          exfalso
          linarith
      rw [le_antisymm hzx hxz, sub_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hC.2.1 hw ht (le_of_not_ge htw))) (sub_nonpos.mpr hzx)

private theorem transfer_necessary (D : Trial) {C : ℝ → ℝ} (hP : Penalized D C)
    {q y : Level} {t e δ : ℝ} (ht : t ∈ Ioo 0 (1-D.s)) (he : e ∈ Ioo 0 (1-D.s))
    (hq : freeQuantile D e = q) (hδ : 0 < δ) (hδq : ENNReal.ofReal δ ≤ freeMeasure D {q})
    (hside : (q < y ∧ δ < e-t) ∨ (y < q ∧ δ < t-e)) :
    0 ≤ ((y : ℝ) - q) * ((q : ℝ) + y -
      vectorMeanOverlapReal (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q - C t) := by
  obtain ⟨ν, B, hB, hν⟩ := move_free_atom D q y δ hδq
  let c := C t
  let cost := ((y : ℝ)-c)^2 - ((q : ℝ)-c)^2
  let A := fieldSpeed D.β D.ρ / 4
  have hA : 0 < A := by
    dsimp [A, fieldSpeed]
    exact div_pos (mul_pos (sq_pos_of_pos D.positiveBeta) hP.1) (by norm_num)
  let μ := D.profile.val
  let F := fun r => fieldFunctional D.N D.β D.ρ D.s (Paper.parisiMix μ ν.val r)
  have htime : oldTime D < 1 := by unfold oldTime; linarith [hP.1]
  let g := vectorOverlapDeficit (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D)
  have hg : Continuous g := continuous_vectorOverlapDeficit _ _ _ _ _
  have hminimum : ∀ r ∈ Icc (0 : ℝ) 1, F 0 + A*δ*cost*0 ≤ F r + A*δ*cost*r := by
    intro r hr
    let νr : Profile D.s := ⟨Paper.parisiMix μ ν.val r,
      parisiMix_mem_scalarFloor D.profile.property ν.property hr⟩
    have hcdf (x : Level) : Paper.parisiCDF νr.val x = cdf D x +
        r*δ*((if y ≤ x then 1 else 0) - (if q ≤ x then 1 else 0)) := by
      change Paper.parisiCDF (Paper.parisiMix μ ν.val r) x = _
      rw [Paper.parisiCDF_mix _ _ _ _ hr, moved_cdf D ν B q y hδ.le hB hν]
      change (1-r)*cdf D x + _ = _
      ring
    have hrδ : r*δ ≤ δ := mul_le_of_le_one_left hδ.le hr.2
    have hside' : (q < y ∧ r*δ < e-t) ∨ (y < q ∧ r*δ < t-e) :=
      hside.imp (fun h => ⟨h.1, hrδ.trans_lt h.2⟩) (fun h => ⟨h.1, hrδ.trans_lt h.2⟩)
    have hp := rank_cost_change D νr hP.2.1 c (hP.2.1.2.2 t ht)
      (rank_transfer_bound D νr.val hP.2.1 ht he hq (mul_nonneg hr.1 hδ.le) hside' hcdf)
    have hc : (∫ x : Level, ((x : ℝ)-c)^2 ∂(νr.val : Measure Level)) -
        (∫ x : Level, ((x : ℝ)-c)^2 ∂(μ : Measure Level)) = r*δ*cost := by
      have hf : Continuous (fun x : Level => ((x : ℝ)-c)^2) :=
        (continuous_subtype_val.sub continuous_const).pow 2
      change (∫ x : Level, ((x : ℝ)-c)^2 ∂(Paper.parisiMix μ ν.val r : Measure Level)) -
        (∫ x : Level, ((x : ℝ)-c)^2 ∂(μ : Measure Level)) = _
      rw [Paper.integral_parisiMix hf μ ν.val r hr]
      have hd := moved_integral D ν B q y hδ.le hB hν hf
      change _ - (∫ x : Level, ((x : ℝ)-c)^2 ∂(μ : Measure Level)) = δ*cost at hd
      linear_combination r * hd
    rw [hc] at hp
    have hmin := hP.2.2 νr
    have hzero : F 0 = fieldFunctional D.N D.β D.ρ D.s D.profile.val := by simp [F, μ]
    change fieldFunctional D.N D.β D.ρ D.s D.profile.val +
      A * (∫ w, ((freeQuantile D w : ℝ)-C w)^2 ∂freeRanks D.s) ≤
      F r + A * (∫ w, ((parisiFreeQuantile νr.val D.s w : ℝ)-C w)^2 ∂freeRanks D.s) at hmin
    rw [hzero]
    have hb := mul_le_mul_of_nonneg_left hp hA.le
    nlinarith only [hmin, hb]
  have hDeriv := hasDerivWithinAt_vectorMeasureFunctional_mix_deficit
    D.positiveSize μ ν.val D.β (oldTime D) D.s D.positiveBeta.ne' htime
  have hmove := moved_integral D ν B q y hδ.le hB hν (hg.comp continuous_subtype_val)
  change (∫ x : Level, g x ∂(ν.val : Measure Level)) -
    (∫ x : Level, g x ∂(μ : Measure Level)) = δ * (g y-g q) at hmove
  have hF : HasDerivWithinAt F (2*A*(δ*(g y-g q))) (Icc (0:ℝ) 1) 0 := by
    change HasDerivWithinAt F (((1-oldTime D)*D.β^2)/2 *
      ((∫ x : Level, g x ∂(ν.val : Measure Level)) - (∫ x : Level, g x ∂(μ : Measure Level))))
      (Icc (0:ℝ) 1) 0 at hDeriv
    have hA' : ((1-oldTime D)*D.β^2)/2 = 2*A := by
      dsimp only [A, fieldSpeed, oldTime]
      ring
    rw [hmove, hA'] at hDeriv
    exact hDeriv
  have hDeriv' := hF.add ((hasDerivAt_id (0:ℝ)).const_mul (A*δ*cost)).hasDerivWithinAt
  have hlocal : Icc (0:ℝ) 1 ∈ nhdsWithin 0 (Ioi (0:ℝ)) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr'
    exact ⟨hr.le, hr'.le⟩
  have hnonneg : 0 ≤ 2*A*(δ*(g y-g q)) + A*δ*cost*1 := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi :
      (0 : ℝ) ∉ Ioi (0 : ℝ))).mp (hDeriv'.mono_of_mem_nhdsWithin hlocal)
    apply ge_of_tendsto hslope
    filter_upwards [self_mem_nhdsWithin, hlocal] with r hr hr'
    rw [slope_def_field, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hminimum r hr')) hr.le
  have htaylor := vectorOverlapDeficit_taylor (n := D.N) μ D.β (oldTime D) D.s
    D.positiveBeta.ne' htime q y q.property y.property
  let m := vectorMeanOverlapReal (n := D.N) μ D.β (oldTime D) D.s (oldTimeBound D) q
  change g y ≤ g q + ((q : ℝ)-m)*((y : ℝ)-q) + ((y : ℝ)-q)^2/2 at htaylor
  have htaylor' : g y-g q ≤ ((q : ℝ)-m)*((y : ℝ)-q) + ((y : ℝ)-q)^2/2 := by
    linarith only [htaylor]
  have hmain := mul_le_mul_of_nonneg_left htaylor'
    (show 0 ≤ 2*A*δ from by positivity)
  have hcoef : 0 < 2*A*δ := by positivity
  refine nonneg_of_mul_nonneg_right ?_ hcoef
  calc
    0 ≤ 2*A*(δ*(g y-g q)) + A*δ*cost*1 := hnonneg
    _ = (2*A*δ)*(g y-g q) + A*δ*cost := by ring
    _ ≤ (2*A*δ)*(((q : ℝ)-m)*((y : ℝ)-q) + ((y : ℝ)-q)^2/2) + A*δ*cost :=
      add_le_add_left hmain _
    _ = (2*A*δ)*(((y : ℝ)-q)*((q : ℝ)+y-m-C t)) := by dsimp only [cost, c]; ring

private theorem penalized_atomless (D : Trial) {C : ℝ → ℝ} (hP : Penalized D C)
    (hC : StrictMonoOn C (Ioo 0 (1-D.s))) (q : Level) : freeMeasure D {q} = 0 := by
  by_contra hq
  obtain ⟨u, hu, v, hv, huv, hqu, hqv, hmass⟩ := atom_rank_interval D q hq
  let a := (3*u+v)/4
  let b := (u+3*v)/4
  let δ := (v-u)/8
  have hua : u < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hbv : b < v := by dsimp [b]; linarith
  have ha : a ∈ Ioo 0 (1-D.s) := ⟨hu.1.trans hua, (hab.trans hbv).trans hv.2⟩
  have hb : b ∈ Ioo 0 (1-D.s) := ⟨ha.1.trans hab, hbv.trans hv.2⟩
  have hCab := hC ha hb hab
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδmass : ENNReal.ofReal δ ≤ freeMeasure D {q} :=
    (ENNReal.ofReal_le_ofReal (by dsimp [δ]; linarith)).trans hmass
  have hδu : δ < a-u := by dsimp [δ,a]; linarith
  have hδv : δ < v-b := by dsimp [δ,b]; linarith
  let m := vectorMeanOverlapReal (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hm : 0 ≤ m ∧ m ≤ 1 := vectorMeanOverlapReal_nonneg_le_one _ _ _ _ _ _
  have left (h0 : 0 < (q : ℝ)) : 2*(q : ℝ)-m ≤ C a := by
    by_contra! h
    let d := min (q : ℝ) (2*(q : ℝ)-m-C a) / 2
    have hd0 : 0 < min (q : ℝ) (2*(q : ℝ)-m-C a) := lt_min h0 (by linarith)
    have hd : 0 < d := div_pos hd0 (by norm_num)
    have hd' : d < min (q : ℝ) (2*(q : ℝ)-m-C a) := by
      dsimp only [d]
      linarith
    let y : Level := ⟨(q : ℝ)-d, sub_nonneg.mpr (hd'.le.trans (min_le_left _ _)),
      (sub_le_self _ hd.le).trans q.property.2⟩
    have hy : y < q := Subtype.coe_lt_coe.mp (sub_lt_self _ hd)
    have htest := transfer_necessary D hP ha hu hqu hδ hδmass (Or.inr ⟨hy, hδu⟩)
    change 0 ≤ ((q : ℝ)-d-q)*((q : ℝ)+((q : ℝ)-d)-m-C a) at htest
    have hd'' := hd'.trans_le (min_le_right _ _)
    exact (mul_neg_of_neg_of_pos (by linarith : (q : ℝ)-d-q < 0)
      (by linarith : 0 < (q : ℝ)+((q : ℝ)-d)-m-C a)).not_ge htest
  have right (h1 : (q : ℝ) < 1) : C b ≤ 2*(q : ℝ)-m := by
    by_contra! h
    let d := min (1-(q : ℝ)) (C b-2*(q : ℝ)+m) / 2
    have hd0 : 0 < min (1-(q : ℝ)) (C b-2*(q : ℝ)+m) :=
      lt_min (sub_pos.mpr h1) (by linarith)
    have hd : 0 < d := div_pos hd0 (by norm_num)
    have hd' : d < min (1-(q : ℝ)) (C b-2*(q : ℝ)+m) := by
      dsimp only [d]
      linarith
    let y : Level := ⟨(q : ℝ)+d, add_nonneg q.property.1 hd.le, by
      have hd'' := hd'.trans_le (min_le_left _ _)
      linarith⟩
    have hy : q < y := Subtype.coe_lt_coe.mp (lt_add_of_pos_right _ hd)
    have htest := transfer_necessary D hP hb hv hqv hδ hδmass (Or.inl ⟨hy, hδv⟩)
    change 0 ≤ ((q : ℝ)+d-q)*((q : ℝ)+((q : ℝ)+d)-m-C b) at htest
    have hd'' := hd'.trans_le (min_le_right _ _)
    exact (mul_neg_of_pos_of_neg (by linarith : 0 < (q : ℝ)+d-q)
      (by linarith : (q : ℝ)+((q : ℝ)+d)-m-C b < 0)).not_ge htest
  rcases lt_or_eq_of_le q.property.1 with h0 | h0
  · rcases lt_or_eq_of_le q.property.2 with h1 | h1
    · exact hCab.not_ge ((right h1).trans (left h0))
    · linarith [left h0, hm.2, (hP.2.1.2.2 b hb).2]
  · have h1 : (q : ℝ) < 1 := by rw [← h0]; norm_num
    linarith [right h1, hm.1, (hP.2.1.2.2 a ha).1]

private theorem domain_atomless (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (htag : tag ≠ .ordinary) (q : Level) :
    freeMeasure D {q} = 0 := by
  have hN := hD.2.1
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard =>
    have h : HardTrial D := hD.2.2.2.2.2.2
    obtain ⟨O, _, _, hP⟩ := h
    exact penalized_atomless D hP
      (hard_center_strict (atProfile D O) hN hP.1 hP.2.1) q
  | middle =>
    have h : MiddleTrial D := hD.2.2.2.2.2.2
    obtain ⟨_, O, _, hP⟩ := h
    exact penalized_atomless D hP ((middle_center_strict (atProfile D O) hN).strictMonoOn _) q

public theorem compensatedSourceVertexAtomCharges_of_deps :
    CompensatedSourceVertexAtomChargesStatement := by
  refine ⟨cluster_degree, address_ranks, address_mass, ?_⟩
  intro D K tag hD k H i _
  let T := H.skeleton
  refine ⟨vertex_formula D T i, ?_, vertex_terminal D T i, ?_⟩
  · intro h
    change T.level i = 0 at h
    change cdf D (T.level i) - (freeMeasure D).real {T.level i} = D.s
    rw [h]
    exact free_root D
  · intro htag
    have hatom (q : Level) : (freeMeasure D).real {q} = 0 := by
      rw [Measure.real, domain_atomless D K tag hD htag q, ENNReal.toReal_zero]
    refine ⟨hatom _, ?_, ?_⟩
    · intro h
      change T.level i = 0 at h
      change cdf D (T.level i) = D.s
      rw [h]
      simpa [hatom] using free_root D
    · intro h
      change T.level i = 1 at h
      have hcharge := vertex_formula D T i
      have hterminal := vertex_terminal D T i h
      rw [hatom, h, cdf_one] at hcharge
      rw [h] at hterminal ⊢
      linarith only [hcharge, hterminal]

end SKUpper
