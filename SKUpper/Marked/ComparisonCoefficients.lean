module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section

open Set
open scoped BigOperators Classical

namespace SKUpper

namespace Comparison

def addressFiber {k l : ℕ} (D : Trial) {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (target : AddressChoice J.vertices) :
    List (AddressChoice H.vertices) :=
  let vertices := Finset.univ.toList
  let candidates := match target with
    | .inl j => (vertices.filter (fun i => decide (C.vertex i = j))).map Sum.inl
    | .inr (j,w) => (vertices.filter (fun i => decide (C.vertex i = j))).map (fun i => .inr (i,w))
  candidates.filter (fun b => decide (legalChoice D H.skeleton b ∧
    OffStripChoice (p := p) (q := q) (H := H) D b))

def appendFiber {k l : ℕ} (D : Trial) {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) (target : WithinMove J.vertices l) :
    List (WithinMove H.vertices k) :=
  let fiber := addressFiber D C
  match target with
  | .oldPair i j h => [.oldPair (C.spin.symm i) (C.spin.symm j) (fun e => h (C.spin.symm.injective e))]
  | .oldFresh i b => (fiber b).map (.oldFresh (C.spin.symm i))
  | .separate b c => (fiber b).flatMap (fun i => (fiber c).map (.separate i))
  | .same b => (fiber b).map .same
  | .branch b w => ((fiber b).map (fun i => .branch i w)).filter (fun u =>
    decide (OffStripMove (p := p) (q := q) D H u))

def AppendFiberExact {k l : ℕ} (D : Trial) {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) : Prop :=
  ∀ target, (appendFiber D C target).Nodup ∧
    ∀ u, u ∈ appendFiber D C target ↔ OffStripMove (p := p) (q := q) D H u ∧ C.move u = target

def tagWeightDelta {k l : ℕ} (D : Trial) {p q : Level}
    {H : HistoryTree k} {J : HistoryTree l} (C : ExteriorCollapse p q H J) : ℝ :=
  ((outgoingCount H.skeleton C.late : ℝ)-1) * (cdf D p-cdf D q)

end Comparison

open Comparison
variable {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}

theorem collapse_early_ne_late (C : ExteriorCollapse p q H J) : C.early ≠ C.late := by
  intro h
  have eq : q = p := C.earlyLevel.symm.trans ((congrArg H.skeleton.level h).trans C.lateLevel)
  exact C.strict.ne eq

theorem collapse_addressFiber_mem (D : Trial) (C : ExteriorCollapse p q H J)
    (t : AddressChoice J.vertices) (b : AddressChoice H.vertices) :
    b ∈ addressFiber D C t ↔ legalChoice D H.skeleton b ∧
      OffStripChoice (p := p) (q := q) (H := H) D b ∧ C.choice b = t := by
  cases t <;> cases b <;>
    simp [addressFiber, ExteriorCollapse.choice, and_left_comm, and_assoc, and_comm]
  grind

theorem collapse_addressFiber_nodup (D : Trial) (C : ExteriorCollapse p q H J)
    (t : AddressChoice J.vertices) : (addressFiber D C t).Nodup := by
  unfold addressFiber
  cases t with
  | inl i =>
    exact (((Finset.nodup_toList _).filter _).map Sum.inl_injective).filter _
  | inr x =>
    exact (((Finset.nodup_toList _).filter _).map
      (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1)).filter _

theorem collapse_fusedAddressFiber (D : Trial) (C : ExteriorCollapse p q H J) :
    List.Perm (addressFiber D C (.inl (C.vertex C.early))) [.inl C.early, .inl C.late] := by
  apply (List.perm_ext_iff_of_nodup (collapse_addressFiber_nodup D C _) (by
    simp [collapse_early_ne_late C])).mpr
  intro b
  rw [collapse_addressFiber_mem]
  cases b with
  | inl i =>
    simp only [legalChoice, OffStripChoice, ExteriorCollapse.choice, true_and, Sum.inl.injEq,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hi
      rcases C.identifies i C.early hi with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact False.elim (collapse_early_ne_late C h)
      · exact Or.inr h
    · rintro (rfl | rfl)
      · rfl
      · exact C.fuse.symm
  | inr bw =>
    simp [ExteriorCollapse.choice]

theorem collapse_otherStructuralAddressFiber (D : Trial) (C : ExteriorCollapse p q H J)
    (i : Fin (H.vertices+1)) (he : i ≠ C.early) (hl : i ≠ C.late) :
    List.Perm (addressFiber D C (.inl (C.vertex i))) [.inl i] := by
  apply (List.perm_ext_iff_of_nodup (collapse_addressFiber_nodup D C _) (by simp)).mpr
  intro b
  rw [collapse_addressFiber_mem]
  cases b with
  | inl j =>
    simp only [legalChoice, OffStripChoice, ExteriorCollapse.choice, true_and, Sum.inl.injEq,
      List.mem_singleton]
    constructor
    · intro hj
      rcases C.identifies j i hj with h | ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact False.elim (hl h)
      · exact False.elim (he h)
    · rintro rfl
      rfl
  | inr bw =>
    simp [ExteriorCollapse.choice]

theorem collapse_addressLevel_lt (D : Trial) (C : ExteriorCollapse p q H J)
    (b : AddressChoice H.vertices) (r : Level) (hr : r ∉ Icc q p) :
    (choiceAddress D H.skeleton b).2 < r ↔ (choiceAddress D J.skeleton (C.choice b)).2 < r := by
  cases b with
  | inl i =>
    simp only [choiceAddress, ExteriorCollapse.choice, C.keepLevel]
    split_ifs with hi
    · rw [hi, C.lateLevel]
      constructor
      · exact lt_trans C.strict
      · intro h
        exact lt_of_not_ge (fun h' => hr ⟨h.le, h'⟩)
    · rfl
  | inr ir => rfl

theorem collapse_cdf_at_early (D : Trial) (C : ExteriorCollapse p q H J) :
    cdf D (J.skeleton.level (C.vertex C.early)) = cdf D q := by
  rw [C.keepLevel, ite_eq_right (collapse_early_ne_late C), C.earlyLevel]

theorem collapse_fused_doubleChild (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hweight : FusedStructuralWeightStatement) :
    ((appendFiber D C (.same (.inl (C.vertex C.early)))).map
      (fun u => u.coefficient D H.skeleton)).sum -
    (WithinMove.same (.inl (C.vertex C.early))).coefficient D J.skeleton =
    cdf D q * tagWeightDelta D C +
      (cdf D p - cdf D q) * addressCoefficient D H.skeleton (.inl C.late) := by
  have hw := hweight D p q k H J C
  change addressCoefficient D H.skeleton (.inl C.early) +
    addressCoefficient D H.skeleton (.inl C.late) -
    addressCoefficient D J.skeleton (.inl (C.vertex C.early)) = tagWeightDelta D C at hw
  have hp := (collapse_fusedAddressFiber D C).map
    (fun b => (WithinMove.same b).coefficient D H.skeleton)
  unfold appendFiber
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [hp.sum_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    WithinMove.coefficient, choiceAddress, C.earlyLevel, C.lateLevel, collapse_cdf_at_early]
  rw [← hw]
  ring

theorem collapse_rankLegal_iff (D : Trial) (C : ExteriorCollapse p q H J)
    (i : Fin (H.vertices+1)) (hi : i ≠ C.late) (w : ℝ)
    (hw : freeQuantile D w ∉ Icc q p) :
    legalChoice D H.skeleton (.inr (i,w)) ↔
      legalChoice D J.skeleton (.inr (C.vertex i,w)) := by
  simp only [legalChoice, legalAddress, C.keepLevel i, ite_eq_right hi, C.parent i hi]
  rw [C.keepLevel]
  split_ifs with hp
  · rw [hp, C.lateLevel]
    have hcompare : p < freeQuantile D w ↔ q < freeQuantile D w := by
      constructor
      · exact lt_trans C.strict
      · intro h
        exact lt_of_not_ge (fun h' => hw ⟨h.le, h'⟩)
    simp only [mem_Ioo, hcompare]
  · rfl

theorem collapse_rankIllegal_at_late (D : Trial) (C : ExteriorCollapse p q H J)
    (w : ℝ) (hw : freeQuantile D w ∉ Icc q p) :
    ¬ legalChoice D H.skeleton (.inr (C.late,w)) := by
  simp only [legalChoice, legalAddress, C.lateParent, C.earlyLevel, C.lateLevel]
  rintro ⟨_, h | h⟩
  · exact hw ⟨h ▸ C.strict.le, h.le⟩
  · exact hw ⟨h.1.le, h.2.le⟩

theorem collapse_offStripRankFiber (D : Trial) (C : ExteriorCollapse p q H J)
    (i : Fin (H.vertices+1)) (hi : i ≠ C.late) (w : ℝ)
    (hw : OffStripChoice (p := p) (q := q) (H := J) D (.inr (C.vertex i,w)))
    (hlegal : legalChoice D J.skeleton (.inr (C.vertex i,w))) :
    List.Perm (addressFiber D C (.inr (C.vertex i,w))) [.inr (i,w)] := by
  apply (List.perm_ext_iff_of_nodup (collapse_addressFiber_nodup D C _) (by simp)).mpr
  intro b
  rw [collapse_addressFiber_mem]
  cases b with
  | inl j =>
    simp [ExteriorCollapse.choice]
  | inr jw =>
    obtain ⟨j,u⟩ := jw
    simp only [ExteriorCollapse.choice, Sum.inr.injEq, Prod.mk.injEq, List.mem_singleton]
    constructor
    · rintro ⟨hj, _, heq, rfl⟩
      rcases C.identifies j i heq with rfl | ⟨_, h⟩ | ⟨rfl, _⟩
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hi h)
      · exact False.elim (collapse_rankIllegal_at_late D C u hw hj)
    · rintro ⟨hji,huw⟩
      subst j
      subst u
      exact ⟨(collapse_rankLegal_iff D C i hi w hw).2 hlegal, hw, rfl, rfl⟩

theorem collapse_addressFiber_pullback (D : Trial) (C : ExteriorCollapse p q H J)
    (t : AddressChoice J.vertices)
    (b : AddressChoice H.vertices) (h : b ∈ addressFiber D C t) :
    C.choice b = t ∧ (choiceAddress D H.skeleton b).2 = (choiceAddress D J.skeleton t).2 ∨
    t = .inl (C.vertex C.early) ∧ b = .inl C.late := by
  have heq := (collapse_addressFiber_mem D C t b).mp h |>.2.2
  subst t
  cases b with
  | inr iw => exact Or.inl ⟨rfl, rfl⟩
  | inl i =>
    by_cases hi : i = C.late
    · subst i
      exact Or.inr ⟨congrArg Sum.inl C.fuse.symm, rfl⟩
    · exact Or.inl ⟨rfl, (by simpa only [hi, ite_false, choiceAddress, ExteriorCollapse.choice] using (C.keepLevel i).symm)⟩

set_option maxHeartbeats 800000 in
theorem collapse_appendFiber_mem (D : Trial) (C : ExteriorCollapse p q H J)
    (t : WithinMove J.vertices l) (u : WithinMove H.vertices k) :
    u ∈ appendFiber D C t ↔ OffStripMove (p := p) (q := q) D H u ∧ C.move u = t := by
  cases t <;> cases u <;>
    simp [appendFiber, OffStripMove, ExteriorCollapse.move, collapse_addressFiber_mem,
      and_left_comm, and_assoc, and_comm, C.spin.symm_apply_eq]
  all_goals grind

theorem collapse_appendFiber_nodup (D : Trial) (C : ExteriorCollapse p q H J)
    (t : WithinMove J.vertices l) : (appendFiber D C t).Nodup := by
  cases t with
  | oldPair i j h => simp [appendFiber]
  | oldFresh i b =>
    exact (collapse_addressFiber_nodup D C b).map (fun _ _ h => WithinMove.oldFresh.inj h |>.2)
  | separate b c =>
    apply List.nodup_flatMap.mpr
    refine ⟨(fun a _ => (collapse_addressFiber_nodup D C c).map
      (fun _ _ h => WithinMove.separate.inj h |>.2)), ?_⟩
    apply (collapse_addressFiber_nodup D C b).imp
    intro a b hab u hua hub
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hua
    obtain ⟨_, _, he⟩ := List.mem_map.1 hub
    exact hab (WithinMove.separate.inj he |>.1).symm
  | same b => exact (collapse_addressFiber_nodup D C b).map (fun _ _ h => WithinMove.same.inj h)
  | branch b w =>
    exact ((collapse_addressFiber_nodup D C b).map (fun _ _ h => WithinMove.branch.inj h |>.1)).filter _

theorem collapse_appendFiberExact (D : Trial) (C : ExteriorCollapse p q H J) :
    AppendFiberExact D C :=
  fun t => ⟨collapse_appendFiber_nodup D C t, collapse_appendFiber_mem D C t⟩

theorem collapse_offStrip_addressWeight (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hdegree : CollapseDegreeStatement)
    (hweight : FusedStructuralWeightStatement) (t : AddressChoice J.vertices)
    (ht : legalChoice D J.skeleton t) (hoff : OffStripChoice (p := p) (q := q) (H := J) D t) :
    ((addressFiber D C t).map (addressCoefficient D H.skeleton)).sum -
      addressCoefficient D J.skeleton t =
      if t = .inl (C.vertex C.early) then tagWeightDelta D C else 0 := by
  obtain ⟨hfused, hother⟩ := hdegree p q k H J C
  cases t with
  | inl v =>
    obtain ⟨i, rfl⟩ := C.onto v
    by_cases he : i = C.early
    · subst i
      rw [ite_eq_left rfl, ((collapse_fusedAddressFiber D C).map _).sum_eq]
      simpa [tagWeightDelta] using hweight D p q k H J C
    by_cases hl : i = C.late
    · subst i
      simp only [← C.fuse]
      rw [ite_eq_left trivial, ((collapse_fusedAddressFiber D C).map _).sum_eq]
      simpa [tagWeightDelta] using hweight D p q k H J C
    have hv : C.vertex i ≠ C.vertex C.early := by
      intro h
      rcases C.identifies i C.early h with h | ⟨_, h⟩ | ⟨h, _⟩
      · exact he h
      · exact collapse_early_ne_late C h
      · exact hl h
    rw [ite_eq_right (fun h => hv (Sum.inl.inj h)), ((collapse_otherStructuralAddressFiber D C i he hl).map _).sum_eq]
    simp [addressCoefficient, legalChoice, C.keepLevel i, hl, hother i he hl]
  | inr vw =>
    obtain ⟨v,w⟩ := vw
    obtain ⟨i, rfl⟩ := C.onto v
    have hfor (j : Fin (H.vertices+1)) (hn : j ≠ C.late) (hji : C.vertex j = C.vertex i) :
        ((addressFiber D C (.inr (C.vertex i,w))).map (addressCoefficient D H.skeleton)).sum = 1 := by
      rw [← hji] at ht hoff ⊢
      rw [((collapse_offStripRankFiber D C j hn w hoff ht).map _).sum_eq]
      simp [addressCoefficient, (collapse_rankLegal_iff D C j hn w hoff).2 ht]
    have hsum : ((addressFiber D C (.inr (C.vertex i,w))).map (addressCoefficient D H.skeleton)).sum = 1 := by
      by_cases h : i = C.late
      · exact hfor C.early (collapse_early_ne_late C) (h ▸ C.fuse)
      · exact hfor i h rfl
    simp [hsum, addressCoefficient, ht]

theorem collapse_oldFresh_coefficients (D : Trial) (C : ExteriorCollapse p q H J)
    (i : Fin l) (b : AddressChoice J.vertices) :
    ((appendFiber D C (.oldFresh i b)).map (fun u => u.coefficient D H.skeleton)).sum =
      -2 * ((addressFiber D C b).map (addressCoefficient D H.skeleton)).sum := by
  simp only [appendFiber, List.map_map, Function.comp_def, WithinMove.coefficient,
    List.sum_map_mul_left]

theorem collapse_separate_coefficients (D : Trial) (C : ExteriorCollapse p q H J)
    (b c : AddressChoice J.vertices) :
    ((appendFiber D C (.separate b c)).map (fun u => u.coefficient D H.skeleton)).sum =
      ((addressFiber D C b).map (addressCoefficient D H.skeleton)).sum *
      ((addressFiber D C c).map (addressCoefficient D H.skeleton)).sum := by
  unfold appendFiber
  change (((addressFiber D C b).flatMap (fun a => (addressFiber D C c).map
    (WithinMove.separate a))).map (fun u => u.coefficient D H.skeleton)).sum = _
  generalize addressFiber D C b = w
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [WithinMove.coefficient] at ih
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, WithinMove.coefficient, List.sum_map_mul_left, List.map_cons, List.sum_cons,
      ih, add_mul]

theorem collapse_branch_coefficients (D : Trial) (C : ExteriorCollapse p q H J)
    (b : AddressChoice J.vertices) (w : ℝ) (hw : w ∈ Ioo 0 (1-D.s))
    (hoff : freeQuantile D w ∉ Icc q p)
    (hafter : (choiceAddress D J.skeleton b).2 < freeQuantile D w) :
    ((appendFiber D C (.branch b w)).map (fun u => u.coefficient D H.skeleton)).sum =
      ((addressFiber D C b).map (addressCoefficient D H.skeleton)).sum := by
  let moves : List (WithinMove H.vertices k) := (addressFiber D C b).map (fun a => WithinMove.branch a w)
  have hfilter : moves.filter (fun u => decide (OffStripMove (p := p) (q := q) D H u)) = moves := by
    apply List.filter_eq_self.mpr
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ha₁, ha₂, ha₃⟩ := (collapse_addressFiber_mem D C b a).mp ha
    have hlt : (choiceAddress D H.skeleton a).2 < freeQuantile D w :=
      (collapse_addressLevel_lt D C a _ hoff).mpr (ha₃ ▸ hafter)
    simp [OffStripMove, ha₁, ha₂, hw, hlt, hoff]
  unfold appendFiber
  change ((moves.filter _).map _).sum = _
  rw [hfilter]
  simp only [moves, List.map_map, Function.comp_def, WithinMove.coefficient, hw, true_and]
  congr 1
  apply List.map_congr_left
  intro a ha
  obtain ⟨_, _, hc⟩ := (collapse_addressFiber_mem D C b a).mp ha
  rw [ite_eq_left ((collapse_addressLevel_lt D C a _ hoff).mpr (hc ▸ hafter))]

def addressWeightDiscrepancy (D : Trial) (C : ExteriorCollapse p q H J)
    (b : AddressChoice J.vertices) : ℝ :=
  if b = .inl (C.vertex C.early) then tagWeightDelta D C else 0

theorem collapse_offStrip_doubleChild (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hdegree : CollapseDegreeStatement)
    (hweight : FusedStructuralWeightStatement) (b : AddressChoice J.vertices)
    (hb : legalChoice D J.skeleton b)
    (hoff : OffStripChoice (p := p) (q := q) (H := J) D b) :
    ((appendFiber D C (.same b)).map (fun u => u.coefficient D H.skeleton)).sum -
      (WithinMove.same b).coefficient D J.skeleton =
      if b = .inl (C.vertex C.early) then
        cdf D q * tagWeightDelta D C +
          (cdf D p-cdf D q) * addressCoefficient D H.skeleton (.inl C.late)
      else 0 := by
  by_cases h : b = .inl (C.vertex C.early)
  · subst b
    rw [ite_eq_left rfl]
    exact collapse_fused_doubleChild D C hweight
  rw [ite_eq_right h]
  have hw := collapse_offStrip_addressWeight D C hdegree hweight b hb hoff
  rw [ite_eq_right h, sub_eq_zero] at hw
  have hcdf (a : AddressChoice H.vertices) (ha : a ∈ addressFiber D C b) :
      cdf D (choiceAddress D H.skeleton a).2 = cdf D (choiceAddress D J.skeleton b).2 := by
    rcases collapse_addressFiber_pullback D C b a ha with ⟨_, he⟩ | ⟨he, _⟩
    · rw [he]
    · contradiction
  have hmap : ((appendFiber D C (.same b)).map (fun u => u.coefficient D H.skeleton)) =
      (addressFiber D C b).map (fun a =>
        cdf D (choiceAddress D J.skeleton b).2 * addressCoefficient D H.skeleton a) := by
    simp only [appendFiber, List.map_map, Function.comp_def, WithinMove.coefficient]
    apply List.map_congr_left
    intro a ha
    rw [hcdf a ha]
  rw [hmap, List.sum_map_mul_left, hw, WithinMove.coefficient, sub_self]

theorem telescope_updatedAppendWeights {U : Type} (first : List U)
    (a next : U → ℝ) (aTied bTied : ℝ) :
    (first.map (fun u => a u * next u)).sum - aTied * bTied =
      (first.map (fun u => a u * (next u-bTied))).sum +
        ((first.map a).sum-aTied) * bTied := by
  have hsub : (first.map (fun u => a u * (next u-bTied))).sum =
      (first.map (fun u => a u * next u)).sum - (first.map a).sum * bTied := by
    induction first with
    | nil => simp
    | cons i s ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ring
  rw [hsub]
  ring

theorem collapse_twoAppend_weights (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (A : AddressedSource D H) (B : AddressedSource D J)
    (v : WithinMove J.vertices k)
    (t : WithinMove ((v.apply B).after.vertices) (v.apply B).arity)
    (next : ∀ u : {u // u ∈ appendFiber D C v},
      ExteriorCollapse p q (u.val.apply A).after (v.apply B).after) :
    let first := (appendFiber D C v).attach
    let a := fun u : {u // u ∈ appendFiber D C v} => u.val.coefficient D H.skeleton
    let aTied := v.coefficient D J.skeleton
    let b := fun u => ((appendFiber D (next u) t).map
      (fun w => w.coefficient D (u.val.apply A).after.skeleton)).sum
    let bTied := t.coefficient D (v.apply B).after.skeleton
    (first.map (fun u => a u * b u)).sum - aTied * bTied =
      (first.map (fun u => a u * (b u-bTied))).sum + ((first.map a).sum-aTied) * bTied :=
  telescope_updatedAppendWeights _ _ _ _ _

theorem collapse_oldPair_discrepancy (D : Trial) (C : ExteriorCollapse p q H J)
    (i j : Fin l) (hij : i ≠ j) :
    ((appendFiber D C (.oldPair i j hij)).map (fun u => u.coefficient D H.skeleton)).sum -
      (WithinMove.oldPair i j hij).coefficient D J.skeleton = 0 := by
  simp [appendFiber, WithinMove.coefficient]

theorem collapse_oldFresh_discrepancy (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hdegree : CollapseDegreeStatement)
    (hweight : FusedStructuralWeightStatement) (i : Fin k) (b : AddressChoice J.vertices)
    (hb : legalChoice D J.skeleton b)
    (hoff : OffStripChoice (p := p) (q := q) (H := J) D b) :
    ((appendFiber D C (.oldFresh i b)).map (fun u => u.coefficient D H.skeleton)).sum -
      (WithinMove.oldFresh i b).coefficient D J.skeleton =
      -2 * addressWeightDiscrepancy D C b := by
  rw [collapse_oldFresh_coefficients, WithinMove.coefficient, ← mul_sub]
  congr 1
  exact collapse_offStrip_addressWeight D C hdegree hweight b hb hoff

theorem collapse_separate_discrepancy (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hdegree : CollapseDegreeStatement)
    (hweight : FusedStructuralWeightStatement) (b c : AddressChoice J.vertices)
    (hb : legalChoice D J.skeleton b) (hc : legalChoice D J.skeleton c)
    (hoffb : OffStripChoice (p := p) (q := q) (H := J) D b)
    (hoffc : OffStripChoice (p := p) (q := q) (H := J) D c) :
    ((appendFiber D C (.separate b c)).map (fun u => u.coefficient D H.skeleton)).sum -
      (WithinMove.separate b c).coefficient D J.skeleton =
      addressWeightDiscrepancy D C b *
        ((addressFiber D C c).map (addressCoefficient D H.skeleton)).sum +
      addressCoefficient D J.skeleton b * addressWeightDiscrepancy D C c := by
  rw [collapse_separate_coefficients, WithinMove.coefficient]
  unfold addressWeightDiscrepancy
  rw [← collapse_offStrip_addressWeight D C hdegree hweight b hb hoffb,
      ← collapse_offStrip_addressWeight D C hdegree hweight c hc hoffc]
  ring

theorem collapse_branch_discrepancy (D : Trial) {J : HistoryTree k}
    (C : ExteriorCollapse p q H J) (hdegree : CollapseDegreeStatement)
    (hweight : FusedStructuralWeightStatement) (b : AddressChoice J.vertices) (w : ℝ)
    (hoff : OffStripMove (p := p) (q := q) D J (.branch b w)) :
    ((appendFiber D C (.branch b w)).map (fun u => u.coefficient D H.skeleton)).sum -
      (WithinMove.branch b w).coefficient D J.skeleton = addressWeightDiscrepancy D C b := by
  obtain ⟨hb, hoffb, hw, hwafter, hwoff⟩ := hoff
  rw [collapse_branch_coefficients D C b w hw hwoff hwafter, WithinMove.coefficient,
    ite_eq_left ⟨hw, hwafter⟩]
  exact collapse_offStrip_addressWeight D C hdegree hweight b hb hoffb

end SKUpper
