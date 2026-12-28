module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace SKUpper.Marked
open SKUpper

private def children {v k : ℕ} (T : MarkedSkeleton v k) (P : Fin (v+1) → Prop) :=
  Finset.univ.filter (fun i => i ≠ 0 ∧ P (T.parent i))

private def terminals {v k : ℕ} (T : MarkedSkeleton v k) (P : Fin (v+1) → Prop) :=
  Finset.univ.filter (fun i => P (T.terminal i))

private theorem disjoint_count {α : Type} [Fintype α] {β : Type} (f : α → β)
    (P : α → Prop) {a b : β} (hab : a ≠ b) :
    (Finset.univ.filter (fun i => P i ∧ (f i = a ∨ f i = b))).card =
      (Finset.univ.filter (fun i => P i ∧ f i = a)).card +
      (Finset.univ.filter (fun i => P i ∧ f i = b)).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext i
    simp [and_or_left]
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hab (hi.2.symm.trans hj.2)

variable {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
variable (C : ExteriorCollapse p q H J)

private theorem early_ne_late : C.early ≠ C.late := by
  intro h
  exact C.strict.ne (C.earlyLevel.symm.trans ((congrArg H.skeleton.level h).trans C.lateLevel))

private theorem late_ne_root : C.late ≠ 0 := by
  intro h
  have hp : p = 0 := C.lateLevel.symm.trans ((congrArg H.skeleton.level h).trans H.skeleton.rootLevel)
  exact (not_lt_of_ge (show (0 : Level) ≤ q from bot_le)) (hp ▸ C.strict)

private theorem inj_away {a b : Fin (H.vertices+1)} (ha : a ≠ C.late) (hb : b ≠ C.late)
    (h : C.vertex a = C.vertex b) : a = b := by
  rcases C.identifies a b h with e | e | e
  · exact e
  · exact (hb e.2).elim
  · exact (ha e.1).elim

private theorem fiber_fused (i : Fin (H.vertices+1)) :
    C.vertex i = C.vertex C.early ↔ i = C.early ∨ i = C.late := by
  constructor
  · intro h
    rcases C.identifies _ _ h with e | e | e
    · exact Or.inl e
    · exact Or.inl e.1
    · exact Or.inr e.1
  · rintro (rfl | rfl)
    · rfl
    · exact C.fuse.symm

private theorem fiber_single {i : Fin (H.vertices+1)} (he : i ≠ C.early) (hl : i ≠ C.late)
    (j : Fin (H.vertices+1)) : C.vertex j = C.vertex i ↔ j = i := by
  constructor
  · intro h
    rcases C.identifies _ _ h with e | e | e
    · exact e
    · exact (hl e.2).elim
    · exact (he e.2).elim
  · rintro rfl
    rfl

private theorem children_erase (u : Fin (J.vertices+1)) :
    ((children H.skeleton (fun i => C.vertex i = u)).erase C.late).card =
      (children J.skeleton (· = u)).card := by
  apply Finset.card_bij (fun i _ => C.vertex i)
  · intro i hi
    simp only [Finset.mem_erase, children, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨fun h => hi.2.1 (inj_away C hi.1 (late_ne_root C).symm (h.trans C.root.symm)),
      (C.parent i hi.1).trans hi.2.2⟩
  · intro i hi j hj h
    exact inj_away C (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj).1 h
  · intro j hj
    obtain ⟨i, hi⟩ := C.onto j
    have rep : ∃ a, a ≠ C.late ∧ C.vertex a = j := by
      by_cases h : i = C.late
      · exact ⟨C.early, early_ne_late C, C.fuse.trans (h ▸ hi)⟩
      · exact ⟨i, h, hi⟩
    obtain ⟨a, ha, rfl⟩ := rep
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_erase, children, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ha, fun eq => hj.1 (eq ▸ C.root), (C.parent a ha).symm.trans hj.2⟩

private theorem terminals_card (u : Fin (J.vertices+1)) :
    (terminals H.skeleton (fun i => C.vertex i = u)).card =
      (terminals J.skeleton (· = u)).card := by
  apply Finset.card_bij (fun i _ => C.spin i)
  · intro i hi
    simpa [terminals, C.terminals] using hi
  · intro i _ j _ eq
    exact C.spin.injective eq
  · intro j hj
    obtain ⟨i,rfl⟩ := C.spin.surjective j
    exact ⟨i, by simpa [terminals, C.terminals] using hj, rfl⟩

theorem collapseDegree : CollapseDegreeStatement := by
  intro p q k H J C
  constructor
  · let P := fun i => C.vertex i = C.vertex C.early
    have mem : C.late ∈ children H.skeleton P := by
      simp [children, P, late_ne_root C, C.lateParent]
    have edges := children_erase C (C.vertex C.early)
    have del := Finset.card_erase_add_one mem
    have spins := terminals_card C (C.vertex C.early)
    have ce := disjoint_count H.skeleton.parent (· ≠ 0) (early_ne_late C)
    have ct := disjoint_count H.skeleton.terminal (fun _ => True) (early_ne_late C)
    simp only [true_and] at ct
    unfold P at mem del
    simp only [children, fiber_fused] at edges del
    simp only [terminals, fiber_fused] at spins
    unfold outgoingCount
    rw [← edges, ← spins, ← Nat.add_right_comm, del]
    rw [add_add_add_comm]
    apply congrArg₂ Nat.add
    · convert! ce using 1 <;> congr 2 <;> ext <;> simp
    · convert! ct using 1
  · intro i he hl
    have absent : C.late ∉ children H.skeleton (fun j => C.vertex j = C.vertex i) := by
      simp [children, C.lateParent, fiber_single C he hl, Ne.symm he]
    have edges := children_erase C (C.vertex i)
    rw [Finset.erase_eq_of_notMem absent] at edges
    have spins := terminals_card C (C.vertex i)
    simp only [children, fiber_single C he hl] at edges
    simp only [terminals, fiber_single C he hl] at spins
    exact congrArg₂ Nat.add edges.symm spins.symm

theorem fusedStructuralWeight : FusedStructuralWeightStatement := by
  intro D p q k H J C
  have hd := (collapseDegree p q k H J C).1
  have hf := C.keepLevel C.early
  simp only [ite_eq_right_iff.mpr (fun h => (early_ne_late C h).elim), C.earlyLevel] at hf
  simp only [addressCoefficient, legalChoice, ite_true, C.earlyLevel, C.lateLevel, hf]
  have hr : (outgoingCount J.skeleton (C.vertex C.early) : ℝ) + 1 =
      (outgoingCount H.skeleton C.early : ℝ) + (outgoingCount H.skeleton C.late : ℝ) := by
    exact_mod_cast hd
  rw [show (outgoingCount J.skeleton (C.vertex C.early) : ℝ) =
    (outgoingCount H.skeleton C.early : ℝ) + (outgoingCount H.skeleton C.late : ℝ) - 1 by linarith]
  ring

end SKUpper.Marked
