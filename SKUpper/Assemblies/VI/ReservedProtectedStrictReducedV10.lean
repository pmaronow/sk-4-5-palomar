module
public import SKUpper.Assemblies.VI.ReservedProtectedStrictShapeV10
public import SKUpper.Assemblies.VI.ReservedNativeClassPromotionV6

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

structure ReservedStrictReducedV10 {v : ℕ} (T : MarkedSkeleton v 4) (p q : Level) where
  early : Fin (v+1)
  late : Fin (v+1)
  sides : Fin 2 → Fin (v+1)
  earlyLevel : T.level early = q
  lateLevel : T.level late = p
  earlyParent : T.parent early = 0
  lateParent : T.parent late = early
  terminalInjective : Function.Injective T.terminal
  leftParents : ∀ j, T.parent (T.terminal (protectedStrictLeftSpinV10 j)) = late
  sideParents : ∀ j, T.parent (sides j) = early
  rightCases : ∀ j, sides j = T.terminal (protectedStrictRightSpinV10 j) ∨
    (T.level (sides j) = p ∧ T.parent (T.terminal (protectedStrictRightSpinV10 j)) = sides j)
  sideInjective : Function.Injective sides
  side_ne_late : ∀ j, sides j ≠ late
  cover : ∀ i, i = 0 ∨ i = early ∨ i = late ∨ (∃ t, i = T.terminal t) ∨ ∃ j, i = sides j

def ReservedProtectedStrictShapeV10.reduced {H : HistoryTree 4} {p q : Level}
    (S : ReservedProtectedStrictShapeV10 H p q) : ReservedStrictReducedV10 H.skeleton p q :=
  ⟨S.early,S.late,S.sides,S.earlyLevel,S.lateLevel,S.earlyParent,S.lateParent,
    S.terminalInjective,S.leftParents,S.sideParents,S.rightCases,S.sideInjective,S.side_ne_late,S.cover⟩

namespace ReservedStrictReducedV10
variable {v : ℕ} {T : MarkedSkeleton v 4} {p q : Level} (S : ReservedStrictReducedV10 T p q)

def bare (j : Fin 2) : Prop := S.sides j = T.terminal (protectedStrictRightSpinV10 j)

theorem level_of_not_bare {j : Fin 2} (hj : ¬ S.bare j) : T.level (S.sides j) = p :=
  ((S.rightCases j).resolve_left hj).1

theorem right_parent_of_not_bare {j : Fin 2} (hj : ¬ S.bare j) :
    T.parent (T.terminal (protectedStrictRightSpinV10 j)) = S.sides j :=
  ((S.rightCases j).resolve_left hj).2

theorem right_parent_of_bare {j : Fin 2} (hj : S.bare j) :
    T.parent (T.terminal (protectedStrictRightSpinV10 j)) = S.early :=
  hj ▸ S.sideParents j

theorem side_bare_of_level_one {j : Fin 2} (hp : p < 1) (ht : T.level (S.sides j) = 1) :
    S.bare j := (S.rightCases j).resolve_right (fun h => hp.ne (h.1.symm.trans ht))

theorem leftRight (i j : Fin 2) :
    protectedStrictLeftSpinV10 i ≠ protectedStrictRightSpinV10 j := by
  intro h
  have e := congrArg Fin.val h
  change i.val = j.val+2 at e
  omega

theorem spinCases (i : Fin 4) :
    (∃ j, i = protectedStrictLeftSpinV10 j) ∨ ∃ j, i = protectedStrictRightSpinV10 j := by
  fin_cases i
  · exact Or.inl ⟨0,rfl⟩
  · exact Or.inl ⟨1,rfl⟩
  · exact Or.inr ⟨0,rfl⟩
  · exact Or.inr ⟨1,rfl⟩

theorem right_injective : Function.Injective protectedStrictRightSpinV10 := by
  intro i j eq
  have e := congrArg Fin.val eq
  apply Fin.ext
  change i.val+2 = j.val+2 at e
  omega

theorem pad_lower (j : Fin 2) (hj : S.bare j) (hs : q < p) :
    T.level (T.parent (T.terminal (protectedStrictRightSpinV10 j))) < p := by
  rw [S.right_parent_of_bare hj,S.earlyLevel]
  exact hs

theorem pad_upper (_ : ReservedStrictReducedV10 T p q) (j : Fin 2) (hp : p < 1) :
    p < T.level (T.terminal (protectedStrictRightSpinV10 j)) := by
  rwa [T.ends]

def pad (j : Fin 2) (hj : S.bare j) (hqp : q < p) (hp : p < 1) :
    ReservedStrictReducedV10
      (Subdivision.skeleton T (T.terminal (protectedStrictRightSpinV10 j)) p
        (S.pad_lower j hj hqp) (S.pad_upper j hp)) p q := by
  let i := T.terminal (protectedStrictRightSpinV10 j)
  let J := Subdivision.skeleton T i p (S.pad_lower j hj hqp) (S.pad_upper j hp)
  let keep := Subdivision.keep i
  let pivot := Subdivision.pivot i
  have ni : i ≠ 0 := Subdivision.child_ne_root T i p (S.pad_lower j hj hqp) (S.pad_upper j hp)
  have nEarly : S.early ≠ i := fun e => (hqp.trans hp).ne
    (S.earlyLevel.symm.trans ((congrArg T.level e).trans (T.ends _)))
  have nLate : S.late ≠ i := fun e => hp.ne
    (S.lateLevel.symm.trans ((congrArg T.level e).trans (T.ends _)))
  have jIsSide : i = S.sides j := hj.symm
  have nOtherSide {s : Fin 2} (ne : s ≠ j) : S.sides s ≠ i :=
    fun e => ne (S.sideInjective (e.trans jIsSide))
  have nOtherTerminal {s : Fin 2} (ne : s ≠ j) : T.terminal (protectedStrictRightSpinV10 s) ≠ i :=
    fun e => ne (right_injective (S.terminalInjective e))
  let side (s : Fin 2) := if s = j then pivot else keep (S.sides s)
  have oldParent {a : Fin (v+1)} (hne : a ≠ i) : J.parent (keep a) = keep (T.parent a) := by
    exact (Subdivision.parent_keep T i a).trans (ite_eq_right hne)
  have parentPivot : J.parent pivot = keep S.early := by
    change Subdivision.parent T i pivot = _
    rw [Subdivision.parent_pivot,S.right_parent_of_bare hj]
  have parentChild : J.parent (keep i) = pivot := by
    exact (Subdivision.parent_keep T i i).trans (ite_eq_left rfl)
  change ReservedStrictReducedV10 J p q
  refine ⟨keep S.early,keep S.late,side,(Subdivision.level_keep _ _ _ _).trans S.earlyLevel,
    (Subdivision.level_keep _ _ _ _).trans S.lateLevel,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [oldParent nEarly,S.earlyParent]
    exact Subdivision.keep_zero i ni
  · rw [oldParent nLate,S.lateParent]
  · exact Fin.succAbove_right_injective.comp S.terminalInjective
  · change ∀ s, J.parent (keep (T.terminal (protectedStrictLeftSpinV10 s))) = keep S.late
    intro s
    rw [oldParent (fun h => leftRight s j (S.terminalInjective h)),S.leftParents]
  · intro s
    by_cases se : s = j
    · simpa only [side,se,ite_true] using parentPivot
    · rw [show side s = keep (S.sides s) from ite_eq_right se,oldParent (nOtherSide se),S.sideParents]
  · intro s
    change side s = keep (T.terminal (protectedStrictRightSpinV10 s)) ∨
      (J.level (side s) = p ∧ J.parent (keep (T.terminal (protectedStrictRightSpinV10 s))) = side s)
    by_cases se : s = j
    · subst s
      rw [show side j = pivot from ite_eq_left rfl]
      exact Or.inr ⟨Subdivision.level_pivot T i p,parentChild⟩
    · by_cases hbare : S.bare s
      · exact Or.inl (by simp only [side,ite_eq_right se,show S.sides s = _ from hbare])
      · refine Or.inr ⟨?_,?_⟩
        · rw [show side s = _ from ite_eq_right se]
          exact (Subdivision.level_keep T i p _).trans (S.level_of_not_bare hbare)
        · rw [oldParent (nOtherTerminal se),S.right_parent_of_not_bare hbare,show side s = _ from ite_eq_right se]
  · intro a b eq
    by_cases ae : a = j <;> by_cases be : b = j
    · exact ae.trans be.symm
    · simp only [side,ite_eq_left ae,ite_eq_right be] at eq
      exact (Fin.ne_succAbove pivot _ eq).elim
    · simp only [side,ite_eq_right ae,ite_eq_left be] at eq
      exact (Fin.succAbove_ne pivot _ eq).elim
    · simp only [side,ite_eq_right ae,ite_eq_right be] at eq
      exact S.sideInjective (Fin.succAbove_right_injective eq)
  · intro s he
    by_cases se : s = j
    · simp only [side,ite_eq_left se] at he
      exact Fin.ne_succAbove pivot _ he
    · simp only [side,ite_eq_right se] at he
      exact S.side_ne_late _ (Fin.succAbove_right_injective he)
  · intro a
    by_cases ae : a = pivot
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,ae.trans (ite_eq_left rfl).symm⟩)))
    · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ae
      rcases S.cover b with rfl | rfl | rfl | ⟨l,rfl⟩ | ⟨s,rfl⟩
      · exact Or.inl (Subdivision.keep_zero i ni)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l,rfl⟩)))
      · by_cases se : s = j
        · subst s
          exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨protectedStrictRightSpinV10 j,congrArg keep (show S.sides j = _ from hj)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s,(ite_eq_right se).symm⟩)))

theorem pad_bare_iff (j s : Fin 2) (hj : S.bare j) (hqp : q < p) (hp : p < 1) :
    (S.pad j hj hqp hp).bare s ↔ s ≠ j ∧ S.bare s := by
  let i := T.terminal (protectedStrictRightSpinV10 j)
  change ((if s = j then Subdivision.pivot i else Subdivision.keep i (S.sides s)) =
    Subdivision.keep i (T.terminal (protectedStrictRightSpinV10 s))) ↔ _
  by_cases se : s = j
  · subst s
    simp only [ite_true, ne_eq, not_true_eq_false, false_and]
    exact iff_false_intro (Fin.ne_succAbove (Subdivision.pivot i) _)
  · rw [ite_eq_right se]
    exact ⟨fun e => ⟨se,Fin.succAbove_right_injective e⟩,fun e => congrArg (Subdivision.keep i) e.2⟩

end ReservedStrictReducedV10
end SKUpper
