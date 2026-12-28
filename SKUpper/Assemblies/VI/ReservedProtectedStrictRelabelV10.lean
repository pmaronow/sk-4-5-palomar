module
public import SKUpper.Assemblies.VI.ReservedProtectedStrictReducedV10

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
namespace ReservedStrictReducedV10

variable {v : ℕ} {T : MarkedSkeleton v 4} {p q : Level} (S : ReservedStrictReducedV10 T p q)

abbrev Tags := Fin 3 ⊕ (Fin 4 ⊕ {s : Fin 2 // ¬ S.bare s})

def vertex (a : S.Tags) : Fin (v+1) :=
  match a with
  | .inl n => ![0,S.early,S.late] n
  | .inr (.inl j) => T.terminal j
  | .inr (.inr j) => S.sides j.val

theorem vertex_injective (hq : 0 < q) (hs : q < p) (hp : p < 1) : Function.Injective S.vertex := by
  have tagLevels (n : Fin 3) : T.level (S.vertex (.inl n)) = ![0,q,p] n := by
    fin_cases n
    · exact T.rootLevel
    · exact S.earlyLevel
    · exact S.lateLevel
  have toOne (j : Fin 4) : T.level (S.vertex (.inr (.inl j))) = 1 := T.ends j
  have sideLevel (j : {s : Fin 2 // ¬ S.bare s}) :
      T.level (S.vertex (.inr (.inr j))) = p := S.level_of_not_bare j.property
  have wedge (i j : Fin 3) (eq : (![0,q,p] : Fin 3 → Level) i = (![0,q,p] : Fin 3 → Level) j) : i = j := by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (hq.ne eq).elim | exact (hs.ne eq).elim |
      exact ((hq.trans hs).ne eq).elim | exact (hq.ne' eq).elim |
      exact (hs.ne' eq).elim | exact ((hq.trans hs).ne' eq).elim
  have belowOne (i : Fin 3) : (![0,q,p] : Fin 3 → Level) i < 1 := by
    fin_cases i
    · exact (hq.trans hs).trans hp
    · exact hs.trans hp
    · exact hp
  have nSide (i : Fin 3) (j : {s : Fin 2 // ¬ S.bare s}) :
      S.vertex (.inl i) ≠ S.vertex (.inr (.inr j)) := by
    intro eq
    have lh := congrArg T.level eq
    rw [tagLevels,sideLevel] at lh
    fin_cases i
    · exact (hq.trans hs).ne lh
    · exact hs.ne lh
    · exact S.side_ne_late j.val eq.symm
  intro a b eq
  have levels := congrArg T.level eq
  rcases a with a|(a|a) <;> rcases b with b|(b|b)
  · rw [tagLevels,tagLevels] at levels
    exact congrArg Sum.inl (wedge _ _ levels)
  · rw [tagLevels,toOne] at levels
    exact ((belowOne _).ne levels).elim
  · exact (nSide _ _ eq).elim
  · rw [toOne,tagLevels] at levels
    exact ((belowOne _).ne' levels).elim
  · exact congrArg (fun t => Sum.inr (Sum.inl t)) (S.terminalInjective eq)
  · rw [toOne,sideLevel] at levels
    exact (hp.ne' levels).elim
  · exact (nSide _ _ eq.symm).elim
  · rw [sideLevel,toOne] at levels
    exact (hp.ne levels).elim
  · exact congrArg (fun t => Sum.inr (Sum.inr t)) (Subtype.ext (S.sideInjective eq))

theorem vertex_surjective : Function.Surjective S.vertex := by
  intro x
  rcases S.cover x with rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨.inl 0,rfl⟩
  · exact ⟨.inl 1,rfl⟩
  · exact ⟨.inl 2,rfl⟩
  · exact ⟨.inr (.inl j),rfl⟩
  · by_cases h : S.bare j
    · exact ⟨.inr (.inl (protectedStrictRightSpinV10 j)),h.symm⟩
    · exact ⟨.inr (.inr ⟨j,h⟩),rfl⟩

def numbering (hq : 0 < q) (hs : q < p) (hp : p < 1) : S.Tags ≃ Fin (v+1) :=
  Equiv.ofBijective S.vertex ⟨S.vertex_injective hq hs hp,S.vertex_surjective⟩

theorem related {v' : ℕ} {U : MarkedSkeleton v' 4}
    (W : ReservedStrictReducedV10 U p q) (hq : 0 < q) (hs : q < p) (hp : p < 1)
    (same : ∀ s, S.bare s ↔ W.bare s) :
    ∃ R : ReservedSkeletonRelabelV7 T U, (∀ i, R.spin i = i) ∧
      R.vertex S.early = W.early ∧ R.vertex S.late = W.late ∧ ∀ s, R.vertex (S.sides s) = W.sides s := by
  let ε : {s : Fin 2 // ¬ S.bare s} ≃ {s : Fin 2 // ¬ W.bare s} :=
    ⟨fun s => ⟨s.val,fun h => s.property ((same s).2 h)⟩,
      fun s => ⟨s.val,fun h => s.property ((same s).1 h)⟩,fun _ => rfl,fun _ => rfl⟩
  let τ : S.Tags ≃ W.Tags := (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr ε)
  let f := (S.numbering hq hs hp).symm.trans (τ.trans (W.numbering hq hs hp))
  have tagged (a : S.Tags) : f (S.vertex a) = W.vertex (τ a) := by
    change f (S.numbering hq hs hp a) = W.numbering hq hs hp (τ a)
    simp only [f,Equiv.trans_apply,Equiv.symm_apply_apply]
  have root : f 0 = 0 := tagged (.inl 0)
  have early : f S.early = W.early := tagged (.inl 1)
  have late : f S.late = W.late := tagged (.inl 2)
  have term (t : Fin 4) : f (T.terminal t) = U.terminal t := tagged (.inr (.inl t))
  have side (s : Fin 2) : f (S.sides s) = W.sides s := by
    by_cases hb : S.bare s
    · exact hb ▸ (term (protectedStrictRightSpinV10 s)).trans ((same s).1 hb).symm
    · exact tagged (.inr (.inr ⟨s,hb⟩))
  have parent : ∀ t, f (T.parent t) = U.parent (f t) := by
    intro t
    rcases S.cover t with rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨s,rfl⟩
    · rw [T.rootParent,root,U.rootParent]
    · rw [S.earlyParent,root,early,W.earlyParent]
    · rw [S.lateParent,early,late,W.lateParent]
    · rcases spinCases j with ⟨s,rfl⟩ | ⟨s,rfl⟩
      · rw [S.leftParents,late,term,W.leftParents]
      · by_cases hb : S.bare s
        · rw [S.right_parent_of_bare hb,early,term,W.right_parent_of_bare ((same s).1 hb)]
        · rw [S.right_parent_of_not_bare hb,side,term,
            W.right_parent_of_not_bare (fun h => hb ((same s).2 h))]
    · rw [S.sideParents,early,side,W.sideParents]
  have level : ∀ i, T.level i = U.level (f i) := by
    intro i
    rcases S.cover i with rfl | rfl | rfl | ⟨j,rfl⟩ | ⟨s,rfl⟩
    · rw [T.rootLevel,root,U.rootLevel]
    · rw [S.earlyLevel,early,W.earlyLevel]
    · rw [S.lateLevel,late,W.lateLevel]
    · rw [T.ends,term,U.ends]
    · rw [side]
      by_cases hb : S.bare s
      · rw [show S.sides s = _ from hb,show W.sides s = _ from (same s).1 hb,T.ends,U.ends]
      · rw [S.level_of_not_bare hb,W.level_of_not_bare (fun h => hb ((same s).2 h))]
  exact ⟨⟨f,Equiv.refl _,root,parent,level,term⟩,fun _ => rfl,early,late,side⟩

end ReservedStrictReducedV10
end SKUpper
