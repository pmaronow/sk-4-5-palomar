module
public import SKUpper.Assemblies.III.RouteTiedTaggedTwoSame
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical
import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper.Route
open TaggedEarlierV3 Marked
open private terminal_fresh_addressMeet keep_terminal_point source_terminal_legal
  from SKUpper.Assemblies.III.RouteSingleForkSameArmPhysical

private structure CommonTaggedFork {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (p : Level) : Prop where
  level : H.skeleton.level i = p
  descends : ∀ l, onAncestry H.skeleton i (H.skeleton.terminal l)
  meets : ∀ a b : Fin k, a ≠ b → pairMeet H.original (a,b) = p

private theorem commonTaggedFork_protected {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) :
    CommonTaggedFork A.val.base (A.val.base.contraction.point [.advance]).1 p := by
  let H := A.val.base
  obtain ⟨i,hpoint,hlevel,_⟩ := tiedOriginalNamesAt A
  have eq : (H.contraction.point [.advance]).1 = i := congrArg Prod.fst hpoint
  rw [eq]
  obtain ⟨_,hG⟩ := A.property.1
  change H.original = _ at hG
  have hMeet (a b : Fin 4) (hab : a ≠ b) : pairMeet H.original (a,b) = p := by
    rw [hG]
    fin_cases a <;> fin_cases b <;> first | contradiction | rfl
  refine ⟨hlevel, ?_, hMeet⟩
  intro l
  have hpref : [.advance] <+: terminalNode H.original.tree (H.original.labels l) := by
    rw [hG]
    fin_cases l <;> exact ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := hpref
  have hvalid := Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels l)
  have anc := contractionAncestry H.contraction [.advance] s (hs.symm ▸ hvalid)
  rwa [hs, H.contraction.terminals, hpoint] at anc

private theorem commonTaggedFork_same {D : Trial} {k : ℕ} {H : HistoryTree k}
    {S : AddressedSource D H} (hS : CanonicalAppendGeometry S)
    {i : Fin (H.vertices+1)} {p : Level} (h : CommonTaggedFork H i p) (hp : p < 1) :
    let B := S.same (.inl i)
    CommonTaggedFork B.after (B.keep.vertex i) p := by
  intro B
  let T := B.after.skeleton
  let j := B.keep.vertex i
  have level : T.level j = p := by
    have he := B.keep.same_time (i,H.skeleton.level i) (Or.inl rfl)
    rw [B.keep.keep_vertex] at he
    exact he.trans h.level
  have top : T.level j < 1 := level.trans_lt hp
  obtain ⟨a,loc,h₁,h₂,_,_,_⟩ := hS.2.2.2.1 (.inl i) trivial
  change Located B (i,H.skeleton.level i) a at loc
  have e : a = j := congrArg Prod.fst (loc.symm.trans (B.keep.keep_vertex i))
  subst a
  change FreshExit B j B.first at h₁
  change FreshExit B j B.second at h₂
  have oldDesc (l : Fin k) : onAncestry T j (T.terminal (B.keep.spin l)) := by
    apply (vertexMeet_iff T j _).mp
    rw [← B.keep.keep_vertex i, ← keep_terminal_point B l,
      B.keep.ancestry _ _ (Or.inl rfl) (source_terminal_legal _ _),
      (vertexMeet_iff H.skeleton i l).mpr (h.descends l), h.level, level]
  have freshDesc (l : Fin B.arity) (fresh : FreshExit B j l) :
      onAncestry T j (T.terminal l) := by
    have edge := fresh.2
    change (if T.level j = 1 then _ else _) at edge
    rw [ite_eq_right top.ne] at edge
    have hV : 1 ≤ B.after.vertices := by
      have ht := (T.terminal l).isLt
      have hn : (T.terminal l).val ≠ 0 := fun he => edge.1 (Fin.ext he)
      omega
    exact ⟨1,hV,edge.2.1⟩
  have oldFreshRead (l : Fin k) (f : Fin B.arity) (fresh : FreshExit B j f) :
      pairMeet B.after.original (B.keep.spin l,f) = p := by
    have edge := fresh.2
    change (if T.level j = 1 then _ else _) at edge
    rw [ite_eq_right top.ne] at edge
    have diff : T.terminal (B.keep.spin l) ≠ T.terminal f := by
      intro he
      apply edge.2.2 (H.skeleton.terminal l,1) (source_terminal_legal _ _)
      change B.keep.point (H.skeleton.terminal l,1) = _
      rw [keep_terminal_point,he,T.ends]
    rw [pairMeet, terminalMeets_of_contraction _ _ _ _ ⟨B.after.contraction⟩,
      terminal_fresh_addressMeet T (T.ends _) (T.ends _) diff edge.2.1 top]
    change addressMeet T (T.terminal (B.keep.spin l),1) (j,T.level j) = p
    have ne : T.terminal (B.keep.spin l) ≠ j := fun he => top.ne (he ▸ T.ends _)
    have na : ¬ onAncestry T (T.terminal (B.keep.spin l)) j := by
      intro hj
      have hz := ancestryLevel_le hj
      rw [T.ends] at hz
      exact top.not_ge hz
    simp [addressMeet,ne,na,oldDesc l,level]
  have comm (x y : Fin B.arity) :
      pairMeet B.after.original (x,y) = pairMeet B.after.original (y,x) :=
    meetLevel_commV3 _ _ _ _
  have freshPair : pairMeet B.after.original (B.first,B.second) = p := by
    have read := (same_pairMeet_testedVertex hS (.inl i) trivial).2
    exact read.trans h.level
  refine ⟨level, ?_, ?_⟩
  · intro l
    rcases B.exhaustive l with ⟨l,rfl⟩ | rfl | rfl
    · exact oldDesc l
    · exact freshDesc B.first h₁
    · exact freshDesc B.second h₂
  · intro x y hxy
    rcases B.exhaustive x with ⟨x,rfl⟩ | rfl | rfl <;>
      rcases B.exhaustive y with ⟨y,rfl⟩ | rfl | rfl
    · exact (keptPairMeet B x y).trans (h.meets x y (fun e => hxy (congrArg B.keep.spin e)))
    · exact oldFreshRead x B.first h₁
    · exact oldFreshRead x B.second h₂
    · exact (comm _ _).trans (oldFreshRead y B.first h₁)
    · exact (hxy rfl).elim
    · exact freshPair
    · exact (comm _ _).trans (oldFreshRead y B.second h₂)
    · exact (comm _ _).trans freshPair
    · exact (hxy rfl).elim

theorem tiedSameSame_contacts {D : Trial} {p : Level} (A : protectedAppendsChoice D p p)
    (hp : p < 1) :
    let i := (A.val.base.contraction.point [.advance]).1
    let u : A.val.FirstChoice := .same (.inl i)
    let U := u.apply A.val.first
    let v : A.val.SecondChoice u := .same (.inl (U.keep.vertex i))
    let X := A.val.summand u v
    ∀ a b : Fin X.arity, a ≠ b → pairMeet X.history.original (a,b) = p := by
  intro i u U v X
  have root := commonTaggedFork_protected A
  have first := commonTaggedFork_same A.val.firstGeometry root hp
  have next := commonTaggedFork_same (A.val.secondGeometry u) first hp
  exact next.meets

end SKUpper.Route
