module
public import SKUpper.Route.TaggedSingleChildPlacement
public import SKUpper.Route.TaggedTiedFourChildRankLaw
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildRank
import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical

namespace SKUpper.Route
open TaggedEarlierV3
open private located_time located_ancestry from SKUpper.W.K_III_9_6_752e9b4ac08e.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private theorem singleFork_vertex_levels {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (i : Fin (A.val.base.vertices+1)) :
    A.val.base.skeleton.level i = 0 ∨ A.val.base.skeleton.level i = p ∨ A.val.base.skeleton.level i = 1 := by
  let H := A.val.base
  obtain ⟨path,d,hd,hpoint⟩ := H.contraction.onto i
  have h := (H.contraction.location path d hd).2
  rw [hpoint] at h
  change H.skeleton.level i = A.val.base.original.level d at h
  rw [A.property.1.2] at h
  rcases d with _ | _ | d
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

private theorem singleFirstSeparate_geometry {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i j : Fin 2) (hne : i ≠ j)
    (α γ : TreeAddress A.val.base.vertices)
    (ha : legalAddress A.val.base.skeleton α) (hb : legalAddress A.val.base.skeleton γ)
    (hα : α.1 = A.val.base.skeleton.terminal i)
    (hγ : γ = (singleTaggedVertex A,p) ∨ γ.1 = A.val.base.skeleton.terminal j)
    (hα0 : p < α.2) (hα1 : α.2 < 1) (hγ1 : γ.2 < 1)
    (U : AddressedAppend A.val.base) (z w : Fin (U.after.vertices+1)) (a b : Fin U.arity)
    (hz : Located U α z) (hw : Located U γ w)
    (hf : FreshExit U z a) (hg : FreshExit U w b)
    (all : ∀ x, (∃ l, U.keep.spin l = x) ∨ x = a ∨ x = b)
    (only : OnlyAppendVertices U [α,γ] [U.after.skeleton.terminal a,U.after.skeleton.terminal b]) :
    U.after.skeleton.level z = α.2 ∧
      TiedFourTwoLeafChild U.after.skeleton (U.keep.vertex (singleTaggedVertex A)) z
        (U.keep.spin i) a := by
  let T := A.val.base.skeleton
  let S := U.after.skeleton
  let q := singleTaggedVertex A
  let t := U.keep.vertex q
  let l (c : Fin 2) := S.terminal (U.keep.spin c)
  let f := S.terminal a
  let g := S.terminal b
  have levQ : T.level q = p := singleTaggedVertex_level A
  have levKeep (x : Fin (A.val.base.vertices+1)) : S.level (U.keep.vertex x) = T.level x := by
    have h := U.keep.same_time (x,T.level x) (Or.inl rfl)
    rwa [U.keep.keep_vertex] at h
  have levT : S.level t = p := (levKeep q).trans levQ
  have levZ : S.level z = α.2 := located_time ha hz
  have levW : S.level w = γ.2 := located_time hb hw
  have levA : S.level z < 1 := levZ.symm ▸ hα1
  have levB : S.level w < 1 := levW.symm ▸ hγ1
  have gtZ : p < S.level z := levZ.symm ▸ hα0
  have zNz : z ≠ 0 := by
    intro e
    rw [e,S.rootLevel] at gtZ
    exact (not_lt_of_ge p.property.1) gtZ
  have disjointTips : Function.Injective T.terminal := by
    have hh := (singleTaggedVertex_children A hp).1
    intro x y e
    fin_cases x <;> fin_cases y <;> first | rfl | exact (hh e).elim | exact (hh e.symm).elim
  have ancQ : onAncestry T q α.1 := by
    have hC : T.terminal i ∈ taggedVertexChildren T q := by
      rw [(singleTaggedVertex_children A hp).2]
      have choices : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rcases choices i with he | he
      · exact Finset.mem_insert.mpr (Or.inl (congrArg T.terminal he))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg T.terminal he)))
    have h := Subdivision.ancestry_parent T (T.terminal i)
    rw [(Finset.mem_filter.mp hC).2.2] at h
    exact hα.symm ▸ h
  have before : onAncestry S t z :=
    (located_ancestry (Or.inl rfl : legalAddress T (q,T.level q)) ha (U.keep.keep_vertex q) hz).2
      ⟨ancQ,levQ.symm ▸ hα0.le⟩
  have tipLoc (c : Fin 2) : Located U (T.terminal c,1) (l c) := by
    rw [← T.ends c]
    exact (U.keep.keep_vertex (T.terminal c)).trans
      (congrArg (fun r => (r,S.level r)) (U.keep.terminals c))
  have zOld : onAncestry S z (l i) :=
    (located_ancestry ha (Or.inl (T.ends i).symm) hz (tipLoc i)).2
      ⟨hα.symm ▸ Subdivision.ancestry_refl T (T.terminal i),α.2.property.2⟩
  have other : w = t ∨ (¬onAncestry S w z ∧ ¬onAncestry S z w) := by
    rcases hγ with h | h
    · left
      have e : γ = (q,T.level q) := h.trans (Prod.ext rfl levQ.symm)
      have loc : Located U γ t := by
        unfold Located
        rw [e]
        exact U.keep.keep_vertex q
      exact congrArg Prod.fst (hw.symm.trans loc)
    · right
      have no (u v : Fin 2) (hn : u ≠ v) : ¬onAncestry T (T.terminal u) (T.terminal v) := by
        intro hA
        have lt := ancestry_level_lt hA (fun e => hn (disjointTips e))
        rw [T.ends u,T.ends v] at lt
        exact (lt_irrefl (1 : Level)) lt
      refine ⟨?_,?_⟩
      · intro hA
        have e := ((located_ancestry hb ha hw hz).1 hA).1
        exact no j i hne.symm (h ▸ hα ▸ e)
      · intro hA
        have e := ((located_ancestry ha hb hz hw).1 hA).1
        exact no i j hne (hα ▸ h ▸ e)
  have wNe : w ≠ z := by
    rcases other with e | ⟨no,_⟩
    · intro h
      exact gtZ.ne (levT.symm.trans (congrArg S.level (e.symm.trans h)))
    · intro h
      apply no
      rw [h]
      exact Subdivision.ancestry_refl S z
  have fresh1 : f ≠ 0 ∧ S.parent f = z ∧ OutsideOld U f := by
    have h := hf.2
    change (if S.level z = 1 then f = z else f ≠ 0 ∧ S.parent f = z ∧ OutsideOld U f) at h
    rwa [ite_eq_right levA.ne] at h
  have fresh2 : g ≠ 0 ∧ S.parent g = w ∧ OutsideOld U g := by
    have h := hg.2
    change (if S.level w = 1 then g = w else g ≠ 0 ∧ S.parent g = w ∧ OutsideOld U g) at h
    rwa [ite_eq_right levB.ne] at h
  have otherNo : ¬onAncestry S z w := by
    rcases other with e | h
    · intro he
      have late := ancestry_level_le he
      rw [e,levT] at late
      exact gtZ.not_ge late
    · exact h.2
  have oldNo (c : Fin 2) : l c ≠ f := by
    intro h
    exact fresh1.2.2 (T.terminal c,1) (Or.inl (T.ends c).symm)
      (h ▸ tipLoc c)
  have tipInj : Function.Injective l := by
    intro c d e
    apply disjointTips
    apply SourceConstruction.keep_vertex_injective U.keep
    exact (U.keep.terminals c).trans (e.trans (U.keep.terminals d).symm)
  have exhaustive (x : Fin (U.after.vertices+1)) :
      (∃ y, U.keep.vertex y = x) ∨ x = z ∨ x = w ∨ x = f ∨ x = g := by
    rcases only x with h | ⟨u,hu,hloc⟩ | h
    · exact Or.inl h
    · rcases List.mem_cons.mp hu with he | he
      · exact Or.inr (Or.inl ((congrArg Prod.fst (he ▸ hloc)).symm.trans (congrArg Prod.fst hz)))
      · have he' := List.mem_singleton.mp he
        exact Or.inr (Or.inr (Or.inl ((congrArg Prod.fst (he' ▸ hloc)).symm.trans (congrArg Prod.fst hw))))
    · rcases List.mem_cons.mp h with he | he
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (List.mem_singleton.mp he))))
  have levF : S.level f = 1 := S.ends a
  have levG : S.level g = 1 := S.ends b
  have sPar : S.parent z = t := by
    have ne : t ≠ z := fun h => gtZ.ne (levT.symm.trans (congrArg S.level h))
    have htAnc := Subdivision.ancestry_parent_of_ne S before ne
    have hhigh := (S.parentEarlier z zNz).2
    have hzle : S.level z ≤ (1 : Level) := (S.level z).property.2
    rcases exhaustive (S.parent z) with ⟨k,h⟩ | e | e | e | e
    · have hk := (congrArg S.level h).symm.trans (levKeep k)
      rcases singleFork_vertex_levels A k with h₀ | h₀ | h₀
      · exact (hp.1.not_ge (levT.symm.trans_le ((ancestry_level_le htAnc).trans_eq (hk.trans h₀)))).elim
      · by_contra ne'
        have lt := ancestry_level_lt htAnc (Ne.symm ne')
        exact lt.ne (levT.trans (hk.trans h₀).symm)
      · exact (hhigh.not_ge (hzle.trans_eq (hk.trans h₀).symm)).elim
    · exact (hhigh.ne (congrArg S.level e)).elim
    · rcases other with eq | no
      · exact e.trans eq
      · exact (no.1 (e ▸ Subdivision.ancestry_parent S z)).elim
    · exact (hhigh.not_ge (hzle.trans_eq ((congrArg S.level e).trans levF).symm)).elim
    · exact (hhigh.not_ge (hzle.trans_eq ((congrArg S.level e).trans levG).symm)).elim
  have oldPar : S.parent (l i) = z := by
    have li1 : S.level (l i) = 1 := S.ends (U.keep.spin i)
    have liNz : l i ≠ 0 := fun e => zero_ne_one (S.rootLevel.symm.trans ((congrArg S.level e).symm.trans li1))
    have zNe : z ≠ l i := fun e => levA.ne ((congrArg S.level e).trans li1)
    have up := (S.parentEarlier _ liNz).2
    have down := ancestry_level_le (Subdivision.ancestry_parent_of_ne S zOld zNe)
    rw [li1] at up
    rcases exhaustive (S.parent (l i)) with ⟨k,h⟩ | e | e | e | e
    · have hk := (congrArg S.level h).symm.trans (levKeep k)
      rcases singleFork_vertex_levels A k with h₀ | h₀ | h₀
      · exact ((p.property.1.trans_lt gtZ).not_ge (down.trans_eq (hk.trans h₀))).elim
      · exact (gtZ.not_ge (down.trans_eq (hk.trans h₀))).elim
      · exact (up.ne (hk.trans h₀)).elim
    · exact e
    · exact (otherNo (e ▸ Subdivision.ancestry_parent_of_ne S zOld zNe)).elim
    · exact (up.ne ((congrArg S.level e).trans levF)).elim
    · exact (up.ne ((congrArg S.level e).trans levG)).elim
  have fg : f ≠ g := fun h => wNe (fresh2.2.1.symm.trans ((congrArg S.parent h).symm.trans fresh1.2.1))
  have gold (c : Fin 2) : l c ≠ g := fun e =>
    fresh2.2.2 (T.terminal c,1) (Or.inl (T.ends c).symm) (e ▸ tipLoc c)
  refine ⟨levZ,⟨zNz,sPar,levA,oldNo i,oldPar,fresh1.2.1,?_,?_,?_⟩⟩
  · intro x h
    rcases all x with ⟨c,rfl⟩ | rfl | rfl
    · exact congrArg U.keep.spin (tipInj h)
    · exact (oldNo i h.symm).elim
    · exact (gold i h.symm).elim
  · intro x h
    rcases all x with ⟨c,rfl⟩ | rfl | rfl
    · exact (oldNo c h).elim
    · rfl
    · exact (fg h.symm).elim
  · intro x hx
    rcases exhaustive x with ⟨y,h⟩ | e | e | e | e
    · have hloc : Located U (y,T.level y) (U.keep.vertex y) := U.keep.keep_vertex y
      have raw := ((located_ancestry ha (Or.inl rfl) hz hloc).1 (h.symm ▸ hx)).1
      have e : T.terminal i = y := by
        by_contra hn
        have lt := ancestry_level_lt (hα ▸ raw) hn
        rw [T.ends] at lt
        exact lt.not_ge (T.level y).property.2
      exact Or.inr (Or.inl (h.symm.trans ((congrArg U.keep.vertex e.symm).trans (U.keep.terminals i))))
    · exact Or.inl e
    · exact (otherNo (e ▸ hx)).elim
    · exact Or.inr (Or.inr e)
    · have ng : z ≠ g := fun h => levA.ne ((congrArg S.level h).trans levG)
      have hd := Subdivision.ancestry_parent_of_ne S (e ▸ hx) ng
      exact (otherNo (fresh2.2.1 ▸ hd)).elim

theorem singleFirstSeparate_enlargedLeft {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i j : Fin 2) (hne : i ≠ j)
    (b c : AddressChoice A.val.base.vertices) (hb : legalChoice D A.val.base.skeleton b)
    (hc : legalChoice D A.val.base.skeleton c) :
    let α := choiceAddress D A.val.base.skeleton b
    let γ := choiceAddress D A.val.base.skeleton c
    α.1 = A.val.base.skeleton.terminal i →
    (γ = (singleTaggedVertex A,p) ∨ γ.1 = A.val.base.skeleton.terminal j) →
    p < α.2 → α.2 < 1 → γ.2 < 1 →
    let U := A.val.first.separate b c
    ∃ z, U.after.skeleton.level z = α.2 ∧
      TiedFourTwoLeafChild U.after.skeleton (U.keep.vertex (singleTaggedVertex A)) z (U.keep.spin i) U.first := by
  intro α γ ha hg h₀ h₁ h₂ U
  obtain ⟨z,w,hz,hw,hL,hR,_,only,_⟩ := A.val.firstGeometry.2.2.1 b c hb hc
  have legal (d : AddressChoice A.val.base.vertices) (h : legalChoice D A.val.base.skeleton d) :
      legalAddress A.val.base.skeleton (choiceAddress D A.val.base.skeleton d) := by
    cases d with
    | inl x => exact Or.inl rfl
    | inr iw => obtain ⟨x,r⟩ := iw; exact h.2
  exact ⟨z,singleFirstSeparate_geometry A hp i j hne α γ (legal b hb) (legal c hc)
    ha hg h₀ h₁ h₂ U z w U.first U.second hz hw hL hR U.exhaustive only⟩

theorem singleFirstSeparate_enlargedRight {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior) (i j : Fin 2) (hne : i ≠ j)
    (b c : AddressChoice A.val.base.vertices) (hb : legalChoice D A.val.base.skeleton b)
    (hc : legalChoice D A.val.base.skeleton c) :
    let α := choiceAddress D A.val.base.skeleton b
    let γ := choiceAddress D A.val.base.skeleton c
    (α = (singleTaggedVertex A,p) ∨ α.1 = A.val.base.skeleton.terminal i) →
    γ.1 = A.val.base.skeleton.terminal j →
    p < γ.2 → α.2 < 1 → γ.2 < 1 →
    let U := A.val.first.separate b c
    ∃ w, U.after.skeleton.level w = γ.2 ∧
      TiedFourTwoLeafChild U.after.skeleton (U.keep.vertex (singleTaggedVertex A)) w (U.keep.spin j) U.second := by
  intro α γ ha hg h₀ h₁ h₂ U
  obtain ⟨z,w,hz,hw,hL,hR,_,only,_⟩ := A.val.firstGeometry.2.2.1 b c hb hc
  have legal (d : AddressChoice A.val.base.vertices) (h : legalChoice D A.val.base.skeleton d) :
      legalAddress A.val.base.skeleton (choiceAddress D A.val.base.skeleton d) := by
    cases d with
    | inl x => exact Or.inl rfl
    | inr iw => obtain ⟨x,r⟩ := iw; exact h.2
  have covered (x : Fin U.arity) : (∃ l, U.keep.spin l = x) ∨ x = U.second ∨ x = U.first :=
    (U.exhaustive x).imp_right Or.symm
  have all : OnlyAppendVertices U [γ,α]
      [U.after.skeleton.terminal U.second,U.after.skeleton.terminal U.first] := by
    intro y
    rcases only y with h | ⟨r,hr,hAt⟩ | hy
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨r,?_,hAt⟩)
      rcases List.mem_cons.mp hr with e | e
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr e))
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp e))
    · refine Or.inr (Or.inr ?_)
      rcases List.mem_cons.mp hy with e | e
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr e))
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp e))
  exact ⟨w,singleFirstSeparate_geometry A hp j i hne.symm γ α (legal c hc) (legal b hb)
    hg ha h₀ h₂ h₁ U w z U.second U.first hw hz hR hL covered all⟩

end SKUpper.Route
