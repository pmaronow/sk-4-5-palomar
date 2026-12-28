module
public import SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedSingleChildSame
import all SKUpper.Route.TaggedMixedChildRank
import SKUpper.Marked.SubdivisionAncestry
import all SKUpper.Assemblies.III.RouteTiedTaggedDegrees
import all SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route
open private kept_parent_if_new_vertices_terminal kept_level from SKUpper.Assemblies.III.RouteTiedTaggedDegrees
open private anc_lt from SKUpper.W.K_III_6_tagged_mass_82bb0271d9d3.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

theorem singleFirstOldFreshAtCut_retainedArms {D : Trial} {p : Level}
    (A : singleForkAppendsChoice D p) (hp : p ∈ physicalInterior) (i j : Fin 2) :
    let q := singleTaggedVertex A
    let U := A.val.first.oldFresh i (.inl q)
    let T := U.after.skeleton
    let s := U.keep.vertex q
    let c := T.terminal (U.keep.spin j)
    let d := T.terminal U.second
    c ∈ taggedVertexChildren T s ∧ d ∈ taggedVertexChildren T s ∧ c ≠ d ∧
      (∀ l, onAncestry T c (T.terminal l) ↔ l = U.keep.spin j) ∧
      ∀ l, onAncestry T d (T.terminal l) ↔ l = U.second := by
  intro q U T s c d
  let T₀ := A.val.base.skeleton
  obtain ⟨v,hv,hFirst,hFresh,hOnly,_⟩ := A.val.firstGeometry.2.1 i (.inl q) trivial
  change Located U (q,T₀.level q) v at hv
  have eq : v = s := congrArg Prod.fst (hv.symm.trans (U.keep.keep_vertex q))
  subst v
  have hs : T.level s = p := (kept_level U.keep q).trans (singleTaggedVertex_level A)
  have hi : T.level s ≠ 1 := (hs.trans_lt hp.2).ne
  have hD : d ≠ 0 ∧ T.parent d = s ∧ OutsideOld U d := by
    have h := hFresh.2
    change (if T.level s = 1 then d = s else d ≠ 0 ∧ T.parent d = s ∧ OutsideOld U d) at h
    rwa [ite_eq_right hi] at h
  have locOnly (z : Fin (U.after.vertices+1)) : (∃ a, U.keep.vertex a = z) ∨ z = d := by
    rcases hOnly z with h | ⟨b,hb,hb'⟩ | h
    · exact Or.inl h
    · have e : b = (q,T₀.level q) := List.mem_singleton.mp hb
      rw [e] at hb'
      exact Or.inl ⟨q,congrArg Prod.fst ((U.keep.keep_vertex q).symm.trans hb')⟩
    · exact Or.inr (List.mem_singleton.mp h)
  have hOld (l : Fin 2) : T₀.terminal l ≠ 0 ∧ T₀.parent (T₀.terminal l) = q := by
    have h : T₀.terminal l ∈ taggedVertexChildren T₀ q := by
      rw [(singleTaggedVertex_children A hp).2]
      have choices : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases choices l with hl | hl
      · exact Finset.mem_insert.mpr (Or.inl (congrArg T₀.terminal hl))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg T₀.terminal hl)))
    exact (Finset.mem_filter.mp h).2
  have hNew (z : Fin (U.after.vertices+1)) : (∃ a, U.keep.vertex a = z) ∨ T.level z = 1 := by
    rcases locOnly z with old | fresh
    · exact Or.inl old
    · exact Or.inr ((congrArg T.level fresh).trans (T.ends U.second))
  have hKept (l : Fin 2) : T.terminal (U.keep.spin l) ∈ taggedVertexChildren T s := by
    have hp := kept_parent_if_new_vertices_terminal U.keep hNew (T₀.terminal l) (hOld l).1
    rw [(hOld l).2,U.keep.terminals] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hp⟩
    intro hn
    have hh := T.ends (U.keep.spin l)
    rw [hn,T.rootLevel] at hh
    exact zero_ne_one hh
  have outside (l : Fin 2) : T.terminal (U.keep.spin l) ≠ d := by
    intro h
    have hh : Located U (T₀.terminal l,T₀.level (T₀.terminal l)) d := by
      unfold Located
      rw [U.keep.keep_vertex,U.keep.terminals,h]
    exact hD.2.2 _ (Or.inl rfl) hh
  have oldInj : Function.Injective (fun l : Fin 2 => T.terminal (U.keep.spin l)) := by
    intro l l' h
    have hT := (singleTaggedVertex_children A hp).1
    have vertInj : Function.Injective U.keep.vertex := by
      intro x y h
      apply A.val.base.vertexKeyInjective
      exact (U.keep.vertex_key x).symm.trans ((congrArg U.after.vertexKey h).trans (U.keep.vertex_key y))
    have ho : T₀.terminal l = T₀.terminal l' := vertInj
      ((U.keep.terminals l).trans (h.trans (U.keep.terminals l').symm))
    fin_cases l <;> fin_cases l' <;> first | rfl | exact (hT ho).elim | exact (hT ho.symm).elim
  have stop (l l' : Fin U.arity) : onAncestry T (T.terminal l) (T.terminal l') ↔ T.terminal l = T.terminal l' := by
    constructor
    · intro h
      by_contra ne
      have lt := anc_lt T h ne
      rw [T.ends,T.ends] at lt
      exact (lt_irrefl (1 : Level)) lt
    · rintro e
      rw [e]
      exact Subdivision.ancestry_refl T _
  refine ⟨hKept j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD.1,hD.2.1⟩,outside j,?_,?_⟩
  · intro l
    rw [stop]
    constructor
    · intro h
      rcases U.exhaustive l with ⟨l',rfl⟩ | rfl | rfl
      · exact congrArg U.keep.spin (oldInj h).symm
      · exact hFirst.trans (congrArg U.keep.spin (oldInj (h.trans (congrArg T.terminal hFirst))).symm)
      · exact (outside j h).elim
    · rintro rfl
      rfl
  · intro l
    rw [stop]
    constructor
    · intro h
      rcases U.exhaustive l with ⟨l',rfl⟩ | rfl | rfl
      · exact (outside l' h.symm).elim
      · exact (outside i ((congrArg T.terminal hFirst).symm.trans h.symm)).elim
      · rfl
    · rintro rfl
      rfl

end SKUpper.Route
