module
public import SKUpper.Marked.FutureStem
public import SKUpper.Marked.PromotionSeparate
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.Marked.GenealogyRankMarks
import all SKUpper.Marked.GenealogyAppendPoints

@[expose] public section
noncomputable section
namespace SKUpper.SourceConstruction
namespace FutureStem

variable {k : ℕ} {H : HistoryTree k} {i : Fin (H.vertices+1)} {q : Level} (S : FutureStem H i q)

abbrev grown := StructuralGraft.history S.after S.fork
abbrev graft := StructuralGraft.keep S.after S.fork
abbrev old := composeKeep S.keep S.graft

def transportedMark (m : HistoryMark H.vertices) : HistoryMark S.grown.vertices :=
  ⟨m.name,m.rank,S.old.vertex m.vertex⟩

theorem transportedMark_injective : Function.Injective S.transportedMark := by
  intro a b he
  cases a
  cases b
  simp only [transportedMark,HistoryMark.mk.injEq] at he ⊢
  exact ⟨he.1,he.2.1,keep_vertex_injective S.old he.2.2⟩

def output : HistoryTree (k+1+1) := {S.grown with
  nextMark := H.nextMark + 2
  marks := H.marks.map S.transportedMark
  marksNodup := H.marksNodup.map S.transportedMark_injective
  marksBelow := by
    intro m h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (H.marksBelow a ha).trans_le (Nat.le_add_right _ _)
  marksNamed := by
    intro a ha b hb he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact congrArg S.transportedMark (H.marksNamed _ hu _ hv he) }

def twoExits : AddressedAppend H where
  arity := k+1+1
  after := S.output
  first := S.fresh.castSucc
  second := Fin.last (k+1)
  distinct := Fin.castSucc_ne_last _
  keep := {
    spin := S.old.spin
    spin_injective := S.old.spin_injective
    vertex := S.old.vertex
    vertex_key := S.old.vertex_key
    point := S.old.point
    point_injective := S.old.point_injective
    keep_vertex := S.old.keep_vertex
    same_time := S.old.same_time
    legality := S.old.legality
    ancestry := S.old.ancestry
    terminals := S.old.terminals }
  exhaustive := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast j =>
      rcases S.exhaust j with ⟨a,rfl⟩ | rfl
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr (Or.inl rfl)

theorem twoExits_marks : AppendMarks S.twoExits [] := ⟨rfl, (List.append_nil _).symm⟩

include S in
theorem geometry (D : Trial) (b : AddressChoice H.vertices) (w : ℝ)
    (hb : choiceAddress D H.skeleton b = (i,H.skeleton.level i)) (hw : q = freeQuantile D w) :
    ∃ B, FutureGeometry D H b w B := by
  let K := S.graft
  let A := S.after.skeleton.attachTerminal S.fork
  let v := K.vertex (S.keep.vertex i)
  let z := K.vertex S.fork
  let t := S.after.skeleton.terminal S.fresh
  let c : AddressChoice H.vertices := .inr (i,w)
  let B := StructuralGraft.attachRankMarks S.twoExits S.twoExits_marks b c v z
  have tz : B.after.skeleton.level z = q := (A.keepLevel _).trans S.time
  have rootmap : K.vertex 0 = 0 := S.after.skeleton.attachTerminal_keep_root S.fork
  have inj := keep_vertex_injective K
  have lold : B.after.skeleton.terminal B.first = K.vertex t := A.keepOld S.fresh
  have marks := StructuralGraft.attachRankMarks_marks S.twoExits S.twoExits_marks b c v z
  have hf : FreshExit B z B.first := by
    refine ⟨fun j e => S.fresh_spin j (Fin.castSucc_inj.mp e),?_⟩
    change (if B.after.skeleton.level z = 1 then _ else _)
    by_cases hq : q = 1
    · rw [ite_eq_left (tz.trans hq)]
      exact lold.trans (congrArg K.vertex (S.exitAtOne hq))
    · rw [ite_eq_right (fun h => hq (tz.symm.trans h))]
      obtain ⟨ht,hp,ho⟩ := S.exitBeforeOne hq
      rw [lold]
      exact ⟨fun h => ht (inj (h.trans rootmap.symm)),
        (S.after.skeleton.attachTerminal_keep_parent S.fork t).trans (congrArg K.vertex hp),OffImage.map K ho⟩
  let E := StructuralGraft.oldFresh S.after S.fork S.fresh
  obtain ⟨u,hu,_,hsecond,ho,_⟩ := StructuralGraft.oldFresh_geometry S.after S.fork S.fresh
  have eu : u = z := (congrArg Prod.fst ((E.keep.keep_vertex _).symm.trans hu)).symm
  subst u
  have hs : FreshExit B z B.second := by
    refine ⟨fun j => Fin.castSucc_ne_last _,?_⟩
    by_cases he : B.after.skeleton.level z = 1
    · have he' : E.after.skeleton.level z = 1 := he
      have h := hsecond.2
      rw [ite_eq_left he'] at h
      rw [ite_eq_left he]
      exact h
    · have he' : E.after.skeleton.level z ≠ 1 := he
      have h := hsecond.2
      rw [ite_eq_right he'] at h
      rw [ite_eq_right he]
      exact ⟨h.1,h.2.1,fun a ha => h.2.2 _ (S.keep.legality a ha)⟩
  refine ⟨B,v,z,?_,OffImage.map K S.off,tz.trans hw,fun h => S.nonroot (inj (h.trans rootmap.symm)),
    (S.after.skeleton.attachTerminal_keep_parent S.fork S.fork).trans (congrArg K.vertex S.parent),
    hf,hs,?_,?_,marks⟩
  · rw [hb]
    exact B.keep.keep_vertex _
  · intro e
    by_cases he : B.after.skeleton.level z = 1
    · exact ⟨rfl,he⟩
    · have hq := hs.2
      rw [ite_eq_right he] at hq

      have h := hsecond.2
      have he' : E.after.skeleton.level z ≠ 1 := he
      rw [ite_eq_right he'] at h
      exact (h.2.2 (t,S.after.skeleton.level t) (Or.inl rfl)
        ((E.keep.keep_vertex t).trans (congrArg (fun j => (j,E.after.skeleton.level j)) (lold.symm.trans e)))).elim
  · intro j
    rcases A.allVertices j with ⟨a,ha⟩ | h
    · rcases S.vertices a with ⟨x,hx⟩ | hx | hx
      · exact Or.inl ⟨x,(congrArg K.vertex hx).trans ha⟩
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl (ha.symm.trans (congrArg K.vertex hx)))))
      · exact Or.inr (Or.inr (by
          rw [ha.symm]
          exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl ((congrArg K.vertex hx).trans lold.symm)))) ))
    · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr h))))))

end FutureStem
end SKUpper.SourceConstruction
