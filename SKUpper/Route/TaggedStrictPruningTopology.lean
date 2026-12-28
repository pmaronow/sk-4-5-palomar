module
public import SKUpper.Route.TaggedStrictPruningRank
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Route.TaggedStrictPruning

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev ConeVertices {k : ℕ} (H : HistoryTree k) (p : Fin (H.vertices+1)) :=
  {x // onAncestry H.skeleton p x}

abbrev ConeSpins {k : ℕ} (H : HistoryTree k) (p : Fin (H.vertices+1)) :=
  {i // onAncestry H.skeleton p (H.skeleton.terminal i)}

def coneRoot {k : ℕ} (H : HistoryTree k) (p : Fin (H.vertices+1)) : ConeVertices H p :=
  ⟨p,Subdivision.ancestry_refl H.skeleton p⟩

def coneTerminal {k : ℕ} (H : HistoryTree k) (p : Fin (H.vertices+1)) (i : ConeSpins H p) :
    ConeVertices H p := ⟨H.skeleton.terminal i.val,i.property⟩

structure ForkConeTopology {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l)
    (p : Fin (H.vertices+1)) (q : Fin (J.vertices+1)) where
  vertex : ConeVertices H p ≃ ConeVertices J q
  spin : ConeSpins H p ≃ ConeSpins J q
  root : vertex (coneRoot H p) = coneRoot J q
  level : ∀ i, J.skeleton.level (vertex i).val = H.skeleton.level i.val
  ancestry : ∀ i j, onAncestry J.skeleton (vertex i).val (vertex j).val ↔
    onAncestry H.skeleton i.val j.val
  terminals : ∀ i, vertex (coneTerminal H p i) = coneTerminal J q (spin i)

namespace ForkConeTopology

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  {p : Fin (H.vertices+1)} {q : Fin (J.vertices+1)}

private theorem cone_not_root {k : ℕ} {H : HistoryTree k} {p i : Fin (H.vertices+1)}
    (h : onAncestry H.skeleton p i) (hp : 0 < H.skeleton.level p) : i ≠ 0 := by
  intro eq
  have he := ancestry_level_le h
  rw [eq,H.skeleton.rootLevel] at he
  exact hp.not_ge he

def symm (e : ForkConeTopology H J p q) : ForkConeTopology J H q p where
  vertex := e.vertex.symm
  spin := e.spin.symm
  root := (e.vertex.symm_apply_eq.mpr e.root.symm)
  level i := by rw [← e.level (e.vertex.symm i),e.vertex.apply_symm_apply]
  ancestry i j := by
    have h := (e.ancestry (e.vertex.symm i) (e.vertex.symm j)).symm
    simpa only [Equiv.apply_symm_apply] using h
  terminals i := by
    apply e.vertex.injective
    simpa only [Equiv.apply_symm_apply] using (e.terminals (e.spin.symm i)).symm

theorem level_root (e : ForkConeTopology H J p q) :
    J.skeleton.level q = H.skeleton.level p := by
  have h := e.level (coneRoot H p)
  rw [e.root] at h
  exact h

theorem vertex_ne_cut_iff (e : ForkConeTopology H J p q) (i : ConeVertices H p) :
    (e.vertex i).val ≠ q ↔ i.val ≠ p := by
  rw [ne_eq,ne_eq]
  apply not_congr
  constructor
  · intro h
    exact congrArg Subtype.val (e.vertex.injective ((Subtype.ext h).trans e.root.symm))
  · intro h
    rw [show i = coneRoot H p from Subtype.ext h,e.root]
    rfl

def vertexParent (i : ConeVertices H p) (h : i.val ≠ p) : ConeVertices H p :=
  ⟨H.skeleton.parent i.val,Subdivision.ancestry_parent_of_ne H.skeleton i.property h.symm⟩

theorem parent (e : ForkConeTopology H J p q) (hp : 0 < H.skeleton.level p)
    (i : ConeVertices H p) (h : i.val ≠ p) :
    e.vertex (vertexParent i h) = vertexParent (e.vertex i) ((e.vertex_ne_cut_iff i).mpr h) := by
  let a := vertexParent i h
  let b := vertexParent (e.vertex i) ((e.vertex_ne_cut_iff i).mpr h)
  let c := e.vertex.symm b
  have hic : H.skeleton.parent i.val ≠ i.val := (H.skeleton.parentEarlier _ (cone_not_root i.property hp)).1.ne
  have hqi : 0 < J.skeleton.level q := e.level_root.symm ▸ hp
  have hib : J.skeleton.parent (e.vertex i).val ≠ (e.vertex i).val :=
    (J.skeleton.parentEarlier _ (cone_not_root (e.vertex i).property hqi)).1.ne
  have hac : onAncestry J.skeleton (e.vertex a).val (e.vertex i).val :=
    (e.ancestry a i).2 (Subdivision.ancestry_parent H.skeleton i.val)
  have hac' : onAncestry J.skeleton (e.vertex a).val b.val :=
    Subdivision.ancestry_parent_of_ne J.skeleton hac
      (fun eq => hic (congrArg Subtype.val (e.vertex.injective (Subtype.ext eq))))
  have hci : onAncestry H.skeleton c.val i.val := by
    apply (e.ancestry c i).1
    rw [show e.vertex c = b from e.vertex.apply_symm_apply b]
    exact Subdivision.ancestry_parent J.skeleton (e.vertex i).val
  have hca : onAncestry H.skeleton c.val a.val :=
    Subdivision.ancestry_parent_of_ne H.skeleton hci (fun eq =>
      hib (congrArg Subtype.val ((e.vertex.apply_symm_apply b).symm.trans
        (congrArg e.vertex (Subtype.ext eq)))))
  have hca' := (e.ancestry c a).2 hca
  rw [show e.vertex c = b from e.vertex.apply_symm_apply b] at hca'
  apply Subtype.ext
  by_contra he
  exact (ancestry_level_lt hac' he).not_ge (ancestry_level_le hca')

private theorem child_in_cone {k : ℕ} {H : HistoryTree k} {p : Fin (H.vertices+1)}
    (i : ConeVertices H p) {j : Fin (H.vertices+1)} (h : H.skeleton.parent j = i.val) :
    onAncestry H.skeleton p j :=
  Subdivision.ancestry_trans H.skeleton i.property (h ▸ Subdivision.ancestry_parent H.skeleton j)

private theorem child_ne_cut {k : ℕ} {H : HistoryTree k} {p : Fin (H.vertices+1)}
    (i : ConeVertices H p) {j : Fin (H.vertices+1)} (h : H.skeleton.parent j = i.val)
    (hp : 0 < H.skeleton.level p) : j ≠ p := by
  intro e
  have he := (H.skeleton.parentEarlier _ (cone_not_root (Subdivision.ancestry_refl H.skeleton p) hp)).2
  have ep : H.skeleton.parent p = i.val := (congrArg H.skeleton.parent e).symm.trans h
  rw [ep] at he
  exact he.not_ge (ancestry_level_le i.property)

theorem outgoing (e : ForkConeTopology H J p q)
    (hp : 0 < H.skeleton.level p) (i : ConeVertices H p) :
    outgoingCount J.skeleton (e.vertex i).val = outgoingCount H.skeleton i.val := by
  let T := H.skeleton
  let U := J.skeleton
  have hq : 0 < U.level q := e.level_root.symm ▸ hp
  unfold outgoingCount
  congr 1
  · symm
    let S := Finset.univ.filter fun j => j ≠ 0 ∧ T.parent j = i.val
    let R := Finset.univ.filter fun j => j ≠ 0 ∧ U.parent j = (e.vertex i).val
    have srcPar (j : Fin (H.vertices+1)) (h : j ∈ S) : T.parent j = i.val :=
      (Finset.mem_filter.mp h).2.2
    let f (j : Fin (H.vertices+1)) (hj : j ∈ S) := (e.vertex ⟨j,child_in_cone i (srcPar j hj)⟩).val
    change S.card = R.card
    apply Finset.card_bij f
    · intro j hj
      let a : ConeVertices H p := ⟨j,child_in_cone i (srcPar j hj)⟩
      have eq : vertexParent a (child_ne_cut i (srcPar j hj) hp) = i :=
        Subtype.ext (srcPar j hj)
      have parent := e.parent hp a (child_ne_cut i (srcPar j hj) hp)
      rw [eq] at parent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        cone_not_root (e.vertex a).property hq,(congrArg Subtype.val parent).symm⟩
    · intro a ha b hb eq
      exact congrArg Subtype.val (e.vertex.injective (Subtype.ext eq))
    · intro j hj
      have edge := (Finset.mem_filter.mp hj).2.2
      let b : ConeVertices J q := ⟨j,child_in_cone (e.vertex i) edge⟩
      let a := e.vertex.symm b
      have eq : vertexParent b (child_ne_cut (e.vertex i) edge hq) = e.vertex i := Subtype.ext edge
      have he := e.symm.parent hq b (child_ne_cut (e.vertex i) edge hq)
      rw [eq] at he
      have pa : T.parent a.val = i.val := by
        simpa only [symm,Equiv.symm_apply_apply] using (show T.parent a.val = (e.vertex.symm (e.vertex i)).val from (congrArg Subtype.val he).symm)
      refine ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,cone_not_root a.property hp,pa⟩,?_⟩
      have equal : (⟨a.val,child_in_cone i pa⟩ : ConeVertices H p) = a := Subtype.ext rfl
      change (e.vertex ⟨a.val,child_in_cone i pa⟩).val = j
      rw [equal]
      exact congrArg Subtype.val (e.vertex.apply_symm_apply b)
  · symm
    let S := Finset.univ.filter fun j => T.terminal j = i.val
    let R := Finset.univ.filter fun j => U.terminal j = (e.vertex i).val
    have srcTerm (j : Fin k) (h : j ∈ S) : T.terminal j = i.val := (Finset.mem_filter.mp h).2
    let f (j : Fin k) (hj : j ∈ S) := (e.spin ⟨j,(srcTerm j hj).symm ▸ i.property⟩).val
    change S.card = R.card
    apply Finset.card_bij f
    · intro j hj
      let a : ConeSpins H p := ⟨j,(srcTerm j hj).symm ▸ i.property⟩
      have eq : coneTerminal H p a = i := Subtype.ext (srcTerm j hj)
      have he := e.terminals a
      rw [eq] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg Subtype.val he).symm⟩
    · intro a ha b hb h
      exact congrArg Subtype.val (e.spin.injective (Subtype.ext h))
    · intro j hj
      have eq := (Finset.mem_filter.mp hj).2
      let b : ConeSpins J q := ⟨j,eq.symm ▸ (e.vertex i).property⟩
      let a := e.spin.symm b
      have he : coneTerminal J q b = e.vertex i := Subtype.ext eq
      have ha := e.symm.terminals b
      rw [he] at ha
      have qa : T.terminal a.val = i.val := by
        simpa only [symm,Equiv.symm_apply_apply] using (show T.terminal a.val = (e.vertex.symm (e.vertex i)).val from (congrArg Subtype.val ha).symm)
      refine ⟨a.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,qa⟩,?_⟩
      have equal : (⟨a.val,qa.symm ▸ i.property⟩ : ConeSpins H p) = a := Subtype.ext rfl
      change (e.spin ⟨a.val,qa.symm ▸ i.property⟩).val = j
      rw [equal]
      exact congrArg Subtype.val (e.spin.apply_symm_apply b)

private theorem testedVertex_in_cone {k : ℕ} {H : HistoryTree k} {p : Fin (H.vertices+1)}
    (i j : ConeSpins H p) : onAncestry H.skeleton p (H.testedVertex (i.val,j.val)) := by
  let a := H.testedVertex (i.val,j.val)
  change onAncestry H.skeleton p a
  have h := TaggedEarlierV3.commonPointGeometry H.contraction i.val j.val
  have ha : onAncestry H.skeleton a (H.skeleton.terminal i.val) := h.2.1
  rcases ancestry_comparable i.property ha with hh | hh
  · exact hh
  · by_cases he : a = p
    · rw [he]
      exact Subdivision.ancestry_refl H.skeleton p
    · exact ((ancestry_level_lt hh he).not_ge (h.2.2.2 p i.property j.property)).elim

theorem pairMeet (e : ForkConeTopology H J p q) (i j : ConeSpins H p) :
    SKUpper.pairMeet H.original (i.val,j.val) =
      SKUpper.pairMeet J.original ((e.spin i).val,(e.spin j).val) := by
  have le_meet {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
      {p : Fin (H.vertices+1)} {q : Fin (J.vertices+1)}
      (e : ForkConeTopology H J p q) (i j : ConeSpins H p) :
      SKUpper.pairMeet H.original (i.val,j.val) ≤
        SKUpper.pairMeet J.original ((e.spin i).val,(e.spin j).val) := by
    let a : ConeVertices H p :=
      ⟨H.testedVertex (i.val,j.val),testedVertex_in_cone i j⟩
    have ha := TaggedEarlierV3.commonPointGeometry H.contraction i.val j.val
    have hb := TaggedEarlierV3.commonPointGeometry J.contraction (e.spin i).val (e.spin j).val
    have hi : onAncestry J.skeleton (e.vertex a).val (e.vertex (coneTerminal H p i)).val :=
      (e.ancestry a (coneTerminal H p i)).mpr ha.2.1
    have hj : onAncestry J.skeleton (e.vertex a).val (e.vertex (coneTerminal H p j)).val :=
      (e.ancestry a (coneTerminal H p j)).mpr ha.2.2.1
    rw [e.terminals] at hi hj
    rw [← ha.1,← hb.1]
    exact (e.level a).symm.le.trans (hb.2.2.2 _ hi hj)
  refine le_antisymm (le_meet e i j) ?_
  simpa only [symm,Equiv.symm_apply_apply] using le_meet e.symm (e.spin i) (e.spin j)

def toRankEquiv (e : ForkConeTopology H J p q) (hp : 0 < H.skeleton.level p) :
    ForkConeEquiv H J p q :=
  ⟨e.vertex,e.spin,congrArg Subtype.val e.root,e.level,
    fun i hi => (congrArg (fun x : ConeVertices J q => J.skeleton.level x.val)
      (e.parent hp i hi)).symm.trans (e.level (vertexParent i hi)),
    e.outgoing hp⟩

end ForkConeTopology
end SKUpper.Route.TaggedStrictPruning
