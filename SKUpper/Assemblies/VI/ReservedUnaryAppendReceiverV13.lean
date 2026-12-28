module
public import SKUpper.Assemblies.VI.ReservedPaddedBaseEmbeddingV13
public import SKUpper.Marked.FutureStem
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

namespace KeepsHistory

def compV13 {k l n : ℕ} {H : HistoryTree k} {J : HistoryTree l} {V : HistoryTree n}
    (L : KeepsHistory H J) (K : KeepsHistory J V) : KeepsHistory H V where
  spin := K.spin ∘ L.spin
  spin_injective := K.spin_injective.comp L.spin_injective
  vertex := K.vertex ∘ L.vertex
  vertex_key := fun i => (K.vertex_key _).trans (L.vertex_key i)
  point := K.point ∘ L.point
  point_injective := fun _ _ ha hb e =>
    L.point_injective _ _ ha hb (K.point_injective _ _ (L.legality _ ha) (L.legality _ hb) e)
  keep_vertex := fun i => (congrArg K.point (L.keep_vertex i)).trans (K.keep_vertex _)
  same_time := fun _ h => (K.same_time _ (L.legality _ h)).trans (L.same_time _ h)
  legality := fun _ h => K.legality _ (L.legality _ h)
  ancestry := fun _ _ ha hb => (K.ancestry _ _ (L.legality _ ha) (L.legality _ hb)).trans
    (L.ancestry _ _ ha hb)
  terminals := fun i => (congrArg K.vertex (L.terminals i)).trans (K.terminals _)

def reflV13 {k : ℕ} (H : HistoryTree k) : KeepsHistory H H where
  spin := id
  spin_injective := fun _ _ h => h
  vertex := id
  vertex_key := fun _ => rfl
  point := id
  point_injective := fun _ _ _ _ h => h
  keep_vertex := fun _ => rfl
  same_time := fun _ _ => rfl
  legality := fun _ h => h
  ancestry := fun _ _ _ _ => rfl
  terminals := fun _ => rfl

end KeepsHistory

theorem reservedAppend_pointOwnerV13 {k : ℕ} {J : HistoryTree k} (Y : AddressedAppend J)
    {a : TreeAddress J.vertices} (ha : legalAddress J.skeleton a) :
    ∃ d, legalAddress J.skeleton d ∧ Located Y d (Y.keep.point a).1 := by
  have atTop (j : Fin (J.vertices+1)) (n : ℕ) :
      ∃ d, legalAddress J.skeleton d ∧
        Located Y d (ascend Y.after.skeleton (Y.keep.vertex j) n) := by
    induction n with
    | zero => exact ⟨_,vertexAddress_legal _ _,Y.keep.keep_vertex j⟩
    | succ n ih =>
      obtain ⟨d,hd,hl⟩ := ih
      exact parent_located_somewhere hd hl
  have hb := Y.keep.legality a ha
  have inOld := Y.keep.ancestry a (vertexAddress J.skeleton a.1) ha (vertexAddress_legal _ _)
  rw [show Y.keep.point (vertexAddress J.skeleton a.1) =
    vertexAddress Y.after.skeleton (Y.keep.vertex a.1) from Y.keep.keep_vertex a.1] at inOld
  have meetA : addressMeet J.skeleton a (vertexAddress J.skeleton a.1) = a.2 :=
    (meet_eq_left ha (vertexAddress_legal _ _)).2 ⟨ancestry_refl _ _,legal_le_level ha⟩
  have anc := ((meet_eq_left hb (vertexAddress_legal _ _)).1
    (inOld.trans (meetA.trans (Y.keep.same_time a ha).symm))).1
  obtain ⟨n,hn⟩ := SKUpper.ancestry_iff.1 anc
  change ascend Y.after.skeleton (Y.keep.vertex a.1) n = (Y.keep.point a).1 at hn
  rw [← hn]
  exact atTop a.1 n

structure ReservedUnaryAppendReceiverV13 {k : ℕ} {J : HistoryTree k} (Y : AddressedAppend J)
    (a : TreeAddress J.vertices) where
  after : HistoryTree Y.arity
  keep : KeepsHistory Y.after after
  spin : ∀ i, keep.spin i = i
  cut : Fin (after.vertices+1)
  position : keep.point (Y.keep.point a) = (cut,after.skeleton.level cut)
  vertices : ∀ i, (∃ j, keep.vertex j = i) ∨ i = cut
  outsideParent : ∀ j, OutsideOld Y j →
    after.skeleton.parent (keep.vertex j) = keep.vertex (Y.after.skeleton.parent j)

namespace ReservedUnaryAppendReceiverV13

variable {k : ℕ} {J : HistoryTree k} {Y : AddressedAppend J} {a : TreeAddress J.vertices}

def usedV13 (j : Fin (Y.after.vertices+1)) (h : Located Y a j) :
    ReservedUnaryAppendReceiverV13 Y a where
  after := Y.after
  keep := KeepsHistory.reflV13 _
  spin := fun _ => rfl
  cut := j
  position := h
  vertices := fun j => Or.inl ⟨j,rfl⟩
  outsideParent := fun _ _ => rfl

def unusedV13 (ha : legalAddress J.skeleton a)
    (lo : Y.after.skeleton.level (Y.after.skeleton.parent (Y.keep.point a).1) < (Y.keep.point a).2)
    (hi : (Y.keep.point a).2 < Y.after.skeleton.level (Y.keep.point a).1) :
    ReservedUnaryAppendReceiverV13 Y a where
  after := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).after
  keep := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).keep
  spin := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).spin
  cut := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).inserted
  position := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).position
  vertices := (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).vertices
  outsideParent := by
    intro j hj
    apply (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).otherParents
    intro eq
    obtain ⟨b,hb,loc⟩ := reservedAppend_pointOwnerV13 Y ha
    exact hj b hb (eq.symm ▸ loc)

variable (R : ReservedUnaryAppendReceiverV13 Y a)
    (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2) (hi : a.2 < J.skeleton.level a.1)

def baseV13 : HistoryTree k :=
  Subdivision.paddedKeysV13 (Y.keep.compV13 R.keep) a lo hi R.cut R.position

def appendV13 : AddressedAppend (R.baseV13 lo hi) where
  arity := Y.arity
  after := R.after
  keep := Subdivision.keepPaddedBaseV13 (Y.keep.compV13 R.keep) a lo hi R.cut R.position
  first := Y.first
  second := Y.second
  distinct := Y.distinct
  exhaustive := fun j => (Y.exhaustive j).imp_left fun ⟨i,h⟩ =>
    ⟨i,(R.spin (Y.keep.spin i)).trans h⟩

theorem spinV13 (i : Fin k) : (R.appendV13 lo hi).keep.spin i = Y.keep.spin i :=
  R.spin _

theorem terminalV13 (i : Fin Y.arity) :
    R.after.skeleton.terminal i = R.keep.vertex (Y.after.skeleton.terminal i) := by
  rw [R.keep.terminals,R.spin]

theorem locatedV13 {b : TreeAddress J.vertices} {j : Fin (Y.after.vertices+1)}
    (h : Located Y b j) :
    Located (R.appendV13 lo hi) (Subdivision.point a.1 a.2 b) (R.keep.vertex j) := by
  change R.keep.point (Y.keep.point (Subdivision.dropPointV13 a.1 (Subdivision.point a.1 a.2 b))) = _
  rw [Subdivision.dropPoint_pointV13,h]
  exact R.keep.keep_vertex _

theorem outsideV13 {j : Fin (Y.after.vertices+1)} (h : OutsideOld Y j) :
    OutsideOld (R.appendV13 lo hi) (R.keep.vertex j) := by
  intro b hb loc
  let s := Subdivision.dropPointV13 a.1 b
  have hs := (Subdivision.dropPoint_legalV13 J.skeleton a.1 a.2 lo hi hb).1
  apply h s hs
  apply R.keep.point_injective _ _ (Y.keep.legality s hs) (vertexAddress_legal _ _)
  exact loc.trans (R.keep.keep_vertex j).symm

theorem coverV13 (sites : List (TreeAddress J.vertices)) (extra : List (Fin (Y.after.vertices+1)))
    (h : OnlyAppendVertices Y sites extra) :
    OnlyAppendVertices (R.appendV13 lo hi) (sites.map (Subdivision.point a.1 a.2))
      (extra.map R.keep.vertex) := by
  intro i
  rcases R.vertices i with ⟨j,rfl⟩ | rfl
  · rcases h j with ⟨z,rfl⟩ | ⟨b,hb,loc⟩ | hx
    · exact Or.inl ⟨Subdivision.keep a.1 z,by
        change Subdivision.paddedVertexV13 (Y.keep.compV13 R.keep) a R.cut
          (Subdivision.keep a.1 z) = _
        rw [Subdivision.paddedVertexV13,Fin.insertNth_apply_succAbove]
        rfl⟩
    · exact Or.inr (Or.inl ⟨_,List.mem_map.mpr ⟨_,hb,rfl⟩,R.locatedV13 lo hi loc⟩)
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_,hx,rfl⟩))
  · exact Or.inl ⟨Subdivision.pivot a.1,by
      change Subdivision.paddedVertexV13 (Y.keep.compV13 R.keep) a R.cut (Subdivision.pivot a.1) = _
      rw [Subdivision.paddedVertexV13,Fin.insertNth_apply_same]⟩

theorem coverNamedV13 (sites : List (TreeAddress J.vertices)) (extra : List (Fin (Y.after.vertices+1)))
    (h : OnlyAppendVertices Y sites extra)
    (newSites : List (TreeAddress (R.baseV13 lo hi).vertices))
    (newExtra : List (Fin (R.after.vertices+1)))
    (hs : newSites = sites.map (Subdivision.point a.1 a.2)) (he : newExtra = extra.map R.keep.vertex) :
    OnlyAppendVertices (R.appendV13 lo hi) newSites newExtra := by
  rw [hs,he]
  exact R.coverV13 lo hi sites extra h

theorem freshExitV13 {j : Fin (Y.after.vertices+1)} {i : Fin Y.arity} (h : FreshExit Y j i) :
    FreshExit (R.appendV13 lo hi) (R.keep.vertex j) i := by
  refine ⟨fun t eq => h.1 t ((R.spinV13 lo hi t).symm.trans eq),?_⟩
  change if R.after.skeleton.level (R.keep.vertex j) = 1 then
    R.after.skeleton.terminal i = R.keep.vertex j else
    R.after.skeleton.terminal i ≠ 0 ∧
    R.after.skeleton.parent (R.after.skeleton.terminal i) = R.keep.vertex j ∧
    OutsideOld (R.appendV13 lo hi) (R.after.skeleton.terminal i)
  rw [keep_level, R.terminalV13]
  have shape := h.2
  by_cases top : Y.after.skeleton.level j = 1
  · rw [ite_eq_left top] at shape ⊢
    exact congrArg R.keep.vertex shape
  · rw [ite_eq_right top] at shape ⊢
    obtain ⟨notRoot,parent,outside⟩ := shape
    refine ⟨fun e => notRoot (SourceConstruction.keep_vertex_injective R.keep
      (e.trans (keep_root R.keep).symm)), ?_, R.outsideV13 lo hi outside⟩
    rw [R.outsideParent _ outside, parent]

theorem distinctV13 {i j : Fin (Y.after.vertices+1)}
    (h : DistinctExitFields Y i j) :
    DistinctExitFields (R.appendV13 lo hi) (R.keep.vertex i) (R.keep.vertex j) := by
  intro eq
  change R.after.skeleton.terminal Y.first = R.after.skeleton.terminal Y.second at eq
  rw [R.terminalV13,R.terminalV13] at eq
  obtain ⟨e,t⟩ := h (SourceConstruction.keep_vertex_injective R.keep eq)
  exact ⟨congrArg R.keep.vertex e,(keep_level R.keep i).trans t⟩

end ReservedUnaryAppendReceiverV13
end SKUpper
