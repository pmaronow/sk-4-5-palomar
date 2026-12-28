module
public import SKUpper.Assemblies.VI.ReservedUnaryAppendReceiverV13
public import SKUpper.Assemblies.VI.ReservedCanonicalAppendMarksV11
public import SKUpper.Assemblies.VI.ReservedNativeClassPromotionV6

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

namespace ReservedUnaryAppendReceiverV13

variable {k : ℕ} {J : HistoryTree k} {Y : AddressedAppend J} {a : TreeAddress J.vertices}

def CarriesMarksV15 (R : ReservedUnaryAppendReceiverV13 Y a) : Prop :=
  R.after.nextMark = Y.after.nextMark ∧
    R.after.marks = Y.after.marks.map (reservedCarryMarkV11 R.keep.vertex)

theorem used_marksV15 (j : Fin (Y.after.vertices+1)) (h : Located Y a j) :
    (usedV13 j h).CarriesMarksV15 := by
  constructor
  · rfl
  · change Y.after.marks = Y.after.marks.map (reservedCarryMarkV11 id)
    have same : reservedCarryMarkV11 (id : Fin (Y.after.vertices+1) → _) = id := by
      funext m
      cases m
      rfl
    rw [same,List.map_id]

theorem unused_marksV15 (ha : legalAddress J.skeleton a)
    (lo : Y.after.skeleton.level (Y.after.skeleton.parent (Y.keep.point a).1) < (Y.keep.point a).2)
    (hi : (Y.keep.point a).2 < Y.after.skeleton.level (Y.keep.point a).1) :
    (unusedV13 ha lo hi).CarriesMarksV15 :=
  ⟨(Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).nextMark,
    (Subdivision.nativePromotion Y.after (Y.keep.point a) lo hi).marks⟩

set_option backward.isDefEq.respectTransparency false in
theorem appendMarksV15 (R : ReservedUnaryAppendReceiverV13 Y a) (carry : R.CarriesMarksV15)
    (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2) (hi : a.2 < J.skeleton.level a.1)
    {extra : List (HistoryMark Y.after.vertices)} (original : AppendMarks Y extra) :
    AppendMarks (R.appendV13 lo hi) (extra.map (reservedCarryMarkV11 R.keep.vertex)) := by
  have markBase : (R.baseV13 lo hi).marks = J.marks.map (reservedCarryMarkV11 (Subdivision.keep a.1)) :=
    (Subdivision.nativePromotion J a lo hi).marks
  have nextBase : (R.baseV13 lo hi).nextMark = J.nextMark :=
    (Subdivision.nativePromotion J a lo hi).nextMark
  refine ⟨carry.1.trans (original.1.trans (congrArg (·+2) nextBase.symm)),?_⟩
  let f : Fin (J.vertices+2) → Fin (R.after.vertices+1) :=
    Subdivision.paddedVertexV13 (Y.keep.compV13 R.keep) a R.cut
  change R.after.marks = ((R.baseV13 lo hi).marks.map (reservedCarryMarkV11 f)) ++ _
  have keep {j : Fin (J.vertices+1)} :
      f (Subdivision.keep a.1 j) = R.keep.vertex (Y.keep.vertex j) := by
    change Subdivision.paddedVertexV13 (Y.keep.compV13 R.keep) a R.cut (Subdivision.keep a.1 j) = _
    rw [Subdivision.paddedVertexV13,Fin.insertNth_apply_succAbove]
    rfl
  rw [carry.2,original.2,List.map_append,markBase,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  cases m
  simp only [Function.comp_apply, reservedCarryMarkV11, keep]

end ReservedUnaryAppendReceiverV13

theorem reservedPaddedChoiceMarkV15 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} {D : Trial}
    (a : TreeAddress J.vertices)
    (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2) (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    {u v z : ℕ} (f : Fin (u+1) → Fin (z+1)) (g : Fin (v+1) → Fin (z+1))
    {i : Fin (u+1)} {j : Fin (v+1)} (eq : f i = g j) {n m : ℕ} (names : n = m)
    (b : AddressChoice H.vertices) :
    (newChoiceMark n i b).map (reservedCarryMarkV11 f) =
      (newChoiceMark m j ((Subdivision.nativePromotion_moveTransportV6 D J a lo hi).rank
        (pre.rankEquiv b))).map (reservedCarryMarkV11 g) := by
  subst m
  cases b with
  | inl i => rfl
  | inr b =>
    obtain ⟨i',w⟩ := b
    change ([⟨n,some w,f i⟩] : List (HistoryMark z)) = [⟨n,some w,g j⟩]
    rw [eq]

end SKUpper
