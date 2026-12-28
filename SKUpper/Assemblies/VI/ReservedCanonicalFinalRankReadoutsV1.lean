module
public import SKUpper.Assemblies.VI.ReservedCanonicalFinalRankVerticesV1
import all SKUpper.Assemblies.VI.ReservedCanonicalFinalRankVerticesV1
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set FourPapersCommon

namespace SKUpper.Route

open Marked.NativeSchedule

private theorem fixedRank_droppedHead_on {n : ℕ} (s : Set ℝ)
    (w : ℝ → Fin n → ℝ) (hw : ∀ j, FixedRankCoordinateOn s (fun x => w x j))
    (m : ℕ) : FixedRankCoordinateOn s (fun x => ((List.ofFn (w x)).drop m).head?.getD 0) := by
  by_cases hm : m < n
  · exact fixedRankCoordinate_congr (hw ⟨m,hm⟩) (fun x _ => by
      simp [List.head?_drop,hm])
  · exact Or.inr ⟨0,fun x _ => by simp [List.head?_drop,hm]⟩

private theorem fixedRank_addressParams_on {n : ℕ} (s : Set ℝ)
    (w : ℝ → Fin n → ℝ) (hw : ∀ j, FixedRankCoordinateOn s (fun x => w x j))
    (a : ReservedAddressShape) (m : ℕ) :
    FixedRankCoordinateOn s (fun x => a.slotParams ((List.ofFn (w x)).drop m)) := by
  cases a with
  | structural _ => exact Or.inr ⟨0,fun _ _ => rfl⟩
  | free _ => exact fixedRank_droppedHead_on s w hw m

private theorem fixedRank_moveParams_on {n : ℕ} (s : Set ℝ)
    (w : ℝ → Fin n → ℝ) (hw : ∀ j, FixedRankCoordinateOn s (fun x => w x j))
    (a : ReservedMoveShape) (m : ℕ) :
    FixedRankCoordinateOn s (fun x => (a.slotParams ((List.ofFn (w x)).drop m)).1) ∧
    FixedRankCoordinateOn s (fun x => (a.slotParams ((List.ofFn (w x)).drop m)).2) := by
  have zero : FixedRankCoordinateOn s (fun _ => 0) := Or.inr ⟨0,fun _ _ => rfl⟩
  cases a with
  | oldPair _ _ => exact ⟨zero,zero⟩
  | oldFresh _ a | same a => exact ⟨fixedRank_addressParams_on s w hw a m,zero⟩
  | separate a b =>
    exact ⟨fixedRank_addressParams_on s w hw a m,by
      simpa only [ReservedMoveShape.slotParams,List.drop_drop] using
        fixedRank_addressParams_on s w hw b (m+a.rankCount)⟩
  | branch a =>
    exact ⟨fixedRank_addressParams_on s w hw a m,by
      simpa only [ReservedMoveShape.slotParams,List.drop_drop] using
        fixedRank_droppedHead_on s w hw (m+a.rankCount)⟩

theorem canonicalShapePoint_rankCoordinates_on
    {I : Type} (x : I) (a b : ReservedMoveShape) (s : Set ℝ)
    (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j)) :
    FixedRankCoordinateOn s (fun r => (shapePoint x a b (w r)).1.2.1) ∧
    FixedRankCoordinateOn s (fun r => (shapePoint x a b (w r)).1.2.2) ∧
    FixedRankCoordinateOn s (fun r => (shapePoint x a b (w r)).2.1) ∧
    FixedRankCoordinateOn s (fun r => (shapePoint x a b (w r)).2.2) := by
  obtain ⟨h₁,h₂⟩ := fixedRank_moveParams_on s w hw a 0
  obtain ⟨h₃,h₄⟩ := fixedRank_moveParams_on s w hw b a.rankCount
  simpa only [shapePoint,List.drop_zero] using And.intro h₁ ⟨h₂,h₃,h₄⟩

theorem canonicalScheduledRow_finalVertex_shapePoint_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (i : Fin (J.secondCell.output.ref.vertices+1)) (f : ℝ → Level)
    (read : ∀ r (hr : r ∈ s), f r =
      (J.secondCell.output.history (J.lift ⟨shapePoint x a b (w r),domain r hr⟩)).skeleton.level i) :
    FixedRankLevelOn D s f := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := canonicalShapePoint_rankCoordinates_on x a b s w hw
  exact canonicalScheduledRow_finalVertexLevel_on g J x
    (fun r => (shapePoint x a b (w r)).1.2) (fun r => (shapePoint x a b (w r)).2)
    s domain h₁ h₂ h₃ h₄ i f read

theorem canonicalFinalCell_contraction_level_eq_vertex
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    {F : HistoryFamily I k} (J : RowIndex choices F) (path : List FieldStep)
    (i : Fin (J.secondCell.output.ref.vertices+1))
    (href : (J.secondCell.template.after.contraction.point path).2 =
      J.secondCell.template.after.skeleton.level i) (p : J.secondFiber) :
    ((J.secondCell.output.history p).contraction.point path).2 =
      (J.secondCell.output.history p).skeleton.level i := by
  exact congrArg (J.secondCell.relevel p) href

theorem canonicalScheduledRow_finalContraction_shapePoint_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (path : List FieldStep) (i : Fin (J.secondCell.output.ref.vertices+1))
    (href : (J.secondCell.template.after.contraction.point path).2 =
      J.secondCell.template.after.skeleton.level i) (f : ℝ → Level)
    (read : ∀ r (hr : r ∈ s), f r =
      ((J.secondCell.output.history (J.lift ⟨shapePoint x a b (w r),domain r hr⟩)).contraction.point path).2) :
    FixedRankLevelOn D s f :=
  canonicalScheduledRow_finalVertex_shapePoint_on g J x a b s w hw domain i f
    (fun r hr => (read r hr).trans (canonicalFinalCell_contraction_level_eq_vertex J path i href _))

theorem canonicalScheduledRow_finalClock_shapePoint_on
    {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ} {choices : SourceChoices D}
    (g : AllGeometry choices) {F : HistoryFamily I k} (J : RowIndex choices F)
    (x : I) (a b : ReservedMoveShape) (s : Set ℝ) (w : ℝ → Fin (a.rankCount+b.rankCount) → ℝ)
    (hw : ∀ j, FixedRankCoordinateOn s (fun r => w r j))
    (domain : ∀ r ∈ s, shapePoint x a b (w r) ∈ J.occupied)
    (n : ℕ) (i : Fin (J.secondCell.output.ref.vertices+1))
    (href : J.secondCell.template.after.original.level n = J.secondCell.template.after.skeleton.level i)
    (f : ℝ → Level)
    (read : ∀ r (hr : r ∈ s), f r = J.fixedNativeClockV1 ⟨shapePoint x a b (w r),domain r hr⟩ n) :
    FixedRankLevelOn D s f :=
  canonicalScheduledRow_finalVertex_shapePoint_on g J x a b s w hw domain i f
    (fun r hr => (read r hr).trans (congrArg
      (J.secondCell.relevel (J.lift ⟨shapePoint x a b (w r),domain r hr⟩)) href))

end SKUpper.Route
