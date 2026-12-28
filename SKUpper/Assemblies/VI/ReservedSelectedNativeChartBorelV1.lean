module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeKeyRowsV1

public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

private theorem measurable_shapeRankAt {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (offset j : ℕ) : Measurable (fun x => ((List.ofFn (ranks x)).drop offset)[j]?.getD 0) := by
  by_cases hj : offset + j < n
  · simpa [List.getElem?_drop,List.getElem?_ofFn,hj,Nat.add_comm] using h ⟨offset+j,hj⟩
  · simp [List.getElem?_drop,hj]

private theorem measurable_addressSlotParams {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (a : ReservedAddressShape) (offset : ℕ) :
    Measurable (fun x => a.slotParams ((List.ofFn (ranks x)).drop offset)) := by
  cases a with
  | structural => exact measurable_const
  | free =>
    simpa only [ReservedAddressShape.slotParams,List.head?_eq_getElem?] using measurable_shapeRankAt h offset 0

private theorem measurable_moveSlotParams {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (s : ReservedMoveShape) (offset : ℕ) :
    Measurable (fun x => s.slotParams ((List.ofFn (ranks x)).drop offset)) := by
  cases s with
  | oldPair => exact measurable_const
  | oldFresh _ a | same a => exact (measurable_addressSlotParams h a offset).prodMk measurable_const
  | separate a b =>
    simpa only [ReservedMoveShape.slotParams,List.drop_drop] using
      (measurable_addressSlotParams h a offset).prodMk (measurable_addressSlotParams h b (offset+a.rankCount))
  | branch a =>
    simpa only [ReservedMoveShape.slotParams,List.drop_drop,List.head?_eq_getElem?] using
      (measurable_addressSlotParams h a offset).prodMk (measurable_shapeRankAt h (offset+a.rankCount) 0)

theorem measurable_nativeShapePointV1 {I : Type} [MeasurableSpace I]
    (a b : ReservedMoveShape) :
    Measurable (fun p : I × (Fin (a.rankCount+b.rankCount) → ℝ) => shapePoint p.1 a b p.2) := by
  have hRanks (j : Fin (a.rankCount+b.rankCount)) :
      Measurable (fun p : I × (Fin (a.rankCount+b.rankCount) → ℝ) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (measurable_fst.prodMk (by simpa only [List.drop_zero] using measurable_moveSlotParams hRanks a 0)).prodMk
    (measurable_moveSlotParams hRanks b a.rankCount)

theorem measurableSet_protectedShapeRowV1 {D : Trial} {choices : SourceChoices D}
    (key : ReservedSourceKeyV2) (J : RowIndex choices (protectedScheduledFamilyV1 key.tied)) :
    MeasurableSet {p : ProtectedExterior × (Fin key.rankCount → ℝ) |
      shapePoint p.1 key.first key.second p.2 ∈ J.occupied} :=
  J.measurableSet_occupied.preimage (measurable_nativeShapePointV1 key.first key.second)

end SKUpper.Route
