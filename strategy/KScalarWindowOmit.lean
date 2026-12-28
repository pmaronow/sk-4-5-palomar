module
public import KScalarWindowMovement
import all KScalarSpineMovement
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open private scalarSpine_retained_transport from KScalarSpineMovement

variable {X : Type}

set_option maxHeartbeats 1200000 in
theorem scalarWindow_retained_omitted (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (a lower l q u : ClockLevel) (hal : a ≤ l) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (hTo : Deletion.Ordered a T) (hTs : T.orderedForks)
    (hTw : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (homit : keep x = false ∨ keep y = false) (v : ℝ) :
    T.run (nativeScalarWeights μ s) lower [x,y]
      (retainedSplitTest q x y (fun U => maskedScalarTree β μ a keep U v)) = 0 := by
  obtain ⟨S,n,B,hSW,hSo,hCut,hT,_,hBO,hUpper⟩ :=
    CompactTree.window_moving_frame a l q u hal hq T hTo hTs hTw
  have hOrd (i : Fin n) : CompactTree.orderedForest q (.cons (B i) .nil) :=
    ⟨fun r cs h => hq.2.trans_le (hUpper i r cs h),(hBO i).2.1,trivial⟩
  have hAfter (i : Fin n) : (B i).forksAfter q := CompactTree.forksAfter_of_orderedForest_child q (B i) (hOrd i)
  have hFresh (z : X) (hz : z ∉ T.labels) (i : Fin n) : z ∉ (B i).labels := by
    intro hi
    apply hz
    rw [hT]
    exact S.mem_plug (indexedFork q B) ((mem_indexedForest_labels B z).mpr ⟨i,hi⟩)
  have hYs : S.omitsOutside y :=
    S.omitsOutside_of_notMem (indexedFork q B) y (fun h => hy (hT.symm ▸ h))
  have hq1 : q < 1 := hq.2.trans_le u.property.2
  have hηq : (nativeScalarWeights μ s).free {q} = 0 := measure_mono_null (singleton_subset_iff.mpr hq) hGap
  have h0 : zeroOverlap ∉ ({q} : Set ClockLevel) := by
    intro h
    have he : zeroOverlap = q := h
    have hq0 : (q:ℝ) = 0 := congrArg Subtype.val he.symm
    exact (not_lt_of_ge l.property.1) (hq0 ▸ (show (l:ℝ) < q from hq.1))
  have hμq : (μ:Measure Paper.Overlap) {q} = 0 := by
    have h := nativeFree_restrict_eq μ s hs hμ (measurableSet_singleton q) h0
    have he := congrArg (fun ν : Measure Paper.Overlap => ν univ) h
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,
      show parisiFreeMeasure μ s {q} = 0 from hηq] at he
    exact he.symm
  have hLocal (z : ℝ) :
      (indexedFork q B).run (nativeScalarWeights μ s) (S.cut lower) [x,y]
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U z)) = 0 := by
    rw [scalarRun_retained_indexed_masked_all β hβ μ s hs hμ (S.cut lower) q hq1 hμq
      B x y hxy (hFresh x hx) (hFresh y hy) hAfter hOrd keep z]
    rcases homit with ho|ho <;> simp [retainedCrossing,maskedChildSlope,ho]
  rw [hT,← scalarSpine_retained_transport β hβ μ s hs keep a lower q S hSo
    (S.excludesClock_of_avoidsWindow (Ioo l u) q hq hSW) (hCut.trans hq.1.le) hq1 hηq
    B x y hxy (hFresh x hx) (hFresh y hy) hYs hAfter v]
  have hZ (z : ℝ) : compactTransition β μ (S.cut a) q (fun _ => 0) z = 0 := by
    unfold compactTransition scalarTransitionExpectation
    exact integral_zero _ _
  simp_rw [hLocal,hZ,scalarSpineLift_zero]

end
end SKSharp.Scalar
