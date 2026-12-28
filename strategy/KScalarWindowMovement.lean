module
public import KCompactWindowOrder
public import KScalarRearranged

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def retimeWindow (q : ClockLevel) (t : ℝ) (T : CompactTree X) : CompactTree X :=
  T.retimeClocks (Function.update id q (kernelLevel t))

set_option maxHeartbeats 1000000 in

theorem hasDerivAt_scalarWindowTree_of_noAtom (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (a lower l q u : ClockLevel) (hal : a ≤ l) (hq : q ∈ Ioo l u)
    (T : CompactTree X) (hTo : Deletion.Ordered a T) (hTs : T.orderedForks)
    (hTw : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (hkx : keep x = true) (hky : keep y = true) (v : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (l:ℝ) (u:ℝ))
    (hηq : (nativeScalarWeights μ s).free {kernelLevel t} = 0) :
    HasDerivAt (fun r => maskedScalarTree β μ a keep (retimeWindow q r T) v)
      (β^2/2*CompactTree.run (nativeScalarWeights μ s) lower [x,y] (retimeWindow q t T)
        (retainedSplitTest (kernelLevel t) x y (fun U => maskedScalarTree β μ a keep U v))) t := by
  obtain ⟨S,n,B,hSW,hSo,hcut,hT,hBW,hBO,hUpper⟩ :=
    CompactTree.window_moving_frame a l q u hal hq T hTo hTs hTw
  let p := kernelLevel t
  have ht₀ : t ∈ Icc (0:ℝ) 1 := ⟨l.property.1.trans ht.1.le,ht.2.le.trans u.property.2⟩
  have hpt : (p:ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht₀)
  have hp : p ∈ Ioo l u := by change (l:ℝ) < p ∧ (p:ℝ) < u; rw [hpt]; exact ht
  have ha : t ∈ Ioo (S.cut a:ℝ) (u:ℝ) := ⟨(show (S.cut a:ℝ) ≤ l from hcut).trans_lt ht.1,ht.2⟩
  have hSp : S.excludesClock p := S.excludesClock_of_avoidsWindow (Ioo l u) p hp hSW
  have hB' (i : Fin n) : CompactTree.orderedForest p (.cons (B i) .nil) :=
    ⟨fun r cs h => hp.2.trans_le (hUpper i r cs h),(hBO i).2.1,trivial⟩
  have hBa (i : Fin n) : (B i).forksAfter p := CompactTree.forksAfter_of_orderedForest_child p (B i) (hB' i)
  have hFresh (z : X) (hz : z ∉ T.labels) (i : Fin n) : z ∉ (B i).labels := by
    intro hi
    apply hz
    rw [hT]
    exact S.mem_plug (indexedFork q B) ((mem_indexedForest_labels B z).mpr ⟨i,hi⟩)
  have hYs : S.omitsOutside y :=
    S.omitsOutside_of_notMem (indexedFork q B) y (fun h => hy (hT.symm ▸ h))
  have h0 : zeroOverlap ∉ ({p} : Set ClockLevel) := by
    intro h
    have he : zeroOverlap = p := h
    have hp0 : (p:ℝ) = 0 := congrArg Subtype.val he.symm
    exact (not_lt_of_ge l.property.1) (hp0 ▸ (show (l:ℝ) < p from hp.1))
  have hμp : (μ:Measure Paper.Overlap) {p} = 0 := by
    have h := nativeFree_restrict_eq μ s hs hμ (measurableSet_singleton p) h0
    have he := congrArg (fun ν : Measure Paper.Overlap => ν univ) h
    rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ] at he
    exact he.symm.trans hηq
  have hR (r : ℝ) : retimeWindow q r T = S.plug (indexedFork (kernelLevel r) B) := by
    let g := Function.update id q (kernelLevel r)
    have hg (p : ClockLevel) (hp : p ∉ Ioo l u) : g p = p := by
      have he : p ≠ q := fun h => hp (h ▸ hq)
      exact Function.update_of_ne he _ _
    change T.retimeClocks g = S.plug (indexedFork (kernelLevel r) B)
    rw [hT,S.retime_plug_of_avoidsWindow (Ioo l u) g hg hSW]
    change S.plug (.fork (g q) ((indexedForest B).retimeClocks g)) = _
    rw [show g q = kernelLevel r from Function.update_self q _ _,
      CompactForest.retime_of_window_empty (Ioo l u) g hg (indexedForest B) hBW]
    rfl
  have hd := hasDerivAt_maskedSpineFork β hβ μ s hs hμ keep a u lower S hSo ha p hpt hμp hSp B hUpper
    hBa hB' x y hxy (hFresh x hx) (hFresh y hy) hYs hkx hky v
  simp_rw [hR]
  exact hd

theorem hasDerivAt_scalarWindowTree (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (a lower l q u : ClockLevel) (hal : a ≤ l) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (hTo : Deletion.Ordered a T) (hTs : T.orderedForks)
    (hTw : T.windowForks (Ioo l u) = q ::ₘ 0)
    (x y : X) (hxy : x ≠ y) (hx : x ∉ T.labels) (hy : y ∉ T.labels)
    (hkx : keep x = true) (hky : keep y = true) (v : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
    HasDerivAt (fun r => maskedScalarTree β μ a keep (retimeWindow q r T) v)
      (β^2/2*CompactTree.run (nativeScalarWeights μ s) lower [x,y] (retimeWindow q t T)
        (retainedSplitTest (kernelLevel t) x y (fun U => maskedScalarTree β μ a keep U v))) t :=
  hasDerivAt_scalarWindowTree_of_noAtom β hβ μ s hs hμ keep a lower l q u hal hq
    T hTo hTs hTw x y hxy hx hy hkx hky v ht
    (measure_mono_null (singleton_subset_iff.mpr (by
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨l.property.1.trans ht.1.le,ht.2.le.trans u.property.2⟩
      change (l:ℝ)<(kernelLevel t:ℝ) ∧ (kernelLevel t:ℝ)<u
      rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht')]
      exact ht)) hGap)

end
end SKSharp.Scalar
