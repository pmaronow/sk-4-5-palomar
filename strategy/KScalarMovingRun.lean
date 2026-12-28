module
public import KScalarWindowRun
public import KCompactSupportTrim

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

theorem RetimesSignedWeights.ofNative_update (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) {q p : ClockLevel} (hq : 0 < q) (hp : 0 < p)
    (hGap : (parisiFreeMeasure μ s) (uIcc q p) = 0) :
    RetimesSignedWeights (SKSharp.Scalar.nativeScalarWeights μ s) (Function.update id q p) := by
  let h := RetimesSignedWeights.ofFree_update s (parisiFreeMeasure μ s) q p hGap
  refine ⟨h.fixed_free,h.order_from,h.order_into,?_,?_⟩
  · intro r
    by_cases hr : r=q
    · subst r
      rw [Function.update_self,SKSharp.Scalar.nativeScalarWeights_left_eq_ofFree μ s hs hμ p hp,
        SKSharp.Scalar.nativeScalarWeights_left_eq_ofFree μ s hs hμ q hq]
      simpa only [Function.update_self] using h.same_left q
    · rw [Function.update_of_ne hr,id_eq]
  · intro r
    rw [SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree μ s hs hμ,
      SKSharp.Scalar.nativeScalarWeights_right_eq_ofFree μ s hs hμ]
    exact h.same_right r

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

set_option maxHeartbeats 1000000 in

theorem hasDerivAt_scalarMovingRun_onTrim (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (outerLower innerLower l q u : ClockLevel) (hLower : outerLower ≠ q) (hq : q ∈ Ioo l u)
    (hGap : (parisiFreeMeasure μ s) (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (xs : List X) (x y : X) (hxy : x ≠ y)
    (hx : x ∉ (↑xs : Multiset X) + T.labels) (hy : y ∉ (↑xs : Multiset X) + T.labels)
    (hkx : keep x = true) (hky : keep y = true) (v : ℝ)
    (W : CompactTree X → ℝ) (hW : TreeTestMeasurable (fun _ : Unit => W))
    {A : ℝ} (hA : 0 ≤ A) (hAb : ∀ U, ‖W U‖ ≤ A)
    (watch : X → Prop) (hWatch : ∀ z∈xs, ¬watch z)
    (R : ℝ → CompactTree X → ℝ)
    (hFreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U →
      U.trimKeep watch=T.trimKeep watch → R r (retimeWindow q r U) = W U)
    {t : ℝ} (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
    HasDerivAt
      (fun r => (retimeWindow q r T).run (nativeScalarWeights μ s) outerLower xs
        (fun U => R r U * maskedScalarTree β μ 0 keep U v))
      ((retimeWindow q t T).run (nativeScalarWeights μ s) outerLower xs (fun U =>
        R t U * (β^2/2 * U.run (nativeScalarWeights μ s) innerLower [x,y]
          (retainedSplitTest (kernelLevel t) x y (fun V => maskedScalarTree β μ 0 keep V v))))) t := by
  let w := nativeScalarWeights μ s
  have hGap' : w.free (Ioo l u) = 0 := hGap
  have hq0 : (0:ClockLevel) < q := bot_le.trans_lt hq.1
  have hWarp (r : ℝ) (hr : r ∈ Ioo (l:ℝ) (u:ℝ)) :
      RetimesSignedWeights w (Function.update id q (kernelLevel r)) := by
    have pR : r ∈ Icc (0:ℝ) 1 := ⟨l.property.1.trans hr.1.le,hr.2.le.trans u.property.2⟩
    have hpr : (kernelLevel r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem zero_le_one pR)
    have hp : kernelLevel r ∈ Ioo l u := by
      change (l:ℝ) < (kernelLevel r : ℝ) ∧ (kernelLevel r : ℝ) < (u:ℝ)
      rwa [hpr]
    have hsmall : uIcc q (kernelLevel r) ⊆ Ioo l u := by
      intro z hz
      exact ⟨(lt_min hq.1 hp.1).trans_le hz.1,hz.2.trans_lt (max_lt hq.2 hp.2)⟩
    exact RetimesSignedWeights.ofNative_update μ s hs hμ hq0
      (bot_le.trans_lt hp.1) (measure_mono_null hsmall hGap)
  have he (r : ℝ) (hr : r ∈ Ioo (l:ℝ) (u:ℝ)) (f : CompactTree X → ℝ) :
      (retimeWindow q r T).run w outerLower xs f =
        T.run w outerLower xs (fun U => f (retimeWindow q r U)) := by
    have he := (hWarp r hr).run outerLower xs T f
    simpa only [Function.update_of_ne hLower,id_eq,retimeWindow] using he.symm
  have hF (r : ℝ) (hr : r ∈ Ioo (l:ℝ) (u:ℝ))
      (f : CompactTree X → ℝ) :
      (retimeWindow q r T).run w outerLower xs (fun U => R r U * f U) =
        T.run w outerLower xs (fun U => W U * f (retimeWindow q r U)) := by
    rw [he r hr]
    exact T.run_congr_support_trim w (Ioo l u) hGap' outerLower xs hTo watch hWatch _ _ (fun U hU hT => by
      rw [hFreeze r hr U hU hT])
  have hd := hasDerivAt_scalarWindowRun β hβ μ s hs hμ keep outerLower innerLower l q u hq hGap'
    T hTo hTq xs x y hxy hx hy hkx hky v W hW hA hAb ht
  rw [hF t ht]
  apply hd.congr_of_eventuallyEq
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (fun r hr =>
    (hF r hr (fun U => maskedScalarTree β μ 0 keep U v)))

set_option maxHeartbeats 1000000 in

theorem hasDerivAt_scalarMovingRun (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (outerLower innerLower l q u : ClockLevel) (hLower : outerLower ≠ q) (hq : q ∈ Ioo l u)
    (hGap : (parisiFreeMeasure μ s) (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (xs : List X) (x y : X) (hxy : x ≠ y)
    (hx : x ∉ (↑xs : Multiset X) + T.labels) (hy : y ∉ (↑xs : Multiset X) + T.labels)
    (hkx : keep x = true) (hky : keep y = true) (v : ℝ)
    (W : CompactTree X → ℝ) (hW : TreeTestMeasurable (fun _ : Unit => W))
    {A : ℝ} (hA : 0 ≤ A) (hAb : ∀ U, ‖W U‖ ≤ A)
    (R : ℝ → CompactTree X → ℝ)
    (hFreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U →
      R r (retimeWindow q r U) = W U)
    {t : ℝ} (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
    HasDerivAt
      (fun r => (retimeWindow q r T).run (nativeScalarWeights μ s) outerLower xs
        (fun U => R r U * maskedScalarTree β μ 0 keep U v))
      ((retimeWindow q t T).run (nativeScalarWeights μ s) outerLower xs (fun U =>
        R t U * (β^2/2 * U.run (nativeScalarWeights μ s) innerLower [x,y]
          (retainedSplitTest (kernelLevel t) x y (fun V => maskedScalarTree β μ 0 keep V v))))) t := by
  exact hasDerivAt_scalarMovingRun_onTrim β hβ μ s hs hμ keep outerLower innerLower l q u hLower hq hGap
    T hTo hTq xs x y hxy hx hy hkx hky v W hW hA hAb (fun _ => False) (by simp) R
    (fun r hr U hU _ => hFreeze r hr U hU) ht

theorem retimeWindow_test_eq_of_trim (q : ClockLevel) (r : ℝ) (U : CompactTree X)
    (observe : X → Prop) (W : CompactTree X → ℝ)
    (hW : ∀ {U V : CompactTree X}, U.trimKeep observe = V.trimKeep observe → W U = W V)
    (hAbsent : ∀ V, U.trimKeep observe = some V → q ∉ V.forkNodes) :
    W (retimeWindow q r U) = W U := by
  apply hW
  cases h : U.trimKeep observe with
  | none => rw [retimeWindow,CompactTree.retime_trim,h,Option.map_none]
  | some V =>
    exact CompactTree.trim_retime_update_of_absent q (kernelLevel r) observe U V h (hAbsent V h)

end
end SKSharp.Scalar
