module
public import KCompactWindowSupport
public import KScalarWindowMovement
public import KCompactRunDerivative

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem measurable_windowClock (q : ClockLevel) :
    Measurable (Function.uncurry (fun t : ℝ => Function.update id q (kernelLevel t))) := by
  classical
  have hq : MeasurableSet {p : ℝ × ClockLevel | p.2 = q} :=
    measurableSet_eq_fun measurable_snd measurable_const
  let : DecidablePred (fun p : ℝ × ClockLevel => p.2 = q) := Classical.decPred _
  have hm : Measurable (fun p : ℝ × ClockLevel => if p.2 = q then kernelLevel p.1 else p.2) :=
    (((continuous_projIcc : Continuous kernelLevel).measurable.comp
      (measurable_fst : Measurable (fun p : ℝ × ClockLevel => p.1))).ite hq measurable_snd)
  convert hm using 1
  funext p
  change Function.update id q (kernelLevel p.1) p.2 = (if p.2 = q then kernelLevel p.1 else p.2)
  by_cases he : p.2 = q
  · simp [he]
  · simp [he]

set_option maxHeartbeats 1600000 in

theorem hasDerivAt_scalarWindowRun (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (outerLower innerLower l q u : ClockLevel) (hq : q ∈ Ioo l u)
    (hGap : (nativeScalarWeights μ s).free (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (xs : List X) (x y : X) (hxy : x ≠ y)
    (hx : x ∉ (↑xs : Multiset X) + T.labels) (hy : y ∉ (↑xs : Multiset X) + T.labels)
    (hkx : keep x = true) (hky : keep y = true) (v : ℝ)
    (W : CompactTree X → ℝ) (hW : TreeTestMeasurable (fun _ : Unit => W))
    {A : ℝ} (hA : 0 ≤ A) (hAb : ∀ U, ‖W U‖ ≤ A)
    {t : ℝ} (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
    HasDerivAt
      (fun r => T.run (nativeScalarWeights μ s) outerLower xs
        (fun U => W U * maskedScalarTree β μ 0 keep (retimeWindow q r U) v))
      (T.run (nativeScalarWeights μ s) outerLower xs (fun U =>
        W U * (β^2/2 * (retimeWindow q t U).run (nativeScalarWeights μ s) innerLower [x,y]
          (retainedSplitTest (kernelLevel t) x y (fun V => maskedScalarTree β μ 0 keep V v))))) t := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let J := Ioo l u
  let P := T.InsertionSupport J xs
  let S (U : CompactTree X) := maskedScalarTree β μ 0 keep U v
  let F (r : ℝ) (U : CompactTree X) := W U * S (retimeWindow q r U)
  let G (r : ℝ) := retainedSplitTest (kernelLevel r) x y S
  let D (r : ℝ) (U : CompactTree X) :=
    W U * (β^2/2 * (retimeWindow q r U).run w innerLower [x,y] (G r))
  let cut (H : ℝ → CompactTree X → ℝ) (r : ℝ) (U : CompactTree X) := if P U then H r U else 0
  let M := T.size+2*xs.length
  let K := compactRunEnvelope 3 1 [x,y].length M
  have hK : 0 ≤ K := compactRunEnvelope_nonneg (by norm_num) zero_le_one _ _
  have hSm : TreeTestMeasurable (fun _ : ℝ => S) := by
    intro sh
    exact ((maskedScalarTree_borel β μ 0 keep) sh).comp (measurable_const.prodMk measurable_snd)
  have hSb (U : CompactTree X) : ‖S U‖ ≤ 1 :=
    (scalarTreeValue_control β μ (selectTreeMarks keep U) 0).2 v
  have hWm : TreeTestMeasurable (fun _ : ℝ => W) := by
    intro sh
    exact (hW sh).comp ((measurable_const : Measurable (fun _ : ℝ × clocks sh => ())).prodMk measurable_snd)
  have hm (H : ℝ → CompactTree X → ℝ) (hH : TreeTestMeasurable H) :
      TreeTestMeasurable (fun r U => W U * H r U) := fun sh => (hWm sh).mul (hH sh)
  have hFm : TreeTestMeasurable F := hm _ (hSm.retime_family _ (measurable_windowClock q))
  have hGm : TreeTestMeasurable G :=
    hSm.retained_moving kernelLevel (continuous_projIcc : Continuous kernelLevel).measurable x y
  have hGb (r : ℝ) (U : CompactTree X) : ‖G r U‖ ≤ 1 := by
    unfold G retainedSplitTest
    split_ifs
    · exact hSb U
    · simp
  have hL := nativeScalarWeights_left_measurable μ s
  have hR := nativeScalarWeights_right_measurable μ s
  have hDm : TreeTestMeasurable D := by
    apply hm
    intro sh
    apply measurable_const.mul
    exact ((hGm.run_each w hL hR innerLower [x,y]).retime_family _ (measurable_windowClock q)) sh
  have hCut (H : ℝ → CompactTree X → ℝ) (hH : TreeTestMeasurable H) :
      TreeTestMeasurable (cut H) := hH.insertionCutoff J measurableSet_Ioo xs T q hTq
  have hFb (r : ℝ) (U : CompactTree X) : ‖cut F r U‖ ≤ A := by
    unfold cut
    split_ifs
    · unfold F
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_left (hSb _) (norm_nonneg _)).trans_eq (mul_one _)).trans (hAb _)
    · simpa only [norm_zero] using hA
  have hC : 0 ≤ A*(β^2/2)*K := mul_nonneg (mul_nonneg hA (by positivity)) hK
  have hDb (r : ℝ) (U : CompactTree X) : ‖cut D r U‖ ≤ A*(β^2/2)*K := by
    unfold cut
    split_ifs with hp
    · have hsz : (retimeWindow q r U).size ≤ M := by
        rw [retimeWindow,CompactTree.retimeClocks_size]
        exact hp.2.2.2
      have he := (retimeWindow q r U).run_bound w (nativeScalarWeights_bounded μ s hs)
        zero_le_one innerLower [x,y] (G r) (hGb r) M hsz
      have hb : ‖(retimeWindow q r U).run w innerLower [x,y] (G r)‖ ≤ K := by
        simpa only [K,show (1+1+1:ℝ) = 3 by norm_num] using he
      unfold D
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^2/2),←mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hAb _) (by positivity)) hb (norm_nonneg _)
        (mul_nonneg hA (by positivity))
    · simpa only [norm_zero] using hC
  have hd (r : ℝ) (hr : r ∈ Ioo (l:ℝ) (u:ℝ)) (U : CompactTree X) :
      HasDerivAt (fun a => cut F a U) (cut D r U) r := by
    by_cases hp : P U
    · have hx' : x ∉ U.labels := by rw [hp.2.2.1]; exact hx
      have hy' : y ∉ U.labels := by rw [hp.2.2.1]; exact hy
      have hd := hasDerivAt_scalarWindowTree β hβ μ s hs hμ keep 0 innerLower l q u bot_le hq hGap
        U (Deletion.from_strict hp.1) hp.1 (hp.2.1.trans hTq) x y hxy hx' hy' hkx hky v hr
      simpa only [cut,hp,ite_true,F,D,S,G] using hd.const_mul (W U)
    · simpa only [cut,hp,ite_false] using hasDerivAt_const r (0:ℝ)
  have he (H : ℝ → CompactTree X → ℝ) (r : ℝ) :
      T.run w outerLower xs (cut H r) = T.run w outerLower xs (H r) :=
    T.run_congr_support w J hGap outerLower xs hTo _ _ (fun U hU => ite_eq_left hU)
  have h := T.run_hasDerivAt w (nativeScalarWeights_bounded μ s hs) hA hC hL hR
    (cut F) (cut D) (hCut F hFm) (hCut D hDm) hFb hDb isOpen_Ioo ht hd outerLower xs
  simpa only [he,F,D,S,G] using h

end
end SKSharp.Scalar
