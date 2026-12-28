module
public import KScalarMovingMoments
public import KCompactRunLinearSized

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

set_option maxHeartbeats 2300000 in

theorem hasDerivAt_movingCovariance_onTrim (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (a b l q u : ClockLevel) (hLower : a≠q) (hq : q ∈ Ioo l u)
    (hGap : (parisiFreeMeasure μ s) (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (xs : List X) (hNd : ((↑xs : Multiset X)+T.labels).Nodup) (x y : X) (hxy : x≠y)
    (hx : x∉(↑xs : Multiset X)+T.labels) (hy : y∉(↑xs : Multiset X)+T.labels)
    (kA kB : X → Bool) (hxA : kA x=false) (hyA : kA y=false) (hxB : kB x=false) (hyB : kB y=false)
    (watch : X → Prop) (hWatch : ∀ z∈xs, ¬watch z)
    (R : ℝ → CompactTree X → ℝ) (hRm : ∀ r, TreeTestMeasurable (fun _ : Unit => R r))
    {C : ℝ} (hC : 0 ≤ C) (hRbound : ∀ r U, ‖R r U‖ ≤ C)
    (hRfreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U →
      U.trimKeep watch=T.trimKeep watch → R r (retimeWindow q r U) = R q U)
    (hBfreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U → U.trimKeep watch=T.trimKeep watch → R q U ≠ 0 →
      scalarSelected β μ kB (retimeWindow q r U) = scalarSelected β μ kB U) :
    HasDerivAt (fun r => (retimeWindow q r T).run (nativeScalarWeights μ s) a xs
      (fun U => R r U*scalarCovariance β μ kA kB U))
      (T.run (nativeScalarWeights μ s) a xs (fun U => R q U * (β^2/2*
        U.run (nativeScalarWeights μ s) b [x,y]
          (retainedSplitTest q x y (scalarThreeConnected β μ kA kB (keepPair x y)))))) (q:ℝ) := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let m := scalarSelected (X := X) β μ
  let kC := keepPair x y
  let kAB (z : X) := kA z || kB z
  let kAC (z : X) := kA z || kC z
  let kBC (z : X) := kB z || kC z
  let kABC (z : X) := kAB z || kC z
  let response (k : X → Bool) (U : CompactTree X) := U.run w b [x,y] (retainedSplitTest q x y (m k))
  let N := T.size+2*xs.length
  let E := compactRunEnvelope 3 1 [x,y].length N
  let D₁ (U : CompactTree X) := R q U * (β^2/2*response kABC U)
  let D₂ (U : CompactTree X) := R q U*m kB U * (β^2/2*response kAC U)
  let W (r : ℝ) (U : CompactTree X) := R r U*m kB U
  have hw := nativeScalarWeights_bounded μ s hs
  have hL := nativeScalarWeights_left_measurable μ s
  have hR := nativeScalarWeights_right_measurable μ s
  have hMm (k : X → Bool) := scalarSelected_measurable β μ k
  have hMb (k : X → Bool) (U : CompactTree X) : ‖m k U‖ ≤ 1 := scalarSelected_bound β μ k U
  have hWm (r : ℝ) : TreeTestMeasurable (fun _ : Unit => W r) :=
    fun S => (hRm r S).mul (hMm kB S)
  have hWb (r : ℝ) (U : CompactTree X) : ‖W r U‖ ≤ C := by
    change ‖R r U*m kB U‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hMb _ _)).trans (hRbound r U)
  have hWf (r : ℝ) (hr : r ∈ Ioo (l:ℝ) (u:ℝ)) (U : CompactTree X)
      (hU : T.InsertionSupport (Ioo l u) xs U) (hTr : U.trimKeep watch=T.trimKeep watch) : W r (retimeWindow q r U)=W q U := by
    unfold W
    rw [hRfreeze r hr U hU hTr]
    by_cases h : R q U=0
    · rw [h,zero_mul,zero_mul]
    · exact congrArg (fun z : ℝ => R q U*z) (hBfreeze r hr U hU hTr h)
  have hKx : kC x = true := (keepPair_iff x y x).mpr (Finset.mem_insert_self ..)
  have hKy : kC y = true := (keepPair_iff x y y).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha := hasDerivAt_scalarMovingRun_onTrim β hβ μ s hs hμ kABC a b l q u hLower hq hGap
    T hTo hTq xs x y hxy hx hy (by simp [kABC,hKx]) (by simp [kABC,hKy]) 0
    (R q) (hRm q) hC (hRbound q) watch hWatch R hRfreeze (t := (q:ℝ)) hq
  have hb := hasDerivAt_scalarMovingRun_onTrim β hβ μ s hs hμ kAC a b l q u hLower hq hGap
    T hTo hTq xs x y hxy hx hy (by simp [kAC,hKx]) (by simp [kAC,hKy]) 0
    (W q) (hWm q) hC (hWb q) watch hWatch W hWf (t := (q:ℝ)) hq
  have he (r : ℝ) :
      (retimeWindow q r T).run w a xs (fun U => R r U*scalarCovariance β μ kA kB U) =
        (retimeWindow q r T).run w a xs (fun U => R r U*m kABC U) -
        (retimeWindow q r T).run w a xs (fun U => W r U*m kAC U) := by
    let T' := retimeWindow q r T
    let f (U : CompactTree X) := R r U*m kABC U
    let g (U : CompactTree X) := W r U*m kAC U
    have hLabels : T'.labels = T.labels := CompactTree.retime_labels _ _
    change T'.run w a xs (fun U => R r U*scalarCovariance β μ kA kB U) =
      T'.run w a xs f-T'.run w a xs g
    rw [← T'.run_static_sub w (B := C) hw hC hL hR a xs f g
      (fun S => (hRm r S).mul (hMm kABC S)) (fun S => (hWm r S).mul (hMm kAC S))]
    · apply T'.run_labels
      intro U hU
      rw [hLabels] at hU
      have hx' : x∉U.labels := hU.symm ▸ hx
      have hy' : y∉U.labels := hU.symm ▸ hy
      unfold f g W
      have hE₁ : m kABC U=m kAB U := scalarSelected_or_fresh β μ kAB U x y hx' hy'
      have hE₂ : m kAC U=m kA U := scalarSelected_or_fresh β μ kA U x y hx' hy'
      rw [hE₁,hE₂]
      change R r U*(m kAB U-m kA U*m kB U) = _
      ring
    · intro U
      change ‖R r U*m kABC U‖ ≤ C
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hMb _ _)).trans (hRbound r U)
    · intro U
      change ‖W r U*m kAC U‖ ≤ C
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hMb _ _)).trans (hWb r U)
  have hresponsem (k : X → Bool) : TreeTestMeasurable (fun _ : Unit => response k) :=
    (retainedSplitTest_treeMeasurable (hMm k) q x y).run_each w hL hR b [x,y]
  have hresponseb (k : X → Bool) (U : CompactTree X) (hU : U.size≤N) : ‖response k U‖ ≤ E := by
    have hg (V : CompactTree X) : ‖retainedSplitTest q x y (m k) V‖ ≤ 1 := by
      unfold retainedSplitTest
      split_ifs
      · exact hMb k V
      · simp
    have h := U.run_bound w hw zero_le_one b [x,y] (retainedSplitTest q x y (m k)) hg N hU
    simpa only [response,E,show (1+1+1:ℝ)=3 by norm_num] using h
  have hE : 0 ≤ E := compactRunEnvelope_nonneg (by norm_num) zero_le_one _ _
  have hCE : 0 ≤ C*(β^2/2)*E := by positivity
  have hb' (Z : CompactTree X → ℝ) (hZ : ∀ U, ‖Z U‖ ≤ C)
      (k : X → Bool) (U : CompactTree X) (hU : U.size ≤ N) :
      ‖Z U*(β^2/2*response k U)‖ ≤ C*(β^2/2)*E := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^2/2),←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hZ U) (by positivity)) (hresponseb k U hU)
      (norm_nonneg _) (by positivity)
  have hd := ha.sub hb
  simp only [kernelLevel_coe,retimeWindow_self] at hd
  change HasDerivAt (fun r => (retimeWindow q r T).run w a xs (fun U => R r U*m kABC U) -
    (retimeWindow q r T).run w a xs (fun U => W r U*m kAC U)) (T.run w a xs D₁-T.run w a xs D₂) (q:ℝ) at hd
  rw [← funext he] at hd
  rw [← T.run_static_sub_size w hw hCE hCE hL hR a xs D₁ D₂
    (fun S => (hRm q S).mul (measurable_const.mul (hresponsem kABC S)))
    (fun S => (hWm q S).mul (measurable_const.mul (hresponsem kAC S)))
    (fun U h => hb' (R q) (hRbound q) kABC U h)
    (fun U h => hb' (W q) (hWb q) kAC U h)] at hd
  have hTarget : T.run w a xs (fun U => D₁ U-D₂ U) =
      T.run w a xs (fun U => R q U*(β^2/2*U.run w b [x,y]
        (retainedSplitTest q x y (scalarThreeConnected β μ kA kB kC)))) := by
    apply T.run_congr_support_trim w (Ioo l u) hGap a xs hTo watch hWatch
    intro U hU hTr
    by_cases hz : R q U=0
    · simp only [D₁,D₂,hz,zero_mul,sub_zero]
    · have hx' : x∉U.labels := hU.2.2.1.symm ▸ hx
      have hy' : y∉U.labels := hU.2.2.1.symm ▸ hy
      have hn : U.labels.Nodup := hU.2.2.1.symm ▸ hNd
      have hW : U.windowForks (Ioo l u) = q ::ₘ 0 := hU.2.1.trans hTq
      have hK := scalarThreeConnected_gate β hβ μ s hs hμ b l q u hq hGap U hU.1 hn hW
        x y hxy hx' hy' kA kB hxA hyA hxB hyB
      have h0 : response kBC U = 0 :=
        scalarWindow_gate_zero_of_frozen β hβ μ s hs hμ kB b l q u hq hGap U hU.1 hW
          x y hxy hx' hy' (fun r hr => hBfreeze r hr U hU hTr hz)
      change U.run w b [x,y] (retainedSplitTest q x y (scalarThreeConnected β μ kA kB kC)) =
        response kABC U-m kA U*response kBC U-m kB U*response kAC U at hK
      rw [hK,h0,mul_zero,sub_zero]
      unfold D₁ D₂
      ring
  rwa [hTarget] at hd

set_option maxHeartbeats 2300000 in

theorem hasDerivAt_movingCovariance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s)
    (a b l q u : ClockLevel) (hLower : a≠q) (hq : q ∈ Ioo l u)
    (hGap : (parisiFreeMeasure μ s) (Ioo l u) = 0)
    (T : CompactTree X) (hTo : T.orderedForks) (hTq : T.windowForks (Ioo l u) = q ::ₘ 0)
    (xs : List X) (hNd : ((↑xs : Multiset X)+T.labels).Nodup) (x y : X) (hxy : x≠y)
    (hx : x∉(↑xs : Multiset X)+T.labels) (hy : y∉(↑xs : Multiset X)+T.labels)
    (kA kB : X → Bool) (hxA : kA x=false) (hyA : kA y=false) (hxB : kB x=false) (hyB : kB y=false)
    (R : ℝ → CompactTree X → ℝ) (hRm : ∀ r, TreeTestMeasurable (fun _ : Unit => R r))
    {C : ℝ} (hC : 0 ≤ C) (hRbound : ∀ r U, ‖R r U‖ ≤ C)
    (hRfreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U →
      R r (retimeWindow q r U) = R q U)
    (hBfreeze : ∀ r ∈ Ioo (l:ℝ) (u:ℝ), ∀ U, T.InsertionSupport (Ioo l u) xs U → R q U ≠ 0 →
      scalarSelected β μ kB (retimeWindow q r U) = scalarSelected β μ kB U) :
    HasDerivAt (fun r => (retimeWindow q r T).run (nativeScalarWeights μ s) a xs
      (fun U => R r U*scalarCovariance β μ kA kB U))
      (T.run (nativeScalarWeights μ s) a xs (fun U => R q U * (β^2/2*
        U.run (nativeScalarWeights μ s) b [x,y]
          (retainedSplitTest q x y (scalarThreeConnected β μ kA kB (keepPair x y)))))) (q:ℝ) := by
  exact hasDerivAt_movingCovariance_onTrim β hβ μ s hs hμ a b l q u hLower hq hGap T hTo hTq xs hNd
    x y hxy hx hy kA kB hxA hyA hxB hyB (fun _ => False) (by simp) R hRm hC hRbound
    (fun r hr U hU _ => hRfreeze r hr U hU) (fun r hr U hU _ => hBfreeze r hr U hU)

end
end SKSharp.Scalar
