module
public import KRetainedDoubleLocal

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.run_congr_on_size (w : CompactWeights) (lower : ClockLevel)
    (xs : List X) (T : CompactTree X) (f g : CompactTree X → ℝ)
    (h : ∀ U, U.size ≤ T.size+2*xs.length → f U = g U) :
    T.run w lower xs f = T.run w lower xs g := by
  induction xs generalizing T with
  | nil => exact h T (by simp)
  | cons x xs ih =>
    rw [CompactTree.run,CompactTree.run]
    apply T.choose_congr_on_size w x lower
    intro U hU
    apply ih U
    intro V hV
    exact h V (by simp only [List.length_cons]; omega)

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X E : Type} [MeasurableSpace E]

private theorem retainedSplit_integral (ν : Measure E) (q : ClockLevel) (x y : X)
    (F : E → CompactTree X → ℝ) (T : CompactTree X) :
    retainedSplitTest q x y (fun U => ∫ e, F e U ∂ν) T =
      ∫ e, retainedSplitTest q x y (F e) T ∂ν := by
  unfold retainedSplitTest
  split_ifs <;> simp

private theorem norm_retainedSplit_le (q : ClockLevel) (x y : X) (f : CompactTree X → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ T, ‖f T‖ ≤ B) (T : CompactTree X) : ‖retainedSplitTest q x y f T‖ ≤ B := by
  unfold retainedSplitTest
  split_ifs
  · exact hb T
  · simpa only [norm_zero] using hB

set_option maxHeartbeats 900000 in

theorem retainedDoubleRun_integral (ν : Measure E) [IsFiniteMeasure ν] (w : CompactWeights)
    [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (lower q : ClockLevel) (o p x y z t : X)
    (F : E → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (hFb : ∀ e T, ‖F e T‖ ≤ C) :
    retainedDoubleRun w lower q o p x y z t (fun U => ∫ e, F e U ∂ν) =
      ∫ e, retainedDoubleRun w lower q o p x y z t (F e) ∂ν := by
  let T := scalarPairTree o p q
  let M := T.size+2*[x,y].length
  let A := compactRunEnvelope (1+b+m) C [z,t].length M
  let F₁ (e : E) := retainedSplitTest q z t (F e)
  let F₂ (e : E) (U : CompactTree X) := CompactTree.run w lower [z,t] U (F₁ e)
  let G (e : E) (U : CompactTree X) := if U.size ≤ M then F₂ e U else 0
  have hA : 0 ≤ A := compactRunEnvelope_nonneg (by linarith only [hw.b_nonneg,hw.m_nonneg]) hC _ _
  have h₁ : TreeTestMeasurable F₁ := retainedSplitTest_treeMeasurable hF q z t
  have h₁b (e : E) (U : CompactTree X) : ‖F₁ e U‖ ≤ C := norm_retainedSplit_le q z t (F e) hC (hFb e) U
  have h₂ : TreeTestMeasurable F₂ := h₁.run_each w hL hR lower [z,t]
  have hG : TreeTestMeasurable G := by
    intro S
    by_cases h : S.size ≤ M
    · simpa only [G,size_realize,h,ite_true] using h₂ S
    · simp only [G,size_realize,h,ite_false]
      exact measurable_const
  have hGb (e : E) (U : CompactTree X) : ‖G e U‖ ≤ A := by
    unfold G
    split_ifs with h
    · exact U.run_bound w hw hC lower [z,t] (F₁ e) (h₁b e) M h
    · simpa only [norm_zero] using hA
  have hG' : TreeTestMeasurable (fun e => retainedSplitTest q x y (G e)) := retainedSplitTest_treeMeasurable hG q x y
  have hG'b (e : E) (U : CompactTree X) : ‖retainedSplitTest q x y (G e) U‖ ≤ A :=
    norm_retainedSplit_le q x y (G e) hA (hGb e) U
  have hInner (U : CompactTree X) :
      CompactTree.run w lower [z,t] U (retainedSplitTest q z t (fun U => ∫ e,F e U ∂ν)) =
        ∫ e,F₂ e U ∂ν := by
    rw [funext (retainedSplit_integral ν q z t F)]
    exact U.run_integral_bounded ν w hw hC hL hR lower [z,t] F₁ h₁ h₁b
  unfold retainedDoubleRun
  change CompactTree.run w lower [x,y] T _ = _
  rw [T.run_congr_on_size w lower [x,y] _ (fun U => ∫ e,retainedSplitTest q x y (G e) U ∂ν) (fun U hU => by
    have hInt : (∫ e,F₂ e U ∂ν) = ∫ e,G e U ∂ν := by simp only [G,show U.size ≤ M from hU,ite_true]
    rw [funext hInner,←retainedSplit_integral ν q x y G U]
    unfold retainedSplitTest
    dsimp only
    rw [hInt]),
    T.run_integral_bounded ν w hw hA hL hR lower [x,y] _ hG' hG'b]
  apply integral_congr_ae
  exact .of_forall fun e => T.run_congr_on_size w lower [x,y] _ _ (fun U hU => by
    change retainedSplitTest q x y (G e) U = retainedSplitTest q x y (F₂ e) U
    unfold retainedSplitTest
    simp only [G,show U.size ≤ M from hU,ite_true])

end
end SKSharp.Scalar
