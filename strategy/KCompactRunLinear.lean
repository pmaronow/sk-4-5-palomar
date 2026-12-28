module
public import KCompactWindowSupport
public import KScalarSpineFubini

@[expose] public section

open MeasureTheory Set SKSharp.Heat.CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem TreeTestMeasurable.static {f : CompactTree X → ℝ}
    (hf : TreeTestMeasurable (fun _ : Unit => f)) (S : CompactShape X) :
    Measurable (fun r : clocks S => f (realize S r)) :=
  (hf S).comp ((measurable_const : Measurable (fun _ : clocks S => ())).prodMk measurable_id)

theorem CompactTree.run_static_sub (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m A B : ℝ} (hw : w.Bounded b m) (hA : 0 ≤ A)
    (hL : Measurable w.left) (hR : Measurable w.right) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f g : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    (hg : TreeTestMeasurable (fun _ : Unit => g)) (hfB : ∀ U, ‖f U‖ ≤ A) (hgB : ∀ U, ‖g U‖ ≤ B) :
    T.run w a xs (fun U => f U-g U) = T.run w a xs f - T.run w a xs g := by
  let F (p : Bool) (U : CompactTree X) := if p then f U else (-1)*g U
  have hF : TreeTestMeasurable F := by
    intro S
    exact Measurable.ite (measurable_fst (measurableSet_singleton true))
      ((hf.static S).comp measurable_snd) (measurable_const.mul ((hg.static S).comp measurable_snd))
  have hFB (p : Bool) (U : CompactTree X) : ‖F p U‖ ≤ max A B := by
    cases p
    · simpa [F] using (hgB U).trans (le_max_right A B)
    · exact (hfB U).trans (le_max_left A B)
  have h := T.run_integral_bounded Measure.count w hw (hA.trans (le_max_left _ B)) hL hR a xs F hF hFB
  simp only [integral_count,Fintype.sum_bool,F,↓reduceIte,Bool.false_eq_true,CompactTree.run_mulConst] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

theorem CompactTree.run_congr_ignoredTrim (w : CompactWeights) (a : ClockLevel)
    (xs : List X) (T : CompactTree X) (ho : T.orderedForks)
    (keep : X → Prop) (hkeep : ∀ x ∈ xs, ¬keep x) (f g : CompactTree X → ℝ)
    (he : ∀ U, U.orderedForks → U.trimKeep keep = T.trimKeep keep → f U = g U) :
    T.run w a xs f = T.run w a xs g := by
  induction xs generalizing T with
  | nil => exact he T ho rfl
  | cons x xs ih =>
    rw [CompactTree.run,CompactTree.run]
    exact Sites.choice_keep w (hkeep x (List.mem_cons_self ..)) a T ho _ _ (fun U hU _ hEq =>
      ih U hU (fun y hy => hkeep y (List.mem_cons_of_mem _ hy)) (fun V hV hVt => he V hV (hVt.trans hEq)))

end
end SKSharp.Heat
