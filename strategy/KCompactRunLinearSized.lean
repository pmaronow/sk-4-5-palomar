module
public import KCompactRunLinear

@[expose] public section

open MeasureTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.run_append (w : CompactWeights) (a : ClockLevel)
    (xs ys : List X) (T : CompactTree X) (f : CompactTree X → ℝ) :
    T.run w a (xs++ys) f = T.run w a xs (fun U => U.run w a ys f) := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,CompactTree.run,ih]

theorem TreeTestMeasurable.sizeCut {E : Type} [MeasurableSpace E] {F : E → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) (M : ℕ) :
    TreeTestMeasurable (fun r U => if U.size ≤ M then F r U else 0) := by
  intro S
  by_cases h : S.size ≤ M
  · simpa only [CompactShape.size_realize,h,ite_true] using hF S
  · simp only [CompactShape.size_realize,h,ite_false]
    exact measurable_const

theorem CompactTree.run_static_sub_size (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m A B : ℝ} (hw : w.Bounded b m) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : Measurable w.left) (hR : Measurable w.right) (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f g : CompactTree X → ℝ) (hf : TreeTestMeasurable (fun _ : Unit => f))
    (hg : TreeTestMeasurable (fun _ : Unit => g))
    (hfB : ∀ U, U.size ≤ T.size+2*xs.length → ‖f U‖ ≤ A)
    (hgB : ∀ U, U.size ≤ T.size+2*xs.length → ‖g U‖ ≤ B) :
    T.run w a xs (fun U => f U-g U) = T.run w a xs f - T.run w a xs g := by
  let M := T.size+2*xs.length
  let f₀ (U : CompactTree X) := if U.size ≤ M then f U else 0
  let g₀ (U : CompactTree X) := if U.size ≤ M then g U else 0
  have he₁ : T.run w a xs f₀ = T.run w a xs f :=
    T.run_congr_on_size w a xs _ _ (fun U hU => ite_eq_left hU)
  have he₂ : T.run w a xs g₀ = T.run w a xs g :=
    T.run_congr_on_size w a xs _ _ (fun U hU => ite_eq_left hU)
  have he : T.run w a xs (fun U => f₀ U-g₀ U) = T.run w a xs (fun U => f U-g U) :=
    T.run_congr_on_size w a xs _ _ (fun U hU => by simp only [f₀,g₀,show U.size ≤ M from hU,ite_true])
  rw [←he,←he₁,←he₂]
  refine T.run_static_sub w (B := B) hw hA hL hR a xs _ _ (hf.sizeCut M) (hg.sizeCut M) (fun U => ?_) (fun U => ?_)
  · unfold f₀
    split_ifs with h
    · exact hfB U h
    · simpa only [norm_zero] using hA
  · unfold g₀
    split_ifs with h
    · exact hgB U h
    · simpa only [norm_zero] using hB

end
end SKSharp.Heat
