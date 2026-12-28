module
public import KCompactTwigIntegrate

@[expose] public section

open MeasureTheory Set Filter SKSharp.Heat CompactShape

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E]

mutual
  theorem CompactTree.choose_congr_on_size (w : CompactWeights) (x : X) (lower : ClockLevel)
      (T : CompactTree X) (f g : CompactTree X → ℝ) (h : ∀ U, U.size ≤ T.size+2 → f U = g U) :
      T.choose w x lower f = T.choose w x lower g := by
    cases T with
    | leaf A =>
      rw [CompactTree.choose,CompactTree.choose,h _ (by simp [CompactTree.size])]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact h _ (by norm_num [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size])
    | fork q cs =>
      have hc : CompactTree.chooseChildren w x q cs (fun ds => f (.fork q ds)) =
          CompactTree.chooseChildren w x q cs (fun ds => g (.fork q ds)) := by
        apply CompactForest.choose_congr_on_size
        intro ds hd
        exact h _ (by simp only [CompactTree.size]; omega)
      rw [CompactTree.choose,CompactTree.choose,hc,h _ (by
        simp only [CompactTree.size,CompactForest.size,CompactTree.twig]; omega)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r _
      exact h _ (by simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]; omega)
  termination_by structural T

  theorem CompactForest.choose_congr_on_size (w : CompactWeights) (x : X) (lower : ClockLevel)
      (cs : CompactForest X) (f g : CompactForest X → ℝ) (h : ∀ ds, ds.size ≤ cs.size+2 → f ds = g ds) :
      CompactTree.chooseChildren w x lower cs f = CompactTree.chooseChildren w x lower cs g := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      rw [CompactTree.chooseChildren,CompactTree.chooseChildren]
      congr 1
      · apply T.choose_congr_on_size w x lower
        intro U hu
        exact h _ (by simp only [CompactForest.size]; omega)
      · apply ts.choose_congr_on_size w x lower
        intro ds hd
        exact h _ (by simp only [CompactForest.size]; omega)
  termination_by structural cs
end

def compactRunEnvelope (K C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => C
  | k+1, m => K*(m:ℝ)^2*compactRunEnvelope K C k (m+2)

theorem compactRunEnvelope_nonneg {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) :
    ∀ k m, 0 ≤ compactRunEnvelope K C k m
  | 0, _ => hC
  | k+1, m => mul_nonneg (mul_nonneg hK (sq_nonneg _)) (compactRunEnvelope_nonneg hK hC k (m+2))

theorem CompactTree.run_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
    (hw : w.Bounded b m) (hC : 0 ≤ C) (lower : ClockLevel) (xs : List X) (T : CompactTree X)
    (f : CompactTree X → ℝ) (hf : ∀ U, ‖f U‖ ≤ C) (k : ℕ) (hk : T.size ≤ k) :
    ‖T.run w lower xs f‖ ≤ compactRunEnvelope (1+b+m) C xs.length k := by
  have hK : 0 ≤ 1+b+m := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
  induction xs generalizing T k with
  | nil => exact hf T
  | cons x xs ih =>
    let A := compactRunEnvelope (1+b+m) C xs.length (k+2)
    have hA : 0 ≤ A := compactRunEnvelope_nonneg hK hC _ _
    change ‖T.choose w x lower (fun U => U.run w lower xs f)‖ ≤ (1+b+m)*(k:ℝ)^2*A
    refine (T.choose_bound w hw hA x lower _ (fun U hu => ih U (k+2) (by omega))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) T.size) (Nat.cast_le.mpr hk) 2) hK) hA

theorem TreeTestMeasurable.run_each {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (lower : ClockLevel) (xs : List X) : TreeTestMeasurable (fun e T => T.run w lower xs (F e)) := by
  induction xs with
  | nil => exact hF
  | cons x xs ih => exact ih.choose_each w hL hR x lower

theorem CompactTree.run_integral_bounded (ν : Measure E) [IsFiniteMeasure ν]
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m) (hC : 0 ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right) (lower : ClockLevel)
    (xs : List X) (T : CompactTree X) (F : E → CompactTree X → ℝ)
    (hF : TreeTestMeasurable F) (hB : ∀ e U, ‖F e U‖ ≤ C) :
    T.run w lower xs (fun U => ∫ e, F e U ∂ν) = ∫ e, T.run w lower xs (F e) ∂ν := by
  have hK : 0 ≤ 1+b+m := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    let M := T.size+2
    let A := compactRunEnvelope (1+b+m) C xs.length M
    let G (e : E) (U : CompactTree X) := if U.size ≤ M then U.run w lower xs (F e) else 0
    have hA : 0 ≤ A := compactRunEnvelope_nonneg hK hC _ _
    have hEach := hF.run_each w hL hR lower xs
    have hG : TreeTestMeasurable G := by
      intro U
      by_cases h : U.size ≤ M
      · simpa only [G,size_realize,h,ite_true] using hEach U
      · simp only [G,size_realize,h,ite_false]
        exact measurable_const
    have hbG (e : E) (U : CompactTree X) : ‖G e U‖ ≤ A := by
      unfold G
      split_ifs with h
      · exact U.run_bound w hw hC lower xs (F e) (hB e) M h
      · simp only [norm_zero]
        exact hA
    simp only [CompactTree.run]
    rw [T.choose_congr_on_size w x lower _ (fun U => ∫ e, G e U ∂ν) (fun U hu => by
      rw [ih U]
      simp only [G,show U.size ≤ M from hu,ite_true]),
      CompactTree.choose_integral ν w hw hA hL hR x lower T G hG hbG]
    apply integral_congr_ae
    exact .of_forall fun e => T.choose_congr_on_size w x lower _ _ (fun U hu => by
      simp only [G,show U.size ≤ M from hu,ite_true])

end
end SKSharp.Heat
