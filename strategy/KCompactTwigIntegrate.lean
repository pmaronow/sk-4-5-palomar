module
public import KCompactIntegrate

@[expose] public section

open MeasureTheory Set Filter Multiset SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem TreeTestMeasurable.choose_each {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (w : CompactWeights) [SFinite w.free] (hL : Measurable w.left) (hR : Measurable w.right)
    (x : X) (q : ClockLevel) :
    TreeTestMeasurable (fun e T => T.choose w x q (F e)) := by
  intro T
  have h : Measurable (fun p : E×clocks T => (p.1,(q,p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact (choose_measurable w hL hR x T hF).comp h

theorem CompactTree.chooseTwig_congr (w : CompactWeights) (q : ClockLevel) (x o : X)
    (f g : CompactTree X → ℝ) (h₀ : f (.leaf (x ::ₘ o ::ₘ 0)) = g (.leaf (x ::ₘ o ::ₘ 0)))
    (h₁ : ∀ r ∈ Ioc q 1, f (CompactTree.branchAt r x (.twig o)) = g (CompactTree.branchAt r x (.twig o))) :
    CompactTree.choose w x q (.twig o) f = CompactTree.choose w x q (.twig o) g := by
  rw [show CompactTree.twig o = .leaf (o ::ₘ 0) from rfl,CompactTree.choose,CompactTree.choose,h₀]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc h₁

theorem CompactTree.runTwoTwig_congr_on_labels (w : CompactWeights) (q : ClockLevel) (o x y : X)
    (f g : CompactTree X → ℝ) (h : ∀ T, T.labels = y ::ₘ x ::ₘ o ::ₘ 0 → f T = g T) :
    CompactTree.run w q [x,y] (.twig o) f = CompactTree.run w q [x,y] (.twig o) g := by
  simp only [CompactTree.run]
  apply CompactTree.choose_congr_on_labels
  intro T hT
  apply CompactTree.choose_congr_on_labels
  intro U hU
  apply h
  simp only [hU,hT,CompactTree.twig,CompactTree.labels]

theorem CompactTree.runTwoTwig_integral (ν : Measure E) [IsFiniteMeasure ν]
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ} (hw : w.Bounded b m)
    (hC₀ : 0 ≤ C) (hL : Measurable w.left) (hR : Measurable w.right)
    (q : ClockLevel) (o x y : X) (F : E → CompactTree X → ℝ)
    (hF : TreeTestMeasurable F) (hC : ∀ e U, ‖F e U‖ ≤ C) :
    CompactTree.run w q [x,y] (.twig o) (fun U => ∫ e, F e U ∂ν) =
      ∫ e, CompactTree.run w q [x,y] (.twig o) (F e) ∂ν := by
  let G (e : E) (U : CompactTree X) := if U.size ≤ 3 then U.choose w y q (F e) else 0
  let C₁ := (1+b+m)*(3:ℝ)^2*C
  have hK : 0 ≤ 1+b+m := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg hK (sq_nonneg _)) hC₀
  have hG : TreeTestMeasurable G := by
    intro S
    by_cases h : S.size ≤ 3
    · simpa only [G,size_realize,h,ite_true] using hF.choose_each w hL hR y q S
    · simp only [G,size_realize,h,ite_false]
      exact measurable_const
  have hGb (e : E) (U : CompactTree X) : ‖G e U‖ ≤ C₁ := by
    unfold G
    split_ifs with h
    · refine (U.choose_bound w hw hC₀ y q (F e) (fun V _ => hC e V)).trans ?_
      have hu : (U.size:ℝ) ≤ 3 := by exact_mod_cast h
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) U.size) hu 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK) hC₀
    · simpa only [norm_zero] using hC₁
  have hU (U : CompactTree X) (hU : U.size ≤ 3) :
      U.choose w y q (fun V => ∫ e, F e V ∂ν) = ∫ e, G e U ∂ν := by
    rw [CompactTree.choose_integral ν w hw hC₀ hL hR y q U F hF hC]
    simp only [G,hU,ite_true]
  have hLeaf : (CompactTree.leaf (x ::ₘ o ::ₘ 0)).size ≤ 3 := by simp [CompactTree.size]
  have hBranch (r : ClockLevel) : (CompactTree.branchAt r x (.twig o)).size ≤ 3 := by
    norm_num [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]
  simp only [CompactTree.run]
  rw [CompactTree.chooseTwig_congr w q x o
    (fun U => U.choose w y q (fun V => ∫ e, F e V ∂ν)) (fun U => ∫ e, G e U ∂ν)
    (hU _ hLeaf) (fun r _ => hU _ (hBranch r)),
    CompactTree.choose_integral ν w hw hC₁ hL hR x q (.twig o) G hG hGb]
  apply integral_congr_ae
  exact .of_forall fun e => CompactTree.chooseTwig_congr w q x o _ _ (by simp only [G,hLeaf,ite_true])
    (fun r _ => by simp only [G,hBranch r,ite_true])

end
end SKSharp.Heat
