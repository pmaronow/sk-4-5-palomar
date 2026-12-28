module
public import HeatCompactMeasure

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.size_pos (t : CompactTree X) : 0 < t.size := by
  cases t <;> simp [CompactTree.size]

theorem CompactForest.length_le_size (ts : CompactForest X) : ts.length ≤ ts.size := by
  cases ts with
  | nil => exact le_rfl
  | cons t ts => exact Nat.add_le_add t.size_pos ts.length_le_size
termination_by structural ts

structure CompactWeights.Bounded (w : CompactWeights) (b m : ℝ) : Prop where
  b_nonneg : 0 ≤ b
  m_nonneg : 0 ≤ m
  left : ∀ p, ‖w.left p‖ ≤ b
  right : ∀ p, ‖w.right p‖ ≤ b
  free : w.free.real univ ≤ m

theorem CompactWeights.ofFree_bounded (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] :
    (CompactWeights.ofFree s ν).Bounded (‖s‖+ν.real univ) (ν.real univ) where
  b_nonneg := add_nonneg (norm_nonneg _) measureReal_nonneg
  m_nonneg := measureReal_nonneg
  free := le_rfl
  left p := by
    change ‖s+ν.real (Iio p)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs (ν.real (Iio p)),abs_of_nonneg measureReal_nonneg]
    exact add_le_add_right (measureReal_mono (μ := ν) (subset_univ _) (measure_ne_top _ _)) _
  right p := by
    change ‖s+ν.real (Iic p)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [Real.norm_eq_abs (ν.real (Iic p)),abs_of_nonneg measureReal_nonneg]
    exact add_le_add_right (measureReal_mono (μ := ν) (subset_univ _) (measure_ne_top _ _)) _

private theorem edge_abs_bound (μ : Measure ClockLevel) [IsFiniteMeasure μ] {m C : ℝ}
    (hm : μ.real univ ≤ m) (hC : 0 ≤ C) (s : Set ClockLevel) (f : ClockLevel → ℝ)
    (hf : ∀ p, ‖f p‖ ≤ C) : ‖∫ p in s, f p ∂μ‖ ≤ m*C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ.restrict s) (.of_forall hf)
  rw [measureReal_restrict_apply_univ] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ((measureReal_mono (μ := μ) (subset_univ s)
    (measure_ne_top _ _)).trans hm) hC).trans_eq (mul_comm _ _))

private theorem square_add_bound {x y K C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hK : 0 ≤ K) (hC : 0 ≤ C) :
    K*x^2*C+K*y^2*C ≤ K*(x+y)^2*C := by
  have h : x^2+y^2 ≤ (x+y)^2 := by nlinarith only [mul_nonneg hx hy]
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hK) hC
  linarith only [show K*x^2*C+K*y^2*C = K*(x^2+y^2)*C by ring,h']

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem CompactTree.choose_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
      (hw : w.Bounded b m) (hC : 0 ≤ C) (x : X) (q : ClockLevel) (t : CompactTree X)
      (f : CompactTree X → ℝ) (hf : ∀ u, u.size ≤ t.size+2 → ‖f u‖ ≤ C) :
      ‖t.choose w x q f‖ ≤ (1+b+m)*(t.size:ℝ)^2*C := by
    cases t with
    | leaf A =>
      have hLeaf : ‖f (.leaf (x ::ₘ A))‖ ≤ C := hf _ (by norm_num [CompactTree.size])
      have hEdge : ‖∫ r in Ioc q 1, f (CompactTree.branchAt r x (.leaf A)) ∂w.free‖ ≤ m*C :=
        edge_abs_bound w.free hw.free hC _ _ (fun r => hf _ (by
          norm_num [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]))
      have ht := (norm_sub_le _ _).trans (add_le_add hLeaf hEdge)
      simp only [CompactTree.choose,CompactTree.size,Nat.cast_one,one_pow,mul_one]
      exact ht.trans (by nlinarith only [mul_nonneg hw.b_nonneg hC])
    | fork z cs =>
      let N : ℝ := cs.size
      let K := 1+b+m
      have hK : 0 ≤ K := by dsimp only [K]; linarith only [hw.b_nonneg,hw.m_nonneg]
      have hL : (cs.length:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast cs.length_le_size
      have hN : 0 ≤ N := Nat.cast_nonneg _
      have hCO : ‖CompactTree.chooseChildren w x z cs (fun ds => f (.fork z ds))‖ ≤ K*N^2*C :=
        CompactForest.choose_bound w hw hC x z cs (fun ds => f (.fork z ds)) (fun us h => hf _ (by
          change 1+us.size ≤ (1+cs.size)+2
          omega))
      have hBirth : ‖f (.fork z (.cons (CompactTree.twig x) cs))‖ ≤ C := hf _ (by
        simp only [CompactTree.size,CompactForest.size,CompactTree.twig]; omega)
      have hEdge : ‖∫ r in Ioo q z, f (CompactTree.branchAt r x (.fork z cs)) ∂w.free‖ ≤ m*C :=
        edge_abs_bound w.free hw.free hC _ _ (fun r => hf _ (by
          simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]; omega))
      have hc : ‖w.left z-(cs.length:ℝ)*w.right z‖ ≤ b+N*b := by
        refine (norm_sub_le _ _).trans (add_le_add (hw.left z) ?_)
        rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hL (hw.right z) (norm_nonneg _) hN
      have hm : ‖(w.left z-(cs.length:ℝ)*w.right z)*f (.fork z (.cons (CompactTree.twig x) cs))‖ ≤ (b+N*b)*C := by
        rw [norm_mul]
        exact mul_le_mul hc hBirth (norm_nonneg _) (add_nonneg hw.b_nonneg (mul_nonneg hN hw.b_nonneg))
      have ht : K*N^2+(b+N*b)+m ≤ K*(1+N)^2 := by
        dsimp only [K]
        nlinarith only [hN,hw.b_nonneg,hw.m_nonneg,mul_nonneg hN hw.b_nonneg,mul_nonneg hN hw.m_nonneg]
      simp only [CompactTree.choose,CompactTree.size,Nat.cast_add,Nat.cast_one]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hCO hm)) hEdge) |>.trans ?_
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right ht hC
  termination_by structural t

  theorem CompactForest.choose_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
      (hw : w.Bounded b m) (hC : 0 ≤ C) (x : X) (q : ClockLevel) (ts : CompactForest X)
      (f : CompactForest X → ℝ) (hf : ∀ us, us.size ≤ ts.size+2 → ‖f us‖ ≤ C) :
      ‖CompactTree.chooseChildren w x q ts f‖ ≤ (1+b+m)*(ts.size:ℝ)^2*C := by
    cases ts with
    | nil => simp [CompactTree.chooseChildren,CompactForest.size]
    | cons t ts =>
      have h₁ := CompactTree.choose_bound w hw hC x q t (fun u => f (.cons u ts)) (fun u hu =>
        hf _ (by simp only [CompactForest.size]; omega))
      have h₂ := CompactForest.choose_bound w hw hC x q ts (fun us => f (.cons t us)) (fun us hu =>
        hf _ (by simp only [CompactForest.size]; omega))
      simp only [CompactTree.chooseChildren,CompactForest.size,Nat.cast_add]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (square_add_bound
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith only [hw.b_nonneg,hw.m_nonneg]) hC))
  termination_by structural ts
end

end
end SKSharp.Heat
