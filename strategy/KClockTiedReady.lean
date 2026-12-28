module
public import KClockTiedChoice
public import SpineReady
import all HeatCompactBound
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape
open private edge_abs_bound square_add_bound from HeatCompactBound

variable {X : Type}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem chooseTied_measurable (w : CompactWeights) [SFinite w.free]
      (hleft : Measurable w.left) (hright : Measurable w.right) (x : X) (t : CompactShape X)
      {E : Type} [MeasurableSpace E] {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F) :
      Measurable (fun p : E×(ClockLevel×clocks t) => CompactTree.chooseTied w x p.2.1 (realize t p.2.2) (F p.1)) := by
    cases t with
    | leaf A =>
      let φ (p : E×(ClockLevel×clocks (.leaf A))) : E×clocks (.leaf (x ::ₘ A)) := (p.1,())
      have hφ : Measurable φ := measurable_fst.prodMk measurable_const
      let ψ (p : E×(ClockLevel×clocks (.leaf A))) : E×(ClockLevel×(ClockLevel×clocks (.leaf A))) :=
        (p.1,(p.2.1,(1,p.2.2)))
      have hψ : Measurable ψ := measurable_fst.prodMk
        (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd))
      exact ((hF (.leaf (x ::ₘ A))).comp hφ).sub
        ((birthIntegral_measurable w.free hF (.leaf A) x true).comp hψ)
    | fork ts =>
      let φ (p : E×(ClockLevel×clocks (.fork ts))) : (E×ClockLevel)×(ClockLevel×forestClocks ts) :=
        ((p.1,p.2.2.1),(p.2.2.1,p.2.2.2))
      have hφ : Measurable φ := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk measurable_snd.snd
      let ψ (p : E×(ClockLevel×clocks (.fork ts))) : E×clocks (.fork (.cons (.leaf (x ::ₘ 0)) ts)) :=
        (p.1,(p.2.2.1,((),(p.2.2.2))))
      have hψ : Measurable ψ := measurable_fst.prodMk
        (measurable_snd.snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd))
      let χ (p : E×(ClockLevel×clocks (.fork ts))) : E×(ClockLevel×(ClockLevel×clocks (.fork ts))) :=
        (p.1,(p.2.1,(p.2.2.1,p.2.2)))
      have hχ : Measurable χ := measurable_fst.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd))
      have hC : Measurable (fun p : E×(ClockLevel×clocks (.fork ts)) =>
          w.tiedLeft p.2.1 p.2.2.1-(ts.length:ℝ)*w.right p.2.2.1) := by
        have h := measurableSet_eq_fun
          (measurable_snd.fst : Measurable (fun p : E×(ClockLevel×clocks (.fork ts)) => p.2.1))
          (measurable_snd.snd.fst : Measurable (fun p : E×(ClockLevel×clocks (.fork ts)) => p.2.2.1))
        exact ((hright.comp measurable_snd.snd.fst).ite h (hleft.comp measurable_snd.snd.fst)).sub
          (measurable_const.mul (hright.comp measurable_snd.snd.fst))
      simp only [realize,CompactTree.chooseTied,length_realizeForest]
      exact (((chooseTiedForest_measurable w hleft hright x ts (E := E×ClockLevel) hF.fork).comp hφ).add
        (hC.mul ((hF (.fork (.cons (.leaf (x ::ₘ 0)) ts))).comp hψ))).sub
        ((birthIntegral_measurable w.free hF (.fork ts) x false).comp hχ)
  termination_by structural t

  theorem chooseTiedForest_measurable (w : CompactWeights) [SFinite w.free]
      (hleft : Measurable w.left) (hright : Measurable w.right) (x : X) (ts : CompactForestShape X)
      {E : Type} [MeasurableSpace E] {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F) :
      Measurable (fun p : E×(ClockLevel×forestClocks ts) => CompactTree.chooseTiedChildren w x p.2.1
        (realizeForest ts p.2.2) (F p.1)) := by
    cases ts with
    | nil => exact measurable_const
    | cons t ts =>
      let φ (p : E×(ClockLevel×forestClocks (.cons t ts))) : (E×forestClocks ts)×(ClockLevel×clocks t) :=
        ((p.1,p.2.2.2),(p.2.1,p.2.2.1))
      have hφ : Measurable φ := (measurable_fst.prodMk measurable_snd.snd.snd).prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst)
      let ψ (p : E×(ClockLevel×forestClocks (.cons t ts))) : (E×clocks t)×(ClockLevel×forestClocks ts) :=
        ((p.1,p.2.2.1),(p.2.1,p.2.2.2))
      have hψ : Measurable ψ := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.snd)
      exact ((chooseTied_measurable w hleft hright x t (E := E×forestClocks ts) (hF.head ts)).comp hφ).add
        ((chooseTiedForest_measurable w hleft hright x ts (E := E×clocks t) (hF.tail t)).comp hψ)
  termination_by structural ts
end

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem CompactTree.chooseTied_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
      (hw : w.Bounded b m) (hC : 0 ≤ C) (x : X) (q : ClockLevel) (t : CompactTree X)
      (f : CompactTree X → ℝ) (hf : ∀ u, u.size ≤ t.size+2 → ‖f u‖ ≤ C) :
      ‖t.chooseTied w x q f‖ ≤ (1+b+m)*(t.size:ℝ)^2*C := by
    cases t with
    | leaf A =>
      have hLeaf : ‖f (.leaf (x ::ₘ A))‖ ≤ C := hf _ (by norm_num [CompactTree.size])
      have hEdge : ‖∫ r in Ioc q 1, f (CompactTree.branchAt r x (.leaf A)) ∂w.free‖ ≤ m*C :=
        edge_abs_bound w.free hw.free hC _ _ (fun r => hf _ (by
          norm_num [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]))
      have ht := (norm_sub_le _ _).trans (add_le_add hLeaf hEdge)
      simp only [CompactTree.chooseTied,CompactTree.size,Nat.cast_one,one_pow,mul_one]
      exact ht.trans (by nlinarith only [mul_nonneg hw.b_nonneg hC])
    | fork z cs =>
      let N : ℝ := cs.size
      let K := 1+b+m
      have hK : 0 ≤ K := by dsimp only [K]; linarith only [hw.b_nonneg,hw.m_nonneg]
      have hL : (cs.length:ℝ) ≤ N := by dsimp only [N]; exact_mod_cast cs.length_le_size
      have hN : 0 ≤ N := Nat.cast_nonneg _
      have hCO : ‖CompactTree.chooseTiedChildren w x z cs (fun ds => f (.fork z ds))‖ ≤ K*N^2*C :=
        CompactForest.chooseTied_bound w hw hC x z cs (fun ds => f (.fork z ds)) (fun us h => hf _ (by
          change 1+us.size ≤ (1+cs.size)+2
          omega))
      have hBirth : ‖f (.fork z (.cons (CompactTree.twig x) cs))‖ ≤ C := hf _ (by
        simp only [CompactTree.size,CompactForest.size,CompactTree.twig]; omega)
      have hEdge : ‖∫ r in Ioo q z, f (CompactTree.branchAt r x (.fork z cs)) ∂w.free‖ ≤ m*C :=
        edge_abs_bound w.free hw.free hC _ _ (fun r => hf _ (by
          simp only [CompactTree.branchAt,CompactTree.twig,CompactTree.size,CompactForest.size]; omega))
      have hLeft : ‖w.tiedLeft q z‖ ≤ b := by
        unfold CompactWeights.tiedLeft
        split_ifs
        · exact hw.right z
        · exact hw.left z
      have hc : ‖w.tiedLeft q z-(cs.length:ℝ)*w.right z‖ ≤ b+N*b := by
        refine (norm_sub_le _ _).trans (add_le_add hLeft ?_)
        rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hL (hw.right z) (norm_nonneg _) hN
      have hm : ‖(w.tiedLeft q z-(cs.length:ℝ)*w.right z)*f (.fork z (.cons (CompactTree.twig x) cs))‖ ≤ (b+N*b)*C := by
        rw [norm_mul]
        exact mul_le_mul hc hBirth (norm_nonneg _) (add_nonneg hw.b_nonneg (mul_nonneg hN hw.b_nonneg))
      have ht : K*N^2+(b+N*b)+m ≤ K*(1+N)^2 := by
        dsimp only [K]
        nlinarith only [hN,hw.b_nonneg,hw.m_nonneg,mul_nonneg hN hw.b_nonneg,mul_nonneg hN hw.m_nonneg]
      simp only [CompactTree.chooseTied,CompactTree.size,Nat.cast_add,Nat.cast_one]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hCO hm)) hEdge) |>.trans ?_
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right ht hC
  termination_by structural t

  theorem CompactForest.chooseTied_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
      (hw : w.Bounded b m) (hC : 0 ≤ C) (x : X) (q : ClockLevel) (ts : CompactForest X)
      (f : CompactForest X → ℝ) (hf : ∀ us, us.size ≤ ts.size+2 → ‖f us‖ ≤ C) :
      ‖CompactTree.chooseTiedChildren w x q ts f‖ ≤ (1+b+m)*(ts.size:ℝ)^2*C := by
    cases ts with
    | nil => simp [CompactTree.chooseTiedChildren,CompactForest.size]
    | cons t ts =>
      have h₁ := CompactTree.chooseTied_bound w hw hC x q t (fun u => f (.cons u ts)) (fun u hu =>
        hf _ (by simp only [CompactForest.size]; omega))
      have h₂ := CompactForest.chooseTied_bound w hw hC x q ts (fun us => f (.cons t us)) (fun us hu =>
        hf _ (by simp only [CompactForest.size]; omega))
      simp only [CompactTree.chooseTiedChildren,CompactForest.size,Nat.cast_add]
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (square_add_bound
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith only [hw.b_nonneg,hw.m_nonneg]) hC))
  termination_by structural ts
end

theorem Deletion.Ready.chooseTied {f : CompactTree X → ℝ} (hf : Deletion.Ready f)
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ} (hw : w.Bounded b m)
    (hL : Measurable w.left) (hR : Measurable w.right) (a : ClockLevel) (x : X) :
    Deletion.Ready (fun U => U.chooseTied w x a f) where
  stable := hf.stable.chooseTied w x a
  meas := by
    intro S
    exact (chooseTied_measurable w hL hR x S hf.meas).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  bound k := by
    obtain ⟨C,hC,hB⟩ := hf.bound (k+2)
    have hK : 0 ≤ 1+b+m := add_nonneg (add_nonneg zero_le_one hw.b_nonneg) hw.m_nonneg
    refine ⟨(1+b+m)*(k:ℝ)^2*C,by positivity,fun T ht => ?_⟩
    have h := T.chooseTied_bound (w := w) hw hC x a (f := f)
      (fun V hv => hB V (by omega))
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr ht) 2) hK) hC)

theorem Deletion.Ready.runTied {f : CompactTree X → ℝ} (hf : Deletion.Ready f)
    (w : CompactWeights) [IsFiniteMeasure w.free] {b m : ℝ} (hw : w.Bounded b m)
    (hL : Measurable w.left) (hR : Measurable w.right) (a : ClockLevel) (xs : List X) :
    Deletion.Ready (fun U => U.runTied w a xs f) := by
  induction xs with
  | nil => exact hf
  | cons x xs ih => exact ih.chooseTied w hw hL hR a x

end
end SKSharp.Heat
