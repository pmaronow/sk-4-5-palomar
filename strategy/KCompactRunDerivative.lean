module
public import KCompactRunIntegrate

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

private theorem edge_hasDerivAt {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (F D : ℝ → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (hD : TreeTestMeasurable D)
    {B C : ℝ} (hB : ∀ s T, ‖F s T‖ ≤ B) (hC : ∀ s T, ‖D s T‖ ≤ C)
    {Q : Set ℝ} (hQ : IsOpen Q) {t : ℝ} (ht : t ∈ Q)
    (hd : ∀ s ∈ Q, ∀ T, HasDerivAt (fun u => F u T) (D s T) s)
    (A : Set ClockLevel) (x : X) (T : CompactTree X) :
    HasDerivAt (fun s => ∫ r in A, F s (CompactTree.branchAt r x T) ∂ν)
      (∫ r in A, D t (CompactTree.branchAt r x T) ∂ν) t := by
  let f (s : ℝ) (r : ClockLevel) := F s (CompactTree.branchAt r x T)
  let d (s : ℝ) (r : ClockLevel) := D s (CompactTree.branchAt r x T)
  have hf (u : ℝ) : Measurable (f u) :=
    ((hF.birth x).eval T).comp (measurable_const.prodMk measurable_id)
  have hm (u : ℝ) : Measurable (d u) :=
    ((hD.birth x).eval T).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (f t) (ν.restrict A) :=
    (integrable_const B).mono' (hf t).aestronglyMeasurable (.of_forall fun r => hB t _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.restrict A)
    (F := f) (F' := d) (s := Q) (bound := fun _ => C) (hQ.mem_nhds ht)
    (.of_forall fun s => (hf s).aestronglyMeasurable) hi (hm t).aestronglyMeasurable
    (.of_forall fun r s _ => hC s _) (integrable_const _)
    (.of_forall fun r s hs => hd s hs (CompactTree.branchAt r x T))).2

set_option maxHeartbeats 1100000 in
mutual
  theorem CompactTree.choose_hasDerivAt (w : CompactWeights) [IsFiniteMeasure w.free]
      (F D : ℝ → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (hD : TreeTestMeasurable D)
      {B C : ℝ} (hB : ∀ s T, ‖F s T‖ ≤ B) (hC : ∀ s T, ‖D s T‖ ≤ C)
      {Q : Set ℝ} (hQ : IsOpen Q) {t : ℝ} (ht : t ∈ Q)
      (hd : ∀ s ∈ Q, ∀ T, HasDerivAt (fun u => F u T) (D s T) s)
      (x : X) (q : ClockLevel) (T : CompactTree X) :
      HasDerivAt (fun s => T.choose w x q (F s)) (T.choose w x q (D t)) t := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choose]
      exact (hd t ht _).sub (edge_hasDerivAt F D hF hD hB hC hQ ht hd (Ioc q 1) x (.leaf A))
    | fork r cs =>
      simp only [CompactTree.choose]
      exact ((CompactForest.choose_hasDerivAt w
        (fun s ds => F s (.fork r ds)) (fun s ds => D s (.fork r ds))
        (hF.forkFixed r) (hD.forkFixed r) (fun s ds => hB s (.fork r ds)) (fun s ds => hC s (.fork r ds))
        hQ ht (fun u hu ds => hd u hu (.fork r ds)) x r cs).add ((hd t ht _).const_mul _)).sub
        (edge_hasDerivAt F D hF hD hB hC hQ ht hd (Ioo q r) x (.fork r cs))
  termination_by structural T

  theorem CompactForest.choose_hasDerivAt (w : CompactWeights) [IsFiniteMeasure w.free]
      (F D : ℝ → CompactForest X → ℝ) (hF : ForestTestMeasurable F) (hD : ForestTestMeasurable D)
      {B C : ℝ} (hB : ∀ s cs, ‖F s cs‖ ≤ B) (hC : ∀ s cs, ‖D s cs‖ ≤ C)
      {Q : Set ℝ} (hQ : IsOpen Q) {t : ℝ} (ht : t ∈ Q)
      (hd : ∀ s ∈ Q, ∀ cs, HasDerivAt (fun u => F u cs) (D s cs) s)
      (x : X) (q : ClockLevel) (cs : CompactForest X) :
      HasDerivAt (fun s => CompactTree.chooseChildren w x q cs (F s))
        (CompactTree.chooseChildren w x q cs (D t)) t := by
    cases cs with
    | nil => exact hasDerivAt_const t 0
    | cons T ts =>
      simp only [CompactTree.chooseChildren]
      exact (CompactTree.choose_hasDerivAt w
        (fun s U => F s (.cons U ts)) (fun s U => D s (.cons U ts))
        (hF.headFixed ts) (hD.headFixed ts) (fun s U => hB s _) (fun s U => hC s _)
        hQ ht (fun u hu U => hd u hu _) x q T).add
        (CompactForest.choose_hasDerivAt w
          (fun s us => F s (.cons T us)) (fun s us => D s (.cons T us))
          (hF.tailFixed T) (hD.tailFixed T) (fun s us => hB s _) (fun s us => hC s _)
          hQ ht (fun u hu us => hd u hu _) x q ts)
  termination_by structural cs
end

set_option maxHeartbeats 1300000 in

theorem CompactTree.run_hasDerivAt (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B C : ℝ} (hw : w.Bounded b m) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (F D : ℝ → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (hD : TreeTestMeasurable D)
    (hB : ∀ s T, ‖F s T‖ ≤ B) (hC : ∀ s T, ‖D s T‖ ≤ C)
    {Q : Set ℝ} (hQ : IsOpen Q) {t : ℝ} (ht : t ∈ Q)
    (hd : ∀ s ∈ Q, ∀ T, HasDerivAt (fun u => F u T) (D s T) s)
    (q : ClockLevel) (xs : List X) (T : CompactTree X) :
    HasDerivAt (fun s => T.run w q xs (F s)) (T.run w q xs (D t)) t := by
  induction xs generalizing T t with
  | nil => exact hd t ht T
  | cons x xs ih =>
    let M := T.size+2
    let G (f : ℝ → CompactTree X → ℝ) (s : ℝ) (U : CompactTree X) :=
      if U.size ≤ M then U.run w q xs (f s) else 0
    have hG (f : ℝ → CompactTree X → ℝ) (hf : TreeTestMeasurable f) : TreeTestMeasurable (G f) := by
      intro S
      by_cases h : S.size ≤ M
      · simpa only [G,CompactShape.size_realize,h,ite_true] using (hf.run_each w hL hR q xs) S
      · simp only [G,CompactShape.size_realize,h,ite_false]
        exact measurable_const
    have hE (f : ℝ → CompactTree X → ℝ) {A : ℝ} (hA : 0 ≤ A) (hfb : ∀ s U, ‖f s U‖ ≤ A)
        (s : ℝ) (U : CompactTree X) :
        ‖G f s U‖ ≤ compactRunEnvelope (1+b+m) A xs.length M := by
      unfold G
      split_ifs with h
      · exact U.run_bound w hw hA q xs (f s) (hfb s) M h
      · rw [norm_zero]
        exact compactRunEnvelope_nonneg (by linarith only [hw.b_nonneg,hw.m_nonneg]) hA _ _
    have hderiv (s : ℝ) (hs : s ∈ Q) (U : CompactTree X) : HasDerivAt (fun u => G F u U) (G D s U) s := by
      by_cases h : U.size ≤ M
      · simpa only [G,h,ite_true] using ih hs U
      · simp only [G,h,ite_false]
        exact hasDerivAt_const s 0
    have h := CompactTree.choose_hasDerivAt w (G F) (G D) (hG F hF) (hG D hD)
      (hE F hB₀ hB) (hE D hC₀ hC) hQ ht hderiv x q T
    have heq (f : ℝ → CompactTree X → ℝ) (s : ℝ) :
        T.choose w x q (G f s) = T.run w q (x::xs) (f s) := by
      rw [CompactTree.run]
      apply T.choose_congr_on_size w x q
      intro U hU
      exact ite_eq_left hU
    simpa only [heq] using h

end
end SKSharp.Heat
