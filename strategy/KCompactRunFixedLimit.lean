module
public import KCompactRunIntegrate

@[expose] public section

open MeasureTheory Filter Set
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

variable {X E : Type} [MeasurableSpace E] {l : Filter E} [l.IsCountablyGenerated]

private theorem fixed_edge_tendsto {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (F : E → CompactTree X → ℝ) (G : CompactTree X → ℝ) (hF : TreeTestMeasurable F)
    {B : ℝ} (hB : ∀ r T, ‖F r T‖ ≤ B) (hlim : ∀ T, Tendsto (fun r => F r T) l (𝓝 (G T)))
    (A : Set ClockLevel) (x : X) (T : CompactTree X) :
    Tendsto (fun r => ∫ z in A, F r (T.branchAt z x) ∂ν) l
      (𝓝 (∫ z in A, G (T.branchAt z x) ∂ν)) := by
  let f (r : E) (z : ClockLevel) := F r (T.branchAt z x)
  have hf (r : E) : Measurable (f r) :=
    ((hF.birth x).eval T).comp (measurable_const.prodMk measurable_id)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (.of_forall fun r => (hf r).aestronglyMeasurable)
    (.of_forall fun r => .of_forall fun z => hB r _) (integrable_const B)
    (.of_forall fun z => hlim (T.branchAt z x))

set_option maxHeartbeats 1000000 in
set_option linter.unusedSectionVars false in
mutual
  theorem CompactTree.choose_fixed_tendsto (w : CompactWeights) [IsFiniteMeasure w.free]
      (F : E → CompactTree X → ℝ) (G : CompactTree X → ℝ) (hF : TreeTestMeasurable F)
      {B : ℝ} (hB : ∀ r T, ‖F r T‖ ≤ B) (hlim : ∀ T, Tendsto (fun r => F r T) l (𝓝 (G T)))
      (x : X) (a : ClockLevel) (T : CompactTree X) :
      Tendsto (fun r => T.choose w x a (F r)) l (𝓝 (T.choose w x a G)) := by
    cases T with
    | leaf A =>
      simp only [CompactTree.choose]
      exact (hlim _).sub (fixed_edge_tendsto F G hF hB hlim (Ioc a 1) x (.leaf A))
    | fork q cs =>
      simp only [CompactTree.choose]
      exact ((CompactForest.choose_fixed_tendsto w (fun r ds => F r (.fork q ds)) (fun ds => G (.fork q ds))
        (hF.forkFixed q) (fun r ds => hB r _) (fun ds => hlim _) x q cs).add ((hlim _).const_mul _)).sub
        (fixed_edge_tendsto F G hF hB hlim (Ioo a q) x (.fork q cs))
  termination_by structural T

  theorem CompactForest.choose_fixed_tendsto (w : CompactWeights) [IsFiniteMeasure w.free]
      (F : E → CompactForest X → ℝ) (G : CompactForest X → ℝ) (hF : ForestTestMeasurable F)
      {B : ℝ} (hB : ∀ r cs, ‖F r cs‖ ≤ B) (hlim : ∀ cs, Tendsto (fun r => F r cs) l (𝓝 (G cs)))
      (x : X) (a : ClockLevel) (cs : CompactForest X) :
      Tendsto (fun r => CompactTree.chooseChildren w x a cs (F r)) l
        (𝓝 (CompactTree.chooseChildren w x a cs G)) := by
    cases cs with
    | nil => exact tendsto_const_nhds
    | cons T ts =>
      simp only [CompactTree.chooseChildren]
      exact (CompactTree.choose_fixed_tendsto w (fun r U => F r (.cons U ts)) (fun U => G (.cons U ts))
        (hF.headFixed ts) (fun r U => hB r _) (fun U => hlim _) x a T).add
        (CompactForest.choose_fixed_tendsto w (fun r us => F r (.cons T us)) (fun us => G (.cons T us))
          (hF.tailFixed T) (fun r us => hB r _) (fun us => hlim _) x a ts)
  termination_by structural cs
end

set_option maxHeartbeats 1250000 in
theorem CompactTree.run_fixed_tendsto (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m B : ℝ} (hw : w.Bounded b m) (hB₀ : 0 ≤ B)
    (hL : Measurable w.left) (hR : Measurable w.right)
    (F : E → CompactTree X → ℝ) (G : CompactTree X → ℝ) (hF : TreeTestMeasurable F)
    (hB : ∀ r T, ‖F r T‖ ≤ B) (hlim : ∀ T, Tendsto (fun r => F r T) l (𝓝 (G T)))
    (a : ClockLevel) (xs : List X) (T : CompactTree X) :
    Tendsto (fun r => T.run w a xs (F r)) l (𝓝 (T.run w a xs G)) := by
  induction xs generalizing T with
  | nil => exact hlim T
  | cons x xs ih =>
    let M := T.size+2
    let H (r : E) (U : CompactTree X) := if U.size ≤ M then U.run w a xs (F r) else 0
    let J (U : CompactTree X) := if U.size ≤ M then U.run w a xs G else 0
    have hH : TreeTestMeasurable H := by
      intro S
      by_cases h : S.size ≤ M
      · simpa only [H,CompactShape.size_realize,h,ite_true] using (hF.run_each w hL hR a xs) S
      · simp only [H,CompactShape.size_realize,h,ite_false]
        exact measurable_const
    have hHb (r : E) (U : CompactTree X) : ‖H r U‖ ≤ compactRunEnvelope (1+b+m) B xs.length M := by
      unfold H
      split_ifs with h
      · exact U.run_bound w hw hB₀ a xs (F r) (hB r) M h
      · rw [norm_zero]
        exact compactRunEnvelope_nonneg (by linarith only [hw.b_nonneg,hw.m_nonneg]) hB₀ _ _
    have hHJ (U : CompactTree X) : Tendsto (fun r => H r U) l (𝓝 (J U)) := by
      by_cases h : U.size ≤ M
      · simpa only [H,J,h,ite_true] using ih U
      · simpa only [H,J,h,ite_false] using tendsto_const_nhds
    have h := T.choose_fixed_tendsto w H J hH hHb hHJ x a
    have heq (f : CompactTree X → ℝ) :
        T.choose w x a (fun U => if U.size ≤ M then U.run w a xs f else 0) =
          T.run w a (x::xs) f := by
      rw [CompactTree.run]
      exact T.choose_congr_on_size w x a _ _ (fun U hU => ite_eq_left hU)
    simpa only [H,J,heq] using h

end
end SKSharp.Heat
