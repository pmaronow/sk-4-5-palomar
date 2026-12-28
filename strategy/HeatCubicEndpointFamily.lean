module
public import ShortMixedObservable
public import HeatCubicPanelPointwise
public import HeatCubicRunTransfer

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X Z : Type} [MeasurableSpace Z] {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem endpointValue_family_measurable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (F : Z → EndpointObservable n X)
    (hF : ∀ t σ, Measurable (fun p : Z×clocks t => F p.1 t p.2 σ)) :
    TreeTestMeasurable (fun z => endpointValue D μ a id (F z)) := by
  intro t
  let _ := outcomeFintype (S := Configuration n) t
  let _ := outcomeSingleton (S := Configuration n) t
  let _ := clockSecondCountable t
  let _ := clockBorel t
  let K (q : clocks t) := spinLaw D μ a t (mapClocks id t (CompactShape.clip 0 t q))
  have hK (σ : Outcome (Configuration n) t) : Measurable (fun q : clocks t => (K q).real {σ}) := by
    let f : EndpointObservable n X := fun s _ v => if h : s=t then
      if cast (congrArg (Outcome (Configuration n)) h) v=σ then 1 else 0 else 0
    have hh (q : clocks t) : (K q).real {σ}=endpointValue D μ a id f (CompactShape.realize t q) := by
      rw [endpointValue_realize]
      change _=∫ v,f t q v ∂(K q)
      rw [show f t q=
        ({σ} : Set (Outcome (Configuration n) t)).indicator (fun _ => 1) by
          funext v
          simp [f,Set.indicator]]
      exact (integral_indicator_one (μ := K q) (measurableSet_singleton σ)).symm
    simp_rw [hh]
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro q
    exact endpointValue_tendsto D a tendsto_const_nhds monotone_id rfl continuous_id
      (fun _ => f) f t ((clockTendsto_iff t _ _).mpr tendsto_id)
      (fun v => tendsto_const_nhds)
  have hEq (p : Z×clocks t) :
      endpointValue D μ a id (F p.1) (CompactShape.realize t p.2) =
        ∑ σ, (K p.2).real {σ}*F p.1 t p.2 σ := by
    rw [endpointValue_realize]
    let _ : IsProbabilityMeasure (K p.2) := spinLaw_probability _ _ _ _ _
    exact integral_fintype Integrable.of_finite
  simp_rw [hEq]
  exact Finset.measurable_sum _ (fun σ _ => ((hK σ).comp measurable_snd).mul (hF t σ))

end

namespace Placement
noncomputable section

open CompactShape CompactTree

variable {X Z : Type} [MeasurableSpace Z]

theorem times_family_eval (F : Z → CompactTree X → ℝ) (hF : TreeTestMeasurable F)
    (T : CompactTree X) : Measurable (fun p : Z×Times => F p.1 (T.retimeClocks p.2)) := by
  have h : Measurable (fun p : Z×Times => (p.1,mapClocks p.2 (shapeOf T).1 (shapeOf T).2)) :=
    measurable_fst.prodMk ((times_measurable _ _).comp measurable_snd)
  simpa only [Function.comp_def,realize_mapClocks_retime,realize_shapeOf] using (hF _).comp h

theorem Route.factor_measurable {w : CompactWeights} (hL : Measurable w.left) (hR : Measurable w.right)
    (R : Route X) : Measurable (R.factor w) := by
  unfold factor
  induction R.draws with
  | nil => exact measurable_const
  | cons d _ ih => exact (d.measurable_gate hL hR).mul ih

theorem Route.panel_family_measurable {w : CompactWeights} (hL : Measurable w.left) (hR : Measurable w.right)
    (F : Z → CompactTree X → ℝ) (hF : TreeTestMeasurable F) (R : Route X) :
    Measurable (fun p : Z×Times => R.panel w (F p.1) p.2) :=
  ((R.factor_measurable hL hR).comp measurable_snd).mul (times_family_eval F hF R.tree)

theorem nearAnySlot_joint_measurable (l : List ClockLevel) (s h : ℝ) :
    MeasurableSet {z : ℝ×Times | z.1∈nearAnySlot l z.2 s h} := by
  have hr : {z : ℝ×Times | z.1∈nearAnySlot l z.2 s h} =
      ⋃ q∈l.toFinset, {z : ℝ×Times | |(z.2 q:ℝ)-(z.1+s)|≤h} := by
    ext z
    simp only [nearAnySlot,Set.mem_ofPred_eq,Set.mem_iUnion,List.mem_toFinset,exists_prop]
  rw [hr]
  refine Finset.measurableSet_biUnion _ fun q _ => ?_
  have hq : Measurable (fun z : ℝ×Times => (z.2 q:ℝ)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply q).comp measurable_snd)
  exact measurableSet_le (hq.sub (measurable_fst.add_const s)).abs measurable_const

end
end Placement
end SKSharp.Heat
