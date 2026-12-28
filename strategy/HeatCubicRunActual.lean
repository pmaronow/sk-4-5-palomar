module
public import HeatCubicPanelSigned

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

variable {X : Type}

theorem integrateSlots_rootPanelAt (ν : Measure ClockLevel) (F : Times→ℝ) (a : ClockLevel)
    (T : CompactTree X) (l : List ClockLevel) (hl : ∀ q∈l,q∉insert a T.forkNodes ∧ q≠1) (τ σ : Times) :
    integrateSlots ν (fun σ => F (rootPanelAt a T τ σ)) l σ =
      integrateSlots ν F l (rootPanelAt a T τ σ) := by
  unfold rootPanelAt
  rw [integrateSlots_update ν (fun σ => F (panelAt T τ σ)) l
      (fun h => (hl a h).1 (Finset.mem_insert_self ..)),
    integrateSlots_panelAt ν F T l
      (fun q hq => ⟨fun e => (hl q hq).1 (Finset.mem_insert_of_mem e),(hl q hq).2⟩)]

theorem integral_list_sum {Z Y : Type} [MeasurableSpace Z] (μ : Measure Z) (l : List Y) (F : Y → Z → ℝ)
    (hF : ∀ y∈l,Integrable (F y) μ) :
    Integrable (fun z => (l.map (fun y => F y z)).sum) μ ∧
      (∫ z,(l.map (fun y => F y z)).sum ∂μ)=(l.map (fun y => ∫ z,F y z ∂μ)).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,integral_zero,and_true]
    exact integrable_zero _ _ _
  | cons y l ih =>
    have h := hF y List.mem_cons_self
    obtain ⟨h₀,h₁⟩ := ih (fun z hz => hF z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨h.add h₀,(integral_add h h₀).trans (by rw [h₁])⟩

end
end SKSharp.Heat.Placement

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} (D : Trial) {n : ℕ}

def shiftedProductDifference (ht : 0<D.ρ) (Q : CompactRow n) (G : ℝ → (O → Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O))
    (τ : ℝ → Times) (s h x : ℝ) (σ : Times) : ℝ :=
  let u := rootPanelAt a T (τ x) σ
  let v := Function.update u p (level (x+s+h))
  productResponse D ht Q (G x) L (T.retimeClocks v) A -
    productResponse D ht Q (G x) L (T.retimeClocks u) A

set_option maxHeartbeats 2100000 in
theorem signed_run_panel_movement (ht : 0<D.ρ) (Q : CompactRow n)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hGm : ∀ z,Measurable (fun x => G x z))
    {C : ℝ} (hC : 0≤C) (hG : ∀ x z,|G x z|≤C) (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1)
    (A : Labels) {a p : ClockLevel} {T : CompactTree (Name O)}
    (L₀ : List (Name O×ClockLevel)) (hU : Unused a T L₀) (hTags : L₀.map Prod.fst=tags marks A)
    (hTop : ∀ z∈L₀,z.2≠1)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : ∀ᵐ x ∂χ,x∈Ioc l r)
    (B : Set ClockLevel) (hB : MeasurableSet B) (hB' : ∀ᵐ p ∂freeMeasure D,p∈B) (σ : Times) :
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    (∫ x,|shiftedProductDifference D ht Q G L A a p T τ s h x σ| ∂χ) ≤
      ((routes a L₀ T).map fun R => ∫ x,integrateSlots w.free
        (fun γ => |panelSignedShift D ht Q w G L A a p T R τ l r s h B (x,γ)|)
          R.freeSlots σ ∂χ).sum := by
  intro w
  let J := routes a L₀ T
  let ν := freeMeasure D
  have hFree : w.free=ν := rfl
  have hνFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure w.free := hFree.symm ▸ hνFin
  let F (R : Route (Name O)) := panelSignedShift D ht Q w G L A a p T R τ l r s h B
  let V (R : Route (Name O)) (x : ℝ) := integrateSlots w.free (fun γ => |F R (x,γ)|) R.freeSlots σ
  have hw := CompactWeights.ofFree_bounded D.s (freeMeasure D)
  have hLw := CompactWeights.ofFree_left_measurable D.s (freeMeasure D)
  have hRw := CompactWeights.ofFree_right_measurable D.s (freeMeasure D)
  have hV (R : Route (Name O)) (hR : R∈J) : Integrable (V R) χ := by
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^L₀.length
    let E := 2*(W*(cumulantBound A*(C*2^A.card)))
    have hE : 0≤E := by unfold E W; positivity
    have hF := panelSignedShift_measurable D ht Q w hLw hRw G hGm L hL A a p T R τ hm.measurable l r s h B hB
    have hI := (measurable_integrateSlots_family w.free R.freeSlots (fun z => |F R z|) hF.abs).comp
      ((measurable_id (α := ℝ)).prodMk (measurable_const (a := σ)))
    refine Integrable.of_bound hI.aestronglyMeasurable (w.free.real univ^R.freeSlots.length*E) (.of_forall fun x => ?_)
    refine integrateSlots_norm_le w.free _ _ hE (fun γ => ?_) σ
    rw [Real.norm_eq_abs,abs_abs,←Real.norm_eq_abs]
    exact panelSignedShift_bound D ht Q w G L A a p T L₀ R hR hw hC hG hL τ l r s h B _
  obtain ⟨hI,hEq⟩ := integral_list_sum χ J V hV
  change (∫ x,|shiftedProductDifference D ht Q G L A a p T τ s h x σ| ∂χ)≤_
  rw [←hEq]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hI ?_
  filter_upwards [hχ] with x hx
  let u := rootPanelAt a T (τ x) σ
  let t := level (x+s+h)
  let v := Function.update u p t
  let f := endpointCubicTest D ht Q id (G x) L A
  have hf : TreeTestMeasurable (fun _ : Unit => f) :=
    endpointCubicTest_measurable D ht Q id measurable_id (fun _ : Unit => G x) (fun _ => measurable_const) L hL A
  have hb (V : CompactTree (Name O)) : ‖f V‖≤cumulantBound A*(C*2^A.card) :=
    endpointCubicTest_bound D ht Q id zero_le_two hC (fun _ hx => hx) (G x) (hG x) L hL A V
  obtain ⟨hu,hv,_⟩ := hm.orders x hx σ
  have hRoot : u a=0 := hm.rootPanelAt_root x σ
  have hRoot' : v a=0 := (Function.update_of_ne hm.pivot_ne_root.symm t u).trans hRoot
  have e₀ : (T.retimeClocks u).run w (u a) (L₀.map Prod.fst) f =
      productResponse D ht Q (G x) L (T.retimeClocks u) A := by
    rw [hRoot,hTags]
    exact endpointCubicTest_run D ht Q (G x) L A _ hu.2
  have e₁ : (T.retimeClocks v).run w (v a) (L₀.map Prod.fst) f =
      productResponse D ht Q (G x) L (T.retimeClocks v) A := by
    rw [hRoot',hTags]
    exact endpointCubicTest_run D ht Q (G x) L A _ hv.2
  have hBound := run_retime_panel_difference w hw hLw hRw a T L₀ hU f hf (by positivity) hb u hm.pivot t
  change |productResponse D ht Q (G x) L (T.retimeClocks v) A-
    productResponse D ht Q (G x) L (T.retimeClocks u) A|≤_
  rw [←e₀,←e₁]
  refine hBound.trans_eq ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  have hSlots (q : ClockLevel) (hq : q∈R.freeSlots) : q∉insert a T.forkNodes ∧ q≠1 := by
    refine ⟨freeSlots_disjoint hU hR hq,?_⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
    exact hTop z hz
  let g (γ : Times) := |R.panel w f (Function.update γ p t)-R.panel w f γ|
  change integrateSlots w.free g R.freeSlots u=V R x
  rw [←integrateSlots_rootPanelAt w.free g a T R.freeSlots hSlots (τ x) σ]
  have hb' : ∀ᵐ p ∂w.free,p∈B := by rw [hFree]; exact hB'
  refine integrateSlots_congr_good w.free R.freeSlots hb' _ _ (fun γ hγ => ?_) σ
  rw [show F R (x,γ)=_ from indicator_of_mem (show (x,γ)∈Ioc l r ×ˢ goodAssignments R.freeSlots B from ⟨hx,hγ⟩) _]

end
end SKSharp.Heat.Sites
