module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open SKSharp SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Low
open MeasureTheory Set Filter
open scoped Classical

mutual
  private theorem fork_image_tree {X : Type} (g : ClockLevel → ClockLevel) :
      (T : CompactTree X) → (T.retimeClocks g).forkNodes = T.forkNodes.image g
    | .leaf _ => by simp [CompactTree.retimeClocks, CompactTree.forkNodes]
    | .fork q cs => by
      simp only [CompactTree.retimeClocks, CompactTree.forkNodes,
        fork_image_forest g cs, Finset.image_insert]

  private theorem fork_image_forest {X : Type} (g : ClockLevel → ClockLevel) :
      (cs : CompactForest X) →
        CompactTree.forestForkNodes (cs.retimeClocks g) =
          (CompactTree.forestForkNodes cs).image g
    | .nil => by simp [CompactForest.retimeClocks, CompactTree.forestForkNodes]
    | .cons T ts => by
      simp only [CompactForest.retimeClocks, CompactTree.forestForkNodes,
        fork_image_tree g T, fork_image_forest g ts, Finset.image_union]
end

private noncomputable def gateFn {O : Type} [Fintype O] (D : SKUpper.Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (G : (O → QuantitativePaper.Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (A : Cavity.Labels) (T : CompactTree (MarkedNames.Name O)) :
    CompactTree (MarkedNames.Name O) → ℝ := fun U =>
  if (∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∉
      T.forkNodes) then
    endpointCubicTest D ht Q id G L A U else 0

private theorem endpoint_zero {O : Type} {n : ℕ} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (G : (O → QuantitativePaper.Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (A : Cavity.Labels) (T : CompactTree (MarkedNames.Name O))
    {i : ℕ} (hi : i ∈ A)
    (hs : T.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true)) :
    endpointCubicTest D ht Q id G L A T = 0 := by
  obtain ⟨t, c, rfl⟩ : ∃ (t : CompactShape (MarkedNames.Name O)) (c : CompactShape.clocks t),
      CompactShape.realize t c = T := ⟨_, _, CompactShape.realize_shapeOf T⟩
  have h0 : ∀ w, id (markedFluctuation D i (CompactShape.realize t c) w) = 0 := by
    intro w
    simp [markedFluctuation, hs]
  have hz : ∀ z, productEndpointFamily D id G A t c z = 0 := by
    intro z
    simp only [productEndpointFamily]
    rw [Finset.prod_eq_zero hi (h0 _), mul_zero]
  unfold endpointCubicTest endpointProductMoment
  rw [endpointValue_realize]
  simp only [hz, integral_zero, mul_zero]

private theorem pair_abs_le {O : Type} (a b : O) (w : O → Bool) : |pair a b w| ≤ 1 := by
  have h : ∀ s : Bool, |Paper.spinSign s| ≤ 1 := by
    intro s
    cases s <;> norm_num [Paper.spinSign]
  unfold pair
  rw [abs_mul]
  calc |Paper.spinSign (w a)| * |Paper.spinSign (w b)| ≤ 1 * 1 :=
        mul_le_mul (h _) (h _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem integrateSlots_zero_fn (ν : Measure ClockLevel) (l : List ClockLevel)
    (σ : Times) : integrateSlots ν (fun _ => (0:ℝ)) l σ = 0 := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih => simp only [integrateSlots, ih, integral_zero]

private theorem gate_bound {O : Type} [Fintype O] (D : SKUpper.Trial) (ht : 0 < D.ρ) {n : ℕ}
    (Q : CompactRow n) (G : (O → QuantitativePaper.Configuration D.N) → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hG : ∀ z, |G z| ≤ C) (L : (O → Bool) → ℝ) (hL : ∀ z, |L z| ≤ 1)
    (A : Cavity.Labels) (T : CompactTree (MarkedNames.Name O)) :
    ∀ V, ‖gateFn D ht Q G L A T V‖ ≤ |cumulantBound A * (C * 2 ^ A.card)| := by
  intro V
  unfold gateFn
  split_ifs
  · exact (endpointCubicTest_bound D ht Q id zero_le_two hC (fun _ hx => hx) G hG L hL A V).trans
      (le_abs_self _)
  · rw [norm_zero]
    exact abs_nonneg _

private theorem gate_measurable {O : Type} [Fintype O] (D : SKUpper.Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (G : (O → QuantitativePaper.Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (hL : ∀ z, |L z| ≤ 1) (A : Cavity.Labels)
    (T : CompactTree (MarkedNames.Name O)) :
    TreeTestMeasurable (fun _ : Unit => gateFn D ht Q G L A T) := by
  intro t
  have hE := (endpointCubicTest_measurable (Z := Unit) D ht Q id measurable_id
    (fun _ : Unit => G) (fun _ => measurable_const) L hL A) t
  have := CompactShape.clockBorel t
  have hsl : ∀ x y : MarkedNames.Name O,
      Measurable fun p : Unit × CompactShape.clocks t =>
        (CompactShape.realize t p.2).sharedLevel x y := fun x y =>
    (CompactShape.continuous_sharedLevel x y t).measurable.comp measurable_snd
  have hS : MeasurableSet {p : Unit × CompactShape.clocks t |
      ∀ i ∈ A, (CompactShape.realize t p.2).sharedLevel (MarkedNames.mark i false)
        (MarkedNames.mark i true) ∉ T.forkNodes} := by
    have hEq : {p : Unit × CompactShape.clocks t |
        ∀ i ∈ A, (CompactShape.realize t p.2).sharedLevel (MarkedNames.mark i false)
          (MarkedNames.mark i true) ∉ T.forkNodes} =
        ⋂ i ∈ A, (fun p : Unit × CompactShape.clocks t =>
          (CompactShape.realize t p.2).sharedLevel (MarkedNames.mark i false)
            (MarkedNames.mark i true)) ⁻¹' ((T.forkNodes : Set ClockLevel))ᶜ := by
      ext p
      simp
    rw [hEq]
    exact Finset.measurableSet_biInter A fun i _ =>
      hsl _ _ (Finset.measurableSet _).compl
  simp only [gateFn]
  exact Measurable.ite hS hE measurable_const

private theorem route_gate {O : Type} [Fintype O] (D : SKUpper.Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (G : (O → QuantitativePaper.Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (A : Cavity.Labels) (T₀ : CompactTree (MarkedNames.Name O))
    (σ : Times) (hσ1 : σ 1 = 1) (q : ClockLevel)
    (l : List (MarkedNames.Name O × ClockLevel)) (R : Route (MarkedNames.Name O))
    (hR : R ∈ routes q l T₀) (hlab : R.tree.labels = (MarkedNames.active A).val)
    (hT1 : (1 : ClockLevel) ∉ R.freeSlots) (hν : ∀ p, SKUpper.freeMeasure D {p} = 0) :
    integrateSlots (SKUpper.freeMeasure D)
        (R.panel (CompactWeights.ofFree D.s (SKUpper.freeMeasure D))
          (gateFn D ht Q G L A (T₀.retimeClocks σ))) R.freeSlots σ =
      if CubicFresh A R then
        integrateSlots (SKUpper.freeMeasure D)
          (R.panel (CompactWeights.ofFree D.s (SKUpper.freeMeasure D))
            (endpointCubicTest D ht Q id G L A)) R.freeSlots σ
      else 0 := by
  have hnd : R.tree.labels.Nodup := by
    rw [hlab]
    exact Finset.nodup _
  have hmemL : ∀ i ∈ A, MarkedNames.mark i false ∈ R.tree.labels ∧
      MarkedNames.mark i true ∈ R.tree.labels := by
    intro i hi
    rw [hlab]
    exact ⟨Finset.mem_val.mpr ((MarkedNames.active_mark A i false).mpr hi),
      Finset.mem_val.mpr ((MarkedNames.active_mark A i true).mpr hi)⟩
  split_ifs with hfr
  · refine SlotsAE.integrateSlots_congr R.freeSlots σ ?_
    have hav : ∀ i ∈ A.toList, SlotsAE (SKUpper.freeMeasure D)
        (fun τ => ∀ f ∈ T₀.forkNodes.toList,
          τ (R.tree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) ≠ σ f)
        R.freeSlots σ := by
      intro i hi
      have hiA : i ∈ A := Finset.mem_toList.mp hi
      exact SlotsAE.forall_list (T₀.forkNodes.toList) R.freeSlots σ
        (fun τ f => τ (R.tree.sharedLevel (MarkedNames.mark i false)
          (MarkedNames.mark i true)) ≠ σ f)
        (fun f _ => SlotsAE.avoid_fixed hν R.freeSlots σ _ _ (hfr i hiA))
    have hall := SlotsAE.forall_list A.toList R.freeSlots σ
      (fun τ i => ∀ f ∈ T₀.forkNodes.toList,
        τ (R.tree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) ≠ σ f) hav
    have hboth := SlotsAE.and R.freeSlots σ hall (SlotsAE.eq_on_untouched R.freeSlots σ 1 hT1)
    refine SlotsAE.mono R.freeSlots σ hboth ?_
    rintro τ ⟨hτ, h1⟩
    unfold Route.panel
    congr 1
    unfold gateFn
    have hok : ∀ i ∈ A, (R.tree.retimeClocks τ).sharedLevel (MarkedNames.mark i false)
        (MarkedNames.mark i true) ∉ (T₀.retimeClocks σ).forkNodes := by
      intro i hi hmem
      rw [CompactTree.retime_sharedLevel τ (h1.trans hσ1) _ _ _, fork_image_tree σ T₀] at hmem
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp hmem
      exact hτ i (Finset.mem_toList.mpr hi) f (Finset.mem_toList.mpr hf) hfe.symm
    split_ifs
    simp_all
  · obtain ⟨i, hi, hni⟩ : ∃ i ∈ A, R.tree.sharedLevel (MarkedNames.mark i false)
        (MarkedNames.mark i true) ∉ R.freeSlots := by
      by_contra hc
      apply hfr
      intro i hi
      by_contra hni
      exact hc ⟨i, hi, hni⟩
    have hz : SlotsAE (SKUpper.freeMeasure D)
        (fun τ => Route.panel (CompactWeights.ofFree D.s (SKUpper.freeMeasure D))
          (gateFn D ht Q G L A (T₀.retimeClocks σ)) R τ = 0) R.freeSlots σ := by
      by_cases hmem : R.tree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)
          ∈ T₀.forkNodes
      · have h := SlotsAE.and R.freeSlots σ
          (SlotsAE.eq_on_untouched (ν := SKUpper.freeMeasure D) R.freeSlots σ _ hni)
          (SlotsAE.eq_on_untouched (ν := SKUpper.freeMeasure D) R.freeSlots σ 1 hT1)
        refine SlotsAE.mono R.freeSlots σ h ?_
        rintro τ ⟨h1, h2⟩
        unfold Route.panel gateFn
        have hbad : ¬ (∀ k ∈ A, (R.tree.retimeClocks τ).sharedLevel (MarkedNames.mark k false)
            (MarkedNames.mark k true) ∉ (T₀.retimeClocks σ).forkNodes) := by
          intro hok
          apply hok i hi
          rw [CompactTree.retime_sharedLevel τ (h2.trans hσ1) _ _ _, fork_image_tree σ T₀, h1]
          exact Finset.mem_image.mpr ⟨_, hmem, rfl⟩
        split_ifs
        exact mul_zero _
      · have hsh : R.tree.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true) := by
          by_contra hns
          have hmemR := CompactTree.sharedLevel_mem hnd (hmemL i hi).1 (hmemL i hi).2 hns
          rcases (route_has_slot hR _).mp hmemR with h | h
          · exact hni h
          · exact hmem h
        refine SlotsAE.mono R.freeSlots σ
          (SlotsAE.eq_on_untouched (ν := SKUpper.freeMeasure D) R.freeSlots σ _ hni) ?_
        intro τ _
        unfold Route.panel gateFn
        have hzero := endpoint_zero D ht Q G L A (R.tree.retimeClocks τ) hi
          ((CompactTree.retime_shareLeaf τ _ _ _).mpr hsh)
        split_ifs <;> simp [hzero]
    have hz' := SlotsAE.integrateSlots_congr R.freeSlots σ (G := fun _ => (0:ℝ)) hz
    exact hz'.trans (integrateSlots_zero_fn _ _ _)

public theorem CubicGate : SKSharp.Low.CubicGateStatement := by
  intro hN P X O _ a b G p q bs slots A hA H σ hAss
  have hn2 := X.hn
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure X.D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hfin' : IsFiniteMeasure (CompactWeights.ofFree X.D.s (SKUpper.freeMeasure X.D)).free :=
    hfin
  have hν : ∀ r, SKUpper.freeMeasure X.D {r} = 0 :=
    (hN.1 X.D (X.n - 1) (by omega) (by rw [X.hN]; omega) X.ht X.hc X.mass).2.2.1
  have hL : ∀ z : O → Bool, |pair a b z| ≤ 1 := fun z => pair_abs_le a b z
  obtain ⟨C, hC0, hCb⟩ := finite_bound G
  have hT' : ((historyTree a b p bs).retimeClocks σ).orderedForks := hAss.strict.2
  have e1 : X.cubicRun a b G A ((historyTree a b p bs).retimeClocks σ) =
      CompactTree.run X.cubicWeights 0 (Cavity.tags MarkedNames.marks A)
        ((historyTree a b p bs).retimeClocks σ)
        (gateFn X.D X.ht.1 X.Q G (pair a b) A ((historyTree a b p bs).retimeClocks σ)) := by
    unfold SKSharp.Low.Sample.cubicRun
    refine Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ hT' _ _
      (fun U ho _ _ => ?_)
    unfold gateFn
    split_ifs with h
    · simp only [endpointCubicTest, endpointProductMoment_ordered X.D X.ht.1 id G A U ho,
        productMoment, id_eq]
    · rfl
  have e2 := run_panels (CompactWeights.ofFree_bounded X.D.s (SKUpper.freeMeasure X.D))
    (CompactWeights.ofFree_left_measurable X.D.s (SKUpper.freeMeasure X.D))
    (CompactWeights.ofFree_right_measurable X.D.s (SKUpper.freeMeasure X.D))
    (f := gateFn X.D X.ht.1 X.Q G (pair a b) A ((historyTree a b p bs).retimeClocks σ))
    (gate_measurable X.D X.ht.1 X.Q G (pair a b) hL A _)
    (abs_nonneg _) (gate_bound X.D X.ht.1 X.Q G hC0 hCb (pair a b) hL A _)
    H.fresh σ
  rw [hAss.start, H.tags_eq] at e2
  rw [e1]
  refine e2.trans (congrArg List.sum (List.map_congr_left fun R hR => ?_))
  exact route_gate X.D X.ht.1 X.Q G (pair a b) A _ σ hAss.top q slots R hR
    (H.route_labels hR) (H.route_top hR) hν

end SKSharp.Lower.Proofs
