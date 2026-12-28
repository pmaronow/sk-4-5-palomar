module
public import HeatCubicPanelClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree

variable {X : Type}

def panelAwaySet (a p : ClockLevel) (T : CompactTree X) (R : Route X)
    (τ : ℝ → Times) (s h δ : ℝ) : Set (ℝ×Times) :=
  {z | z.1 ∉ nearAnySlot R.freeSlots z.2 s δ ∧
    StrictAt (panelAt T (τ z.1) z.2 a) (R.tree.retimeClocks (panelAt T (τ z.1) z.2)) ∧
    let v := Function.update (panelAt T (τ z.1) z.2) p (level (z.1+s+h))
    StrictAt (v a) (R.tree.retimeClocks v)}

theorem measurable_panel_shift {Z : Type} [MeasurableSpace Z] (f : Z → Times) (hf : Measurable f)
    (p : ClockLevel) (g : Z → ℝ) (hg : Measurable g) :
    Measurable (fun z => Function.update (f z) p (level (g z))) :=
  (measurable_update' (a := p)).comp (hf.prodMk (level_mono.measurable.comp hg))

theorem panelAwaySet_measurable (a p : ClockLevel) (T : CompactTree X) (R : Route X)
    (τ : ℝ → Times) (hτ : Measurable τ) (s h δ : ℝ) :
    MeasurableSet (panelAwaySet a p T R τ s h δ) := by
  have h₀ := panelAt_measurable T τ hτ
  have h₁ := measurable_panel_shift _ h₀ p (fun z : ℝ×Times => z.1+s+h)
    ((measurable_fst.add_const s).add_const h)
  exact (nearAnySlot_joint_measurable R.freeSlots s δ).compl.inter
    (((measurableSet_strictAt a R.tree).preimage h₀).inter
      ((measurableSet_strictAt a R.tree).preimage h₁))

end
end SKSharp.Heat.Placement

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial)

omit [Fintype O] in
def panelClippedShift (ht : 0<D.ρ) (b : ℝ) (G : ℝ → (O → Configuration D.N) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (s h δ : ℝ) : ℝ×Times → ℝ :=
  (panelAwaySet a p T R τ s h δ).indicator (fun z =>
    let u := panelAt T (τ z.1) z.2
    let v := Function.update u p (level (z.1+s+h))
    endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks v) -
      endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks u))

omit [Fintype O] in
theorem panelClippedShift_measurable (ht : 0<D.ρ) (b : ℝ) (G : ℝ → (O → Configuration D.N) → ℝ)
    (hG : ∀ z,Measurable (fun x => G x z))
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (hτ : Measurable τ) (s h δ : ℝ) :
    Measurable (panelClippedShift D ht b G A a p T R τ s h δ) := by
  have hClip : Continuous (SKUpper.clip b) := continuous_const.max (continuous_const.min continuous_id)
  have hF := times_family_eval _ (endpointProductMoment_measurable D ht _ hClip.measurable G hG A) R.tree
  have h₀ := panelAt_measurable T τ hτ
  have h₁ := measurable_panel_shift _ h₀ p (fun z : ℝ×Times => z.1+s+h)
    ((measurable_fst.add_const s).add_const h)
  unfold panelClippedShift
  exact ((hF.comp (measurable_fst.prodMk h₁)).sub (hF.comp (measurable_fst.prodMk h₀))).indicator
    (panelAwaySet_measurable a p T R τ hτ s h δ)

omit [Fintype O] in
theorem panelClippedShift_apply (ht : 0<D.ρ) (b : ℝ) (G : ℝ → (O → Configuration D.N) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (s h δ : ℝ) (z : ℝ×Times) (hz : z∈panelAwaySet a p T R τ s h δ) :
    let u := panelAt T (τ z.1) z.2
    let v := Function.update u p (level (z.1+s+h))
    panelClippedShift D ht b G A a p T R τ s h δ z =
      truncatedProductMoment D ht b (G z.1) A (R.tree.retimeClocks v) -
      truncatedProductMoment D ht b (G z.1) A (R.tree.retimeClocks u) := by
  intro u v
  rw [panelClippedShift,indicator_of_mem hz]
  change endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks v) -
    endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks u)=_
  rw [endpointProductMoment_ordered D ht _ _ A _ (show (R.tree.retimeClocks v).orderedForks from hz.2.2.2),
    endpointProductMoment_ordered D ht _ _ A _ (show (R.tree.retimeClocks u).orderedForks from hz.2.1.2)]
  rfl

omit [Fintype O] in
theorem panelClippedShift_bound (ht : 0<D.ρ) {b C : ℝ} (hb : 0≤b) (hC : 0≤C)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (s h δ : ℝ) (z : ℝ×Times) :
    ‖panelClippedShift D ht b G A a p T R τ s h δ z‖≤2*(C*2^A.card) := by
  unfold panelClippedShift
  by_cases hz : z∈panelAwaySet a p T R τ s h δ
  · rw [indicator_of_mem hz]
    have hclip (x : ℝ) (hx : |x|≤2) : |SKUpper.clip b x|≤2 := (clip_abs_le_input hb).trans hx
    exact (norm_sub_le _ _).trans ((add_le_add
      (endpointProductMoment_bound D ht _ zero_le_two hC hclip _ (hG z.1) _ _)
      (endpointProductMoment_bound D ht _ zero_le_two hC hclip _ (hG z.1) _ _)).trans_eq
      (by ring))
  · rw [indicator_of_notMem hz,norm_zero]
    positivity

end
end SKSharp.Heat.Sites
