module
public import HeatShiftPanelPrice
public import HeatShiftMotion

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

variable {Z X : Type} [MeasurableSpace Z]

def shiftAwaySet (a p : ClockLevel) (T : CompactTree X) (R : Route X)
    (Ξ : Z→Times) (t lo hi : Z→ClockLevel) : Set (Z×Times) :=
  {z | ¬shiftNear R.freeSlots z.2 (lo z.1) (hi z.1) ∧
    let u := rootPanelAt a T (Ξ z.1) z.2
    let v := Function.update u p (t z.1)
    StrictAt (u a) (R.tree.retimeClocks u) ∧ StrictAt (v a) (R.tree.retimeClocks v)}

theorem rootPanelAt_general_measurable (a : ClockLevel) (T : CompactTree X) (Ξ : Z→Times)
    (hΞ : Measurable Ξ) :
    Measurable (fun z : Z×Times => rootPanelAt a T (Ξ z.1) z.2) :=
  (panelAt_measurable T Ξ hΞ).comp (measurable_fst.prodMk ((measurable_update' (a := a)).comp
    (measurable_snd.prodMk measurable_const)))

theorem rootPanelAt_shift_measurable (a p : ClockLevel) (T : CompactTree X) (Ξ : Z→Times)
    (hΞ : Measurable Ξ) (t : Z→ClockLevel) (ht : Measurable t) :
    Measurable (fun z : Z×Times => Function.update (rootPanelAt a T (Ξ z.1) z.2) p (t z.1)) :=
  (measurable_update' (a := p)).comp ((rootPanelAt_general_measurable a T Ξ hΞ).prodMk (ht.comp measurable_fst))

theorem shiftAwaySet_measurable (a p : ClockLevel) (T : CompactTree X) (R : Route X) (Ξ : Z→Times)
    (hΞ : Measurable Ξ) (t lo hi : Z→ClockLevel) (ht : Measurable t) (hl : Measurable lo) (hh : Measurable hi) :
    MeasurableSet (shiftAwaySet a p T R Ξ t lo hi) :=
  (shiftNear_measurable R.freeSlots lo hi hl hh).compl.inter
    (((measurableSet_strictAt a R.tree).preimage (rootPanelAt_general_measurable a T Ξ hΞ)).inter
      ((measurableSet_strictAt a R.tree).preimage (rootPanelAt_shift_measurable a p T Ξ hΞ t ht)))

end
end SKSharp.Heat.Placement

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] (D : Trial)

omit [Fintype O] in
def clippedShiftPanel (ht : 0<D.ρ) (b : ℝ) (G : Z → (O → Configuration D.N) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z → Times) (pNew lo hi : Z→ClockLevel) : Z×Times → ℝ :=
  (shiftAwaySet a p T R Ξ pNew lo hi).indicator (fun z =>
    let u := rootPanelAt a T (Ξ z.1) z.2
    let v := Function.update u p (pNew z.1)
    endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks v) -
      endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks u))

omit [Fintype O] in
theorem clippedShiftPanel_measurable (ht : 0<D.ρ) (b : ℝ) (G : Z → (O → Configuration D.N) → ℝ)
    (hG : ∀ z,Measurable (fun x => G x z))
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z → Times) (hΞ : Measurable Ξ) (pNew lo hi : Z→ClockLevel)
    (hpNew : Measurable pNew) (hLo : Measurable lo) (hHi : Measurable hi) :
    Measurable (clippedShiftPanel D ht b G A a p T R Ξ pNew lo hi) := by
  have hClip : Continuous (SKUpper.clip b) := continuous_const.max (continuous_const.min continuous_id)
  have hF := times_family_eval _ (endpointProductMoment_measurable D ht _ hClip.measurable G hG A) R.tree
  have h₀ := rootPanelAt_general_measurable a T Ξ hΞ
  have h₁ := rootPanelAt_shift_measurable a p T Ξ hΞ pNew hpNew
  unfold clippedShiftPanel
  exact ((hF.comp (measurable_fst.prodMk h₁)).sub (hF.comp (measurable_fst.prodMk h₀))).indicator
    (shiftAwaySet_measurable a p T R Ξ hΞ pNew lo hi hpNew hLo hHi)

omit [Fintype O] [MeasurableSpace Z] in
theorem clippedShiftPanel_apply (ht : 0<D.ρ) (b : ℝ) (G : Z → (O → Configuration D.N) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z → Times) (pNew lo hi : Z→ClockLevel) (z : Z×Times) (hz : z∈shiftAwaySet a p T R Ξ pNew lo hi) :
    let u := rootPanelAt a T (Ξ z.1) z.2
    let v := Function.update u p (pNew z.1)
    clippedShiftPanel D ht b G A a p T R Ξ pNew lo hi z =
      truncatedProductMoment D ht b (G z.1) A (R.tree.retimeClocks v) -
      truncatedProductMoment D ht b (G z.1) A (R.tree.retimeClocks u) := by
  intro u v
  rw [clippedShiftPanel,indicator_of_mem hz]
  change endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks v) -
    endpointProductMoment D ht (SKUpper.clip b) (G z.1) A (R.tree.retimeClocks u)=_
  rw [endpointProductMoment_ordered D ht _ _ A _ (show (R.tree.retimeClocks v).orderedForks from hz.2.2.2),
    endpointProductMoment_ordered D ht _ _ A _ (show (R.tree.retimeClocks u).orderedForks from hz.2.1.2)]
  rfl

omit [Fintype O] [MeasurableSpace Z] in
theorem clippedShiftPanel_bound (ht : 0<D.ρ) {b C : ℝ} (hb : 0≤b) (hC : 0≤C)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z → Times) (pNew lo hi : Z→ClockLevel) (z : Z×Times) :
    ‖clippedShiftPanel D ht b G A a p T R Ξ pNew lo hi z‖≤2*(C*2^A.card) := by
  unfold clippedShiftPanel
  by_cases hz : z∈shiftAwaySet a p T R Ξ pNew lo hi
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
