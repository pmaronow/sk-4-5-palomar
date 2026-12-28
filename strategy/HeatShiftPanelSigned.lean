module
public import HeatCubicPanelSigned
public import HeatShiftPanelClip

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O Z : Type} [MeasurableSpace Z] (D : Trial) {n : ℕ}

omit [MeasurableSpace Z] in
def signedShiftPanel (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : Z → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z→Times) (pNew : Z→ClockLevel) (B : Set ClockLevel) : Z×Times → ℝ :=
  (Prod.snd ⁻¹' goodAssignments R.freeSlots B).indicator (fun z =>
    let u := rootPanelAt a T (Ξ z.1) z.2
    let v := Function.update u p (pNew z.1)
    let f := endpointCubicTest D ht Q id (G z.1) L A
    R.panel w f v-R.panel w f u)

theorem signedShiftPanel_measurable (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (hLw : Measurable w.left) (hRw : Measurable w.right)
    (G : Z → (O → Configuration D.N) → ℝ) (hG : ∀ z,Measurable (fun x => G x z))
    (L : (O → Bool) → ℝ) (hL : ∀ z,|L z|≤1)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (Ξ : Z→Times) (hΞ : Measurable Ξ) (pNew : Z→ClockLevel) (hNew : Measurable pNew) (B : Set ClockLevel) (hB : MeasurableSet B) :
    Measurable (signedShiftPanel D ht Q w G L A a p T R Ξ pNew B) := by
  unfold signedShiftPanel
  have hF := R.panel_family_measurable hLw hRw _
    (endpointCubicTest_measurable D ht Q id measurable_id G hG L hL A)
  have h₀ := rootPanelAt_general_measurable a T Ξ hΞ
  have h₁ := rootPanelAt_shift_measurable a p T Ξ hΞ pNew hNew
  exact ((hF.comp (measurable_fst.prodMk h₁)).sub (hF.comp (measurable_fst.prodMk h₀))).indicator
    ((goodAssignments_measurable R.freeSlots hB).preimage measurable_snd)

omit [MeasurableSpace Z] in
theorem signedShiftPanel_bound (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : Z → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (l₀ : List (Name O×ClockLevel))
    (R : Route (Name O)) (hR : R∈routes a l₀ T) {c M C : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hG : ∀ x z,|G x z|≤C) (hL : ∀ z,|L z|≤1)
    (Ξ : Z→Times) (pNew : Z→ClockLevel) (B : Set ClockLevel) (z : Z×Times) :
    let W := (1+(1+((T.size+2*l₀.length:ℕ):ℝ))*c)^l₀.length
    ‖signedShiftPanel D ht Q w G L A a p T R Ξ pNew B z‖≤2*(W*(cumulantBound A*(C*2^A.card))) := by
  intro W
  have hc₀ := hw.b_nonneg
  have hW (σ : Times) : ‖R.factor w σ‖≤W := by
    rw [R.factor_eq]
    split
    · exact route_coeff_bound hw hR σ
    · rw [norm_zero]
      unfold W
      positivity
  have hP (σ : Times) : ‖R.panel w (endpointCubicTest D ht Q id (G z.1) L A) σ‖≤
      W*(cumulantBound A*(C*2^A.card)) := by
    rw [Route.panel,norm_mul]
    exact mul_le_mul (hW σ) (endpointCubicTest_bound D ht Q id zero_le_two hC (fun x hx => hx) _ (hG z.1) L hL A _)
      (norm_nonneg _) (by unfold W; positivity)
  unfold signedShiftPanel
  by_cases hz : z.2∈goodAssignments R.freeSlots B
  · rw [indicator_of_mem (show z∈Prod.snd ⁻¹' goodAssignments R.freeSlots B from hz)]
    exact (norm_sub_le _ _).trans ((add_le_add (hP _) (hP _)).trans_eq (by ring))
  · rw [indicator_of_notMem (show z∉Prod.snd ⁻¹' goodAssignments R.freeSlots B from hz),norm_zero]
    unfold W
    positivity

theorem signedShiftPanel_apply (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : Z → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Labels) {a p : ClockLevel} {T : CompactTree (Name O)} {l₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a l₀ T)
    {χ : Measure Z} {Ξ : Z→Times} {pNew lo hi : Z→ClockLevel} {e : ℝ}
    (hm : ShiftMotion a p T χ Ξ pNew lo hi e)
    (B : Set ClockLevel) (z : Z×Times) (hz : z.2∈goodAssignments R.freeSlots B)
    (hpoint : ShiftAt a p T (Ξ z.1) (pNew z.1) (lo z.1) (hi z.1)) :
    let u := rootPanelAt a T (Ξ z.1) z.2
    let v := Function.update u p (pNew z.1)
    signedShiftPanel D ht Q w G L A a p T R Ξ pNew B z =
      panelTrialValue D ht Q w R (G z.1) L A v-panelTrialValue D ht Q w R (G z.1) L A u := by
  intro u v
  rw [signedShiftPanel,indicator_of_mem (show z∈Prod.snd ⁻¹' goodAssignments R.freeSlots B from hz)]
  change R.panel w (endpointCubicTest D ht Q id (G z.1) L A) v-
    R.panel w (endpointCubicTest D ht Q id (G z.1) L A) u=_
  obtain ⟨hu,hv,_⟩ := hm.orders z.1 hpoint z.2
  rw [panelEndpoint_eq_trialValue D ht Q w _ L A hR u hu,
    panelEndpoint_eq_trialValue D ht Q w _ L A hR v hv]

end
end SKSharp.Heat.Sites
