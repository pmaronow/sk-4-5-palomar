module
public import HeatCubicPanelMotion

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} (D : Trial) {n : ℕ}

def panelSignedShift (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : ℝ → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (l r s h : ℝ) (B : Set ClockLevel) : ℝ×Times → ℝ :=
  (Ioc l r ×ˢ goodAssignments R.freeSlots B).indicator (fun z =>
    let u := rootPanelAt a T (τ z.1) z.2
    let v := Function.update u p (level (z.1+s+h))
    let f := endpointCubicTest D ht Q id (G z.1) L A
    R.panel w f v-R.panel w f u)

theorem panelSignedShift_measurable (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (hLw : Measurable w.left) (hRw : Measurable w.right)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ z,Measurable (fun x => G x z))
    (L : (O → Bool) → ℝ) (hL : ∀ z,|L z|≤1)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (hτ : Measurable τ) (l r s h : ℝ) (B : Set ClockLevel) (hB : MeasurableSet B) :
    Measurable (panelSignedShift D ht Q w G L A a p T R τ l r s h B) := by
  unfold panelSignedShift
  have hF := R.panel_family_measurable hLw hRw _
    (endpointCubicTest_measurable D ht Q id measurable_id G hG L hL A)
  have h₀ := rootPanelAt_measurable a T τ hτ
  have h₁ := measurable_panel_shift _ h₀ p (fun z : ℝ×Times => z.1+s+h)
    ((measurable_fst.add_const s).add_const h)
  exact ((hF.comp (measurable_fst.prodMk h₁)).sub (hF.comp (measurable_fst.prodMk h₀))).indicator
    (measurableSet_Ioc.prod (goodAssignments_measurable R.freeSlots hB))

theorem panelEndpoint_eq_trialValue (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    {a : ClockLevel} {l : List (Name O×ClockLevel)} {T : CompactTree (Name O)}
    {R : Route (Name O)} (hR : R∈routes a l T) (σ : Times) (hOrd : StrictAt (σ a) (T.retimeClocks σ)) :
    R.panel w (endpointCubicTest D ht Q id G L A) σ=panelTrialValue D ht Q w R G L A σ := by
  unfold panelTrialValue
  rw [panel_eq w _ hR σ hOrd,panel_eq w _ hR σ hOrd]
  by_cases he : StrictAt (σ a) (R.tree.retimeClocks σ)
  · rw [ite_eq_left he,ite_eq_left he]
    simp only [endpointCubicTest,endpointProductMoment_ordered D ht id G A _ he.2,productMoment,id_eq]
  · rw [ite_eq_right he,ite_eq_right he]

theorem panelSignedShift_bound (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : ℝ → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Labels) (a p : ClockLevel) (T : CompactTree (Name O)) (l₀ : List (Name O×ClockLevel))
    (R : Route (Name O)) (hR : R∈routes a l₀ T) {c M C : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hG : ∀ x z,|G x z|≤C) (hL : ∀ z,|L z|≤1)
    (τ : ℝ → Times) (l r s h : ℝ) (B : Set ClockLevel) (z : ℝ×Times) :
    let W := (1+(1+((T.size+2*l₀.length:ℕ):ℝ))*c)^l₀.length
    ‖panelSignedShift D ht Q w G L A a p T R τ l r s h B z‖≤2*(W*(cumulantBound A*(C*2^A.card))) := by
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
  unfold panelSignedShift
  by_cases hz : z∈Ioc l r ×ˢ goodAssignments R.freeSlots B
  · rw [indicator_of_mem hz]
    exact (norm_sub_le _ _).trans ((add_le_add (hP _) (hP _)).trans_eq (by ring))
  · rw [indicator_of_notMem hz,norm_zero]
    unfold W
    positivity

theorem panelSignedShift_apply (ht : 0<D.ρ) (Q : CompactRow n) (w : CompactWeights)
    (G : ℝ → (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Labels) {a p : ClockLevel} {T : CompactTree (Name O)} {l₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a l₀ T)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (B : Set ClockLevel) (z : ℝ×Times) (hz : z∈Ioc l r ×ˢ goodAssignments R.freeSlots B) :
    let u := rootPanelAt a T (τ z.1) z.2
    let v := Function.update u p (level (z.1+s+h))
    panelSignedShift D ht Q w G L A a p T R τ l r s h B z =
      panelTrialValue D ht Q w R (G z.1) L A v-panelTrialValue D ht Q w R (G z.1) L A u := by
  intro u v
  rw [panelSignedShift,indicator_of_mem hz]
  change R.panel w (endpointCubicTest D ht Q id (G z.1) L A) v-
    R.panel w (endpointCubicTest D ht Q id (G z.1) L A) u=_
  obtain ⟨hu,hv,_⟩ := hm.orders z.1 hz.1 z.2
  rw [panelEndpoint_eq_trialValue D ht Q w _ L A hR u hu,
    panelEndpoint_eq_trialValue D ht Q w _ L A hR v hv]

end
end SKSharp.Heat.Sites
