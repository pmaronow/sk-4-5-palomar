module
public import HeatTwoPanel
public import HeatCubicPrescribedPanel

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames Spine

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1700000 in
theorem productMoment_quadratic_profile_bound (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    {C m : ℝ} (hC : 0≤C) (hm : 0 ≤ m) (G : (O → Configuration D.N) → ℝ) (hG : ∀ z,|G z|≤C)
    (A : Labels) (hA : A.card=2)
    {a : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a L₀ T) (hNames : R.tree.labels=(active (O := O) A).val)
    (σ γ : Times) (hTop : γ 1=1) (hOrd : (R.tree.retimeClocks γ).orderedForks)
    (hAgree : ∀ q∈R.freeSlots,γ q=σ q)
    (hLocal : ∀ q∈T.forkNodes,evenReplicaCharge D 1 (γ q) ≤ m) :
    |productMoment D hρ.1 G A (R.tree.retimeClocks γ)|≤C*(∑ i∈A,panelSecondCharge D R m i σ) := by
  let U := R.tree.retimeClocks γ
  have hT : U.labels=(active (O := O) A).val := by simpa only [U,CompactTree.retime_labels] using hNames
  have hNE : A.Nonempty := Finset.card_pos.mp (by rw [hA]; decide)
  have h := productMoment_abs_le_replicaPowers D hn hN hρ clock hν G hC hG U hOrd hT hNE
  rw [hA] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hC)
  unfold productReplicaPower
  by_cases hshare : R.tree.shareLeaf (mark i false) (mark i true)
  · rw [ite_eq_left ((retime_shareLeaf γ _ _ _).mpr hshare)]
    exact panelSecondCharge_nonneg D R hm i σ
  let q := R.tree.sharedLevel (mark i false) (mark i true)
  have hq : q∈R.tree.forkNodes := CompactTree.sharedLevel_mem
    (hNames.symm ▸ (active A).nodup)
    (hNames ▸ (active_mark A i false).mpr hi) (hNames ▸ (active_mark A i true).mpr hi) hshare
  rw [ite_eq_right (fun h => hshare ((retime_shareLeaf γ _ _ _).mp h))]
  have hEq : replicaMoment D (U.sharedLevel (mark i false) (mark i true)) 1 2=
      evenReplicaCharge D 1 (γ q) := by
    rw [show U.sharedLevel (mark i false) (mark i true)=γ q from retime_sharedLevel γ hTop _ _ _]
    unfold replicaMoment evenReplicaCharge
    simp only [div_one,Nat.mul_one]
    apply integral_congr_ae
    exact .of_forall fun _ => sq_abs _
  rw [hEq]
  unfold panelSecondCharge
  by_cases hq' : q∈R.freeSlots
  · rw [ite_eq_left hq',hAgree q hq']
  · rw [ite_eq_right hq']
    exact hLocal q (((route_has_slot hR q).mp hq).resolve_left hq')

omit [Fintype O] in
theorem panelCoefficient_cap (Q : CompactRow n) (a₀ b₀ : O) (A : Labels)
    {a : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a L₀ T) (γ : Times) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^L₀.length
    |panelCoefficient D Q a₀ b₀ A R γ|≤W*cumulantBound A := by
  intro W
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hW : |R.multiplier (CompactWeights.ofFree D.s (freeMeasure D)) γ|≤W := by
    rw [←Real.norm_eq_abs]
    exact route_coeff_bound (CompactWeights.ofFree_bounded _ _) hR γ
  unfold panelCoefficient
  rw [abs_mul]
  exact mul_le_mul hW (abs_scalarFactor Q D.profile.val (pair a₀ b₀)
    (fun z => (pair_abs a₀ b₀ z).le) A _) (abs_nonneg _) (by unfold W; positivity)

omit [Fintype O] in
def pairMovementShift (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : ℝ → (O → Configuration D.N) → ℝ) (i j : ℕ) (a p : ClockLevel)
    (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (l r s h : ℝ) (B : Set ClockLevel) : ℝ×Times→ℝ :=
  (Ioc l r ×ˢ goodAssignments R.freeSlots B).indicator (fun z =>
    pairMovement D ht Q a₀ b₀ (G z.1) R i j p (level (z.1+s+h)) (rootPanelAt a T (τ z.1) z.2))

omit [Fintype O] in
def pairMovementResidual (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : ℝ → (O → Configuration D.N) → ℝ) (i j : ℕ) (a p : ClockLevel)
    (T : CompactTree (Name O)) (R : Route (Name O))
    (τ : ℝ → Times) (l r s h : ℝ) (B : Set ClockLevel) : ℝ×Times→ℝ :=
  fun z => panelSignedShift D ht Q (.ofFree D.s (freeMeasure D)) G (pair a₀ b₀) {i,j} a p T R τ l r s h B z -
    pairMovementShift D ht Q a₀ b₀ G i j a p T R τ l r s h B z

omit [Fintype O] in
theorem pairMovementResidual_exact (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : ℝ → (O → Configuration D.N) → ℝ) (i j : ℕ)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    {R : Route (Name O)} (hR : R∈routes a L₀ T)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (B : Set ClockLevel) (z : ℝ×Times) (hz : z∈Ioc l r ×ˢ goodAssignments R.freeSlots B) :
    let u := rootPanelAt a T (τ z.1) z.2
    let v := Function.update u p (level (z.1+s+h))
    let a₁ := StrictAt (u a) (R.tree.retimeClocks u)
    let a₂ := StrictAt (v a) (R.tree.retimeClocks v)
    let c₁ := panelCoefficient D Q a₀ b₀ {i,j} R u
    let c₂ := panelCoefficient D Q a₀ b₀ {i,j} R v
    let f₁ := productMoment D ht (G z.1) {i,j} (R.tree.retimeClocks u)
    let f₂ := productMoment D ht (G z.1) {i,j} (R.tree.retimeClocks v)
    pairMovementResidual D ht Q a₀ b₀ G i j a p T R τ l r s h B z =
      if a₁ then (if a₂ then (c₂-c₁)*f₁ else -(c₁*f₁)) else if a₂ then c₂*f₂ else 0 := by
  intro u v h₁ h₂ C₁ C₂ F₁ F₂
  have ha : u a=0 := hm.rootPanelAt_root z.1 z.2
  have ha' : v a=0 := (Function.update_of_ne hm.pivot_ne_root.symm ..).trans ha
  have he₀ : StrictAt 0 (R.tree.retimeClocks u) ↔ h₁ := by unfold h₁; rw [ha]
  have he₁ : StrictAt 0 (R.tree.retimeClocks v) ↔ h₂ := by unfold h₂; rw [ha']
  obtain ⟨hu,hv,_⟩ := hm.orders z.1 hz.1 z.2
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have e₀ :
      panelTrialValue D ht Q w R (G z.1) (pair a₀ b₀) {i,j} u=if h₁ then C₁*F₁ else 0 := by
    unfold panelTrialValue
    rw [panel_eq w _ hR u hu]
    simp only [h₁,C₁,F₁,panelCoefficient,mul_assoc,w]
  have e₁ :
      panelTrialValue D ht Q w R (G z.1) (pair a₀ b₀) {i,j} v=if h₂ then C₂*F₂ else 0 := by
    unfold panelTrialValue
    rw [panel_eq w _ hR v hv]
    simp only [h₂,C₂,F₂,panelCoefficient,mul_assoc,w]
  unfold pairMovementResidual pairMovementShift
  rw [panelSignedShift_apply D ht Q w G _ _ hR hm B z hz,indicator_of_mem hz]
  change panelTrialValue D ht Q w R (G z.1) (pair a₀ b₀) {i,j} v-
    panelTrialValue D ht Q w R (G z.1) (pair a₀ b₀) {i,j} u-
    (if StrictAt 0 (R.tree.retimeClocks u)∧StrictAt 0 (R.tree.retimeClocks v) then C₂*(F₂-F₁) else 0)=_
  rw [e₀,e₁,he₀,he₁]
  by_cases b₁ : h₁ <;> by_cases b₂ : h₂ <;> (simp [b₁,b₂]; try ring)

end
end SKSharp.Heat.Sites
