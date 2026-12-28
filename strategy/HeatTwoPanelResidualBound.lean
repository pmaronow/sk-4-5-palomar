module
public import HeatTwoPanelResidualPoint

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2400000 in
theorem pairMovementResidual_point_bound (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (a₀ b₀ : O) {i j : ℕ} (hij : i≠j)
    {C m Δ : ℝ} (hC : 0≤C) (hm₂ : 0 ≤ m) (hΔ : 0≤Δ)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    (hU : Unused a T L₀) {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) {i,j}).val)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (B : Set ClockLevel)
    (hLocal : ∀ x∈Ioc l r,∀ q∈T.forkNodes,evenReplicaCharge D 1 (τ x q) ≤ m ∧
      evenReplicaCharge D 1 (Function.update (τ x) p (level (x+s+h)) q) ≤ m)
    (hCoef : ∀ x∈Ioc l r,∀ σ : Times,
      let u := rootPanelAt a T (τ x) σ
      let v := Function.update u p (level (x+s+h))
      StrictAt (u a) (R.tree.retimeClocks u) → StrictAt (v a) (R.tree.retimeClocks v) →
      |panelCoefficient D Q a₀ b₀ {i,j} R v-panelCoefficient D Q a₀ b₀ {i,j} R u|≤Δ)
    (x : ℝ) (σ : Times) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^L₀.length
    let K := W*cumulantBound {i,j}
    |pairMovementResidual D hρ.1 Q a₀ b₀ G i j a p T R τ l r s h B (x,σ)|≤
      (if x∈nearAnySlot R.freeSlots σ s δ then 2*K*C else Δ*C)*
        (∑ k∈({i,j}:Labels),panelSecondCharge D R m k σ) := by
  intro W K
  let U := ∑ k∈({i,j}:Labels),panelSecondCharge D R m k σ
  have hK : 0≤K := by unfold K W; positivity
  have hU₀ : 0≤U := Finset.sum_nonneg (fun k _ => panelSecondCharge_nonneg D R hm₂ k σ)
  by_cases hx : (x,σ)∈Ioc l r ×ˢ goodAssignments R.freeSlots B
  · let u := rootPanelAt a T (τ x) σ
    let v := Function.update u p (level (x+s+h))
    let C₀ := panelCoefficient D Q a₀ b₀ {i,j} R u
    let C₁ := panelCoefficient D Q a₀ b₀ {i,j} R v
    let F₀ := productMoment D hρ.1 (G x) {i,j} (R.tree.retimeClocks u)
    let F₁ := productMoment D hρ.1 (G x) {i,j} (R.tree.retimeClocks v)
    have ht : u 1=1 := hm.rootPanelAt_top x σ
    have ht' : v 1=1 := (Function.update_of_ne hm.pivot_ne_top.symm ..).trans ht
    have hOld (q : ClockLevel) (hq : q∈T.forkNodes) : u q=τ x q :=
      hm.rootPanelAt_old x σ (Finset.mem_insert_of_mem hq) hx.1
    have hOld' (q : ClockLevel) (hq : q∈T.forkNodes) : v q=Function.update (τ x) p (level (x+s+h)) q := by
      by_cases e : q=p
      · subst q
        simp only [v,Function.update_self]
      · rw [show v q=u q from Function.update_of_ne e _ _,Function.update_of_ne e]
        exact hOld q hq
    have he (q : ClockLevel) (hq : q∈R.freeSlots) : u q=σ q :=
      hm.rootPanelAt_free x σ (freeSlots_disjoint hU hR hq) (fun e => hTop (e ▸ hq))
    have he' (q : ClockLevel) (hq : q∈R.freeSlots) : v q=σ q :=
      (Function.update_of_ne (show q≠p from fun e => freeSlots_disjoint hU hR hq
        (e ▸ Finset.mem_insert_of_mem hm.pivot)) (level (x+s+h)) u).trans (he q hq)
    have hL₀ (q : ClockLevel) (hq : q∈T.forkNodes) : evenReplicaCharge D 1 (u q) ≤ m := by
      rw [hOld q hq]; exact (hLocal x hx.1 q hq).1
    have hL₁ (q : ClockLevel) (hq : q∈T.forkNodes) : evenReplicaCharge D 1 (v q) ≤ m := by
      rw [hOld' q hq]; exact (hLocal x hx.1 q hq).2
    have hA : ({i,j}:Labels).card=2 := by simp [hij]
    have hF₀ (ho : (R.tree.retimeClocks u).orderedForks) : |F₀|≤C*U :=
      productMoment_quadratic_profile_bound D hn hN hρ clock hν hC hm₂ (G x) (hG x) {i,j} hA
        hR hNames σ u ht ho he hL₀
    have hF₁ (ho : (R.tree.retimeClocks v).orderedForks) : |F₁|≤C*U :=
      productMoment_quadratic_profile_bound D hn hN hρ clock hν hC hm₂ (G x) (hG x) {i,j} hA
        hR hNames σ v ht' ho he' hL₁
    have hC₀ : |C₀|≤K := panelCoefficient_cap D Q a₀ b₀ {i,j} hR u
    have hC₁ : |C₁|≤K := panelCoefficient_cap D Q a₀ b₀ {i,j} hR v
    rw [pairMovementResidual_exact D hρ.1 Q a₀ b₀ G i j hR hm B _ hx]
    change |if StrictAt (u a) (R.tree.retimeClocks u) then
      (if StrictAt (v a) (R.tree.retimeClocks v) then (C₁-C₀)*F₀ else -(C₀*F₀)) else
      if StrictAt (v a) (R.tree.retimeClocks v) then C₁*F₁ else 0|≤_
    by_cases hNear : x∈nearAnySlot R.freeSlots σ s δ
    · rw [ite_eq_left hNear]
      by_cases h₀ : StrictAt (u a) (R.tree.retimeClocks u) <;> by_cases h₁ : StrictAt (v a) (R.tree.retimeClocks v)
      · rw [ite_eq_left h₀,ite_eq_left h₁,abs_mul]
        have hc : |C₁-C₀|≤2*K := (abs_sub _ _).trans ((add_le_add hC₁ hC₀).trans_eq (by ring))
        exact (mul_le_mul hc (hF₀ h₀.2) (abs_nonneg _) (by positivity : 0≤2*K)).trans_eq (by unfold U; ring)
      · rw [ite_eq_left h₀,ite_eq_right h₁,abs_neg,abs_mul]
        have hc : |C₀|≤2*K := hC₀.trans (by linarith)
        exact (mul_le_mul hc (hF₀ h₀.2) (abs_nonneg _) (by positivity : 0≤2*K)).trans_eq (by unfold U; ring)
      · rw [ite_eq_right h₀,ite_eq_left h₁,abs_mul]
        have hc : |C₁|≤2*K := hC₁.trans (by linarith)
        exact (mul_le_mul hc (hF₁ h₁.2) (abs_nonneg _) (by positivity : 0≤2*K)).trans_eq (by unfold U; ring)
      · rw [ite_eq_right h₀,ite_eq_right h₁,abs_zero]
        positivity
    · rw [ite_eq_right hNear]
      have heo := hm.orderMask x hx.1 σ hU hR hTop hNear
      change StrictAt (u a) (R.tree.retimeClocks u) ↔ StrictAt (v a) (R.tree.retimeClocks v) at heo
      by_cases h₀ : StrictAt (u a) (R.tree.retimeClocks u)
      · have h₁ := heo.mp h₀
        rw [ite_eq_left h₀,ite_eq_left h₁,abs_mul]
        exact (mul_le_mul (hCoef x hx.1 σ h₀ h₁) (hF₀ h₀.2) (abs_nonneg _) hΔ).trans_eq (by ring)
      · rw [ite_eq_right h₀,ite_eq_right (fun e => h₀ (heo.mpr e)),abs_zero]
        positivity
  · unfold pairMovementResidual panelSignedShift pairMovementShift
    rw [indicator_of_notMem hx,indicator_of_notMem hx,sub_self,abs_zero]
    split <;> positivity

end
end SKSharp.Heat.Sites
