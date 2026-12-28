module
public import HeatCubicPanelSigned

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 1800000 in
theorem panelSignedShift_near (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) {c M C η : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hη : 0<η) (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (hA : A.card=3)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    (hU : Unused a T L₀) {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (B : Set ClockLevel) (x : ℝ) (σ : Times) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*c)^L₀.length
    |panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B (x,σ)| ≤
      (2*(W*cumulantBound A*C))*symbolicCubicCharge D R.tree A η σ := by
  intro W
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  by_cases hx : (x,σ)∈Ioc l r ×ˢ goodAssignments R.freeSlots B
  · let u := rootPanelAt a T (τ x) σ
    let v := Function.update u p (level (x+s+h))
    obtain ⟨hu,hv,_⟩ := hm.orders x hx.1 σ
    have ht : u 1=1 := hm.rootPanelAt_top x σ
    have ht' : v 1=1 := (Function.update_of_ne hm.pivot_ne_top.symm ..).trans ht
    have he (i : ℕ) (hi : i∈A) : u (R.tree.sharedLevel (mark i false) (mark i true))=
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
      hm.rootPanelAt_free x σ (freeSlots_disjoint hU hR (hFresh i hi)) (fun e => hTop (e ▸ hFresh i hi))
    have he' (i : ℕ) (hi : i∈A) : v (R.tree.sharedLevel (mark i false) (mark i true))=
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
      (Function.update_of_ne (show R.tree.sharedLevel (mark i false) (mark i true)≠p from
        fun e => freeSlots_disjoint hU hR (hFresh i hi) (e ▸ Finset.mem_insert_of_mem hm.pivot))
        (level (x+s+h)) u).trans (he i hi)
    have h₀ := panelTrialValue_abs D hn hN hρ clock hν Q w hw hC hη hR u hu (G x) (hG x) L hL A hA hNames ht
    have h₁ := panelTrialValue_abs D hn hN hρ clock hν Q w hw hC hη hR v hv (G x) (hG x) L hL A hA hNames ht'
    have c₀ : (∑ i∈A,cubicYoungCharge D η (u (R.tree.sharedLevel (mark i false) (mark i true))))=
        symbolicCubicCharge D R.tree A η σ := Finset.sum_congr rfl (fun i hi => congrArg _ (he i hi))
    have c₁ : (∑ i∈A,cubicYoungCharge D η (v (R.tree.sharedLevel (mark i false) (mark i true))))=
        symbolicCubicCharge D R.tree A η σ := Finset.sum_congr rfl (fun i hi => congrArg _ (he' i hi))
    rw [c₀] at h₀
    rw [c₁] at h₁
    rw [panelSignedShift_apply D hρ.1 Q w G L A hR hm B _ hx]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₀).trans_eq (by unfold W; ring))
  · rw [panelSignedShift,indicator_of_notMem hx,abs_zero]
    exact mul_nonneg (by positivity) (symbolicCubicCharge_nonneg D _ _ hη.le _)

set_option maxHeartbeats 2100000 in
theorem panelSignedShift_far (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (Q : CompactRow n) (w : CompactWeights) {c M C η b ε Δ : ℝ} (hw : w.Bounded c M)
    (hC : 0≤C) (hη : 0<η) (hb : 0≤b) (hε : 0≤ε) (hΔ : 0≤Δ)
    (G : ℝ → (O → Configuration D.N) → ℝ) (hG : ∀ x z,|G x z|≤C)
    (L : (O→Bool)→ℝ) (hL : ∀ z,|L z|≤1) (A : Labels) (hA : A.card=3)
    {a p : ClockLevel} {T : CompactTree (Name O)} {L₀ : List (Name O×ClockLevel)}
    (hU : Unused a T L₀) {R : Route (Name O)} (hR : R∈routes a L₀ T)
    (hTop : (1:ClockLevel)∉R.freeSlots) (hNames : R.tree.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots)
    {τ : ℝ → Times} {l r s h δ : ℝ} (hm : PanelMotion a p T l r s h δ τ)
    (B : Set ClockLevel)
    (hTail : ∀ q∈B, (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|}≤ε)
    (hCoef : ∀ x∈Ioc l r,∀ σ : Times,
      let u := rootPanelAt a T (τ x) σ
      let v := Function.update u p (level (x+s+h))
      StrictAt (u a) (R.tree.retimeClocks u) → StrictAt (v a) (R.tree.retimeClocks v) →
      |R.multiplier w v*scalarFactor Q D.profile.val L A (R.tree.retimeClocks v)-
       R.multiplier w u*scalarFactor Q D.profile.val L A (R.tree.retimeClocks u)|≤Δ)
    (x : ℝ) (σ : Times) (hNear : x∉nearAnySlot R.freeSlots σ s δ) :
    let W := (1+(1+((T.size+2*L₀.length:ℕ):ℝ))*c)^L₀.length
    let K := W*cumulantBound A
    let C₁ := C*(2*(2:ℝ)^A.card)*(A.card*ε)
    |panelSignedShift D hρ.1 Q w G L A a p T R τ l r s h B (x,σ)| ≤
      (Δ*C)*symbolicCubicCharge D R.tree A η σ+
        K*|panelClippedShift D hρ.1 b G A a p T R τ s h δ (x,Function.update σ a 0)|+K*(C₁+C₁) := by
  intro W K C₁
  have hc₀ := hw.b_nonneg
  have hW₀ : 0≤W := by unfold W; positivity
  have hK₀ : 0≤K := by unfold K; positivity
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  have hCh : 0 ≤ symbolicCubicCharge D R.tree A η σ := symbolicCubicCharge_nonneg D _ _ hη.le _
  by_cases hx : (x,σ)∈Ioc l r ×ˢ goodAssignments R.freeSlots B
  · let u := rootPanelAt a T (τ x) σ
    let v := Function.update u p (level (x+s+h))
    obtain ⟨hu,hv,_⟩ := hm.orders x hx.1 σ
    have ht : u 1=1 := hm.rootPanelAt_top x σ
    have ht' : v 1=1 := (Function.update_of_ne hm.pivot_ne_top.symm ..).trans ht
    have he (i : ℕ) (hi : i∈A) : u (R.tree.sharedLevel (mark i false) (mark i true))=
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
      hm.rootPanelAt_free x σ (freeSlots_disjoint hU hR (hFresh i hi)) (fun e => hTop (e ▸ hFresh i hi))
    have he' (i : ℕ) (hi : i∈A) : v (R.tree.sharedLevel (mark i false) (mark i true))=
        σ (R.tree.sharedLevel (mark i false) (mark i true)) :=
      (Function.update_of_ne (show R.tree.sharedLevel (mark i false) (mark i true)≠p from
        fun e => freeSlots_disjoint hU hR (hFresh i hi) (e ▸ Finset.mem_insert_of_mem hm.pivot))
        (level (x+s+h)) u).trans (he i hi)
    have hMask := hm.orderMask x hx.1 σ hU hR hTop hNear
    change StrictAt (u a) (R.tree.retimeClocks u) ↔ StrictAt (v a) (R.tree.retimeClocks v) at hMask
    rw [panelSignedShift_apply D hρ.1 Q w G L A hR hm B _ hx]
    change |panelTrialValue D hρ.1 Q w R (G x) L A v-panelTrialValue D hρ.1 Q w R (G x) L A u|≤_
    by_cases heo : StrictAt (u a) (R.tree.retimeClocks u)
    · have heo' := hMask.mp heo
      have hT₀ (i : ℕ) (hi : i∈A) :
          (replicaLaw D ((R.tree.retimeClocks u).sharedLevel (mark i false) (mark i true))).real
            {ω | b < |centeredOverlap D ((R.tree.retimeClocks u).sharedLevel (mark i false) (mark i true)) ω|}≤ε := by
        rw [retime_sharedLevel u ht,he i hi]
        exact hTail _ (hx.2 _ (hFresh i hi))
      have hT₁ (i : ℕ) (hi : i∈A) :
          (replicaLaw D ((R.tree.retimeClocks v).sharedLevel (mark i false) (mark i true))).real
            {ω | b < |centeredOverlap D ((R.tree.retimeClocks v).sharedLevel (mark i false) (mark i true)) ω|}≤ε := by
        rw [retime_sharedLevel v ht',he' i hi]
        exact hTail _ (hx.2 _ (hFresh i hi))
      have hShift := panelTrialValue_change D hn hN hρ clock hν Q w hw hC hη hb hε hΔ hR u v
        hu hv hMask (G x) (hG x) L hL A hA hNames ht' (hCoef x hx.1 σ heo heo') hT₀ hT₁
      have hAway : (x,Function.update σ a 0)∈panelAwaySet a p T R τ s h δ :=
        ⟨fun h => hNear ((PanelMotion.root_near hU hR σ x s δ).mp h),heo,heo'⟩
      have hEq := panelClippedShift_apply D hρ.1 b G A a p T R τ s h δ _ hAway
      have c₁ : (∑ i∈A,cubicYoungCharge D η (v (R.tree.sharedLevel (mark i false) (mark i true))))=
          symbolicCubicCharge D R.tree A η σ := Finset.sum_congr rfl (fun i hi => congrArg _ (he' i hi))
      rw [c₁,←show panelClippedShift D hρ.1 b G A a p T R τ s h δ (x,Function.update σ a 0)=
        truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks v)-
          truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks u) from hEq] at hShift
      exact hShift.trans_eq (by simp only [K,W,C₁]; ring)
    · have z₀ : panelTrialValue D hρ.1 Q w R (G x) L A u=0 := by
        unfold panelTrialValue
        rw [panel_eq w _ hR u hu,ite_eq_right heo]
      have z₁ : panelTrialValue D hρ.1 Q w R (G x) L A v=0 := by
        unfold panelTrialValue
        rw [panel_eq w _ hR v hv,ite_eq_right (fun h => heo (hMask.mpr h))]
      rw [z₀,z₁,sub_self,abs_zero]
      positivity
  · rw [panelSignedShift,indicator_of_notMem hx,abs_zero]
    positivity

end
end SKSharp.Heat.Sites
