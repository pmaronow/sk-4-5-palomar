module
public import HeatCubicPanelClip

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} [Fintype O] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2100000 in
theorem panelClippedShift_fixed (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (a p : ClockLevel) (c d : Name O) (B : Observations (Name O))
    (L : List (Name O×ClockLevel))
    (hU : Unused a (combTree c d p B) L)
    (hTop : (1:ClockLevel)∉(combTree c d p B).forkNodes)
    (hNames : ((↑(L.map Prod.fst) : Multiset (Name O))+(combTree c d p B).labels).Nodup)
    (hClocks : ((combTree c d p B).windowForks univ).Nodup)
    (R : Route (Name O)) (hR : R∈routes a L (combTree c d p B)) (hTopR : (1:ClockLevel)∉R.freeSlots)
    (A : Labels) (hA : A.card=3) (hLabel : R.tree.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots)
    (G : ℝ → (O → Configuration D.N) → ℝ) (E : Finset (Name O))
    (hE : ∀ z∈E,z∈(combTree c d p B).labels ∧ z≠c ∧ z≠d)
    (hG' : ∀ (x : ℝ) (u v : Name O → Configuration D.N),(∀ z∈E,u z=v z) → G x (old u)=G x (old v))
    {b C s h δ l r : ℝ} (hb : 0≤b) (hC : 0≤C) (hG : ∀ x z,|G x z|≤C)
    (hh : 0≤h) (hlr : l≤r) (χ : Measure ℝ) [IsFiniteMeasure χ] (hχ : χ≤volume.restrict (Ioc l r))
    (τ : ℝ → Times) (hτ : Measurable τ)
    (hMove : ∀ x∈Ioc l r,τ x p=level (x+s))
    (hOld : ∀ x∈Ioc l r,∀ q∈(combTree c d p B).forkNodes,|(τ x q:ℝ)-(x+s)|≤δ)
    (hNew : ∀ x∈Ioc l r,|(level (x+s+h):ℝ)-(x+s)|≤δ) (σ : Times) :
    (∫ x,|panelClippedShift D hρ.1 b G A a p (combTree c d p B) R τ s h δ (x,σ)| ∂χ) ≤
      16*C*h*(b*frozenReplicaTotal D R.tree A σ 1+
        Real.sqrt (frozenReplicaTotal D R.tree A σ 1)*Real.sqrt (frozenReplicaTotal D R.tree A σ 2)) := by
  let T := combTree c d p B
  let P := panelAwaySet a p T R τ s h δ
  let F := panelClippedShift D hρ.1 b G A a p T R τ s h δ
  let S := {x : ℝ | (x,σ)∈P}
  have hS : MeasurableSet S := (panelAwaySet_measurable a p T R τ hτ s h δ).preimage
    (measurable_id.prodMk measurable_const)
  have hf (i : ℕ) (hi : i∈A) : R.tree.sharedLevel (mark i false) (mark i true)∉T.forkNodes :=
    fun he => freeSlots_disjoint hU hR (hFresh i hi) (Finset.mem_insert_of_mem he)
  have hf' (i : ℕ) (hi : i∈A) : R.tree.sharedLevel (mark i false) (mark i true)≠1 :=
    fun he => hTopR (he ▸ hFresh i hi)
  let u (x : ℝ) := panelAt T (τ x) σ
  let z (x : ℝ) := level (x+s+h)
  let v (x : ℝ) := Function.update (u x) p (z x)
  let σ' := Function.update σ 1 1
  have hσ' : σ' 1=1 := Function.update_self ..
  have hp : p∈T.forkNodes := (comb_forks p).mpr (Or.inr rfl)
  have hp' : p≠1 := fun he => hTop (he ▸ hp)
  have hAgree (x : ℝ) (q : ClockLevel) (hq : q∉T.forkNodes) :
      u x q=σ' q := panelAt_of_nmem T (τ x) σ hq
  have hF₀ : (fun x => |F (x,σ)|)=S.indicator (fun x =>
      |truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks (v x))-
        truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks (u x))|) := by
    funext x
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]
      have he := panelClippedShift_apply D hρ.1 b G A a p T R τ s h δ (x,σ) hx
      exact congrArg abs he
    · rw [indicator_of_notMem hx]
      have hz : F (x,σ)=0 := indicator_of_notMem (show (x,σ)∉P from hx) _
      rw [hz,abs_zero]
  change (∫ x,|F (x,σ)| ∂χ)≤_
  rw [hF₀,integral_indicator hS]
  have hχ' : χ.restrict S≤volume.restrict (Ioc l r) := Measure.restrict_le_self.trans hχ
  have hCost (m : ℕ) : frozenReplicaTotal D R.tree A σ' m=frozenReplicaTotal D R.tree A σ m := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold frozenReplicaCharge
    rw [show σ' (R.tree.sharedLevel (mark i false) (mark i true))=
      σ (R.tree.sharedLevel (mark i false) (mark i true)) from Function.update_of_ne (hf' i hi) 1 σ]
  have ha : ∀ᵐ x ∂χ.restrict S,x∈Ioc l r := (ae_restrict_mem measurableSet_Ioc).filter_mono (ae_mono hχ')
  have hs : ∀ᵐ x ∂χ.restrict S,x∈S := ae_restrict_mem hS
  by_cases hempty : (Ioc l r ∩ S).Nonempty
  · obtain ⟨x₀,hx₀,hxS⟩ := hempty
    obtain ⟨hh₀,ho₀,ho₀'⟩ := show (x₀,σ)∈P from hxS
    obtain ⟨W,k,Y,hW⟩ := comb_frame (σ := u x₀) hU hR hNames hClocks ho₀
    obtain ⟨U,V,he,hU',hV⟩ := hW.split hR ho₀ (panelBeforeAll hU hR hTopR hp hh₀ (hOld x₀ hx₀))
    subst W
    have he₁ (x : ℝ) (hx : x∈Ioc l r) : u x p=level (x+s) :=
      (panelAt_of_mem T (τ x) σ hp).trans (hMove x hx)
    have he₂ (x : ℝ) (hx : x∈Ioc l r) (hx' : x∈S) (i : ℕ) (hi : i∈A) :
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠u x p ∧
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠z x := by
      have hAway := (show (x,σ)∈P from hx').1
      change panelAt T (τ x) σ (R.tree.sharedLevel (mark i false) (mark i true))≠u x p ∧
        panelAt T (τ x) σ (R.tree.sharedLevel (mark i false) (mark i true))≠z x
      rw [panelAt_at_free T (τ x) σ (hf i hi) (hf' i hi)]
      exact ⟨near_slot_off_clock hAway (hFresh i hi) (by
        rw [show u x p=τ x p from panelAt_of_mem T (τ x) σ hp]
        exact hOld x hx p hp),near_slot_off_clock hAway (hFresh i hi) (hNew x hx)⟩
    have hSupport : ∀ᵐ x ∂χ.restrict S, (∀ q∉T.forkNodes,u x q=σ' q) ∧
        u x p=level (x+s) ∧ (R.tree.retimeClocks (u x)).orderedForks ∧
        (R.tree.retimeClocks (v x)).orderedForks := by
      filter_upwards [ha,hs] with x hx hx'
      have h₀ := show (x,σ)∈P from hx'
      exact ⟨hAgree x,he₁ x hx,h₀.2.1.2,h₀.2.2.2⟩
    have hCtop : ∀ᵐ x ∂χ.restrict S,u x 1=1 := .of_forall fun x => panelAt_at_top T (τ x) σ hTop
    have hOff : ∀ᵐ x ∂χ.restrict S,∀ i∈A,
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠u x p ∧
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠z x := by
      filter_upwards [ha,hs] with x hx hx'
      exact he₂ x hx hx'
    have hM := panel_truncated_movement_majorant D hn hN hρ clock hν hb hC hW hp hp' hU' hV σ'
      (u x₀) hσ' (panelAt_at_top T (τ x₀) σ hTop) (hAgree x₀) ho₀.2 A hLabel hf
      (fun i hi => (he₂ x₀ hx₀ hxS i hi).1) u G hG E hE hG' hlr hh hχ' hSupport hCtop hOff
    have hBound := panelMovementBudget_rate D R.tree Y A hA σ' (u x₀) (panelAt_at_top T (τ x₀) σ hTop)
      (fun i hi => hAgree x₀ _ (hf i hi)) hC hb hh _ hM
    exact hBound.trans_eq (by rw [hCost 1,hCost 2])
  · have hz : ∀ᵐ x ∂χ.restrict S, False := by
      filter_upwards [ha,hs] with x hx h'x
      exact hempty ⟨x,hx,h'x⟩
    have hzero : χ.restrict S=0 := ae_eq_bot.mp (by
      rw [← Filter.empty_mem_iff_bot]
      exact hz)
    rw [hzero,integral_zero_measure]
    positivity [frozenReplicaTotal_nonneg D R.tree A σ 1,frozenReplicaTotal_nonneg D R.tree A σ 2]

end
end SKSharp.Heat.Sites
