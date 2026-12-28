module
public import HeatShiftPanelClip

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Heat.Cubic
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] (D : Trial) {n : ℕ}

set_option maxHeartbeats 2100000 in
theorem clippedShiftPanel_fixed (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (a p : ClockLevel) (c d : Name O) (B : Observations (Name O))
    (L : List (Name O×ClockLevel))
    (hU : Unused a (combTree c d p B) L)
    (hNames : ((↑(L.map Prod.fst) : Multiset (Name O))+(combTree c d p B).labels).Nodup)
    (hClocks : ((combTree c d p B).windowForks univ).Nodup)
    (R : Route (Name O)) (hR : R∈routes a L (combTree c d p B)) (hTopR : (1:ClockLevel)∉R.freeSlots)
    (A : Labels) (hA : A.card=3) (hLabel : R.tree.labels=(active (O := O) A).val)
    (hFresh : ∀ i∈A,R.tree.sharedLevel (mark i false) (mark i true)∈R.freeSlots)
    (G : Z → (O → Configuration D.N) → ℝ) (E : Finset (Name O))
    (hE : ∀ z∈E,z∈(combTree c d p B).labels ∧ z≠c ∧ z≠d)
    (hG' : ∀ (x : Z) (u v : Name O → Configuration D.N),(∀ z∈E,u z=v z) → G x (old u)=G x (old v))
    {b C e : ℝ} (hb : 0≤b) (hC : 0≤C) (hG : ∀ x z,|G x z|≤C)
    (χ : Measure Z) [IsFiniteMeasure χ] (Ξ : Z→Times) (pNew lo hi : Z→ClockLevel)
    (hm : ShiftMotion a p (combTree c d p B) χ Ξ pNew lo hi e) (σ : Times) :
    (∫ x,|clippedShiftPanel D hρ.1 b G A a p (combTree c d p B) R Ξ pNew lo hi (x,σ)| ∂χ) ≤
      16*C*e*(b*frozenReplicaTotal D R.tree A σ 1+
        Real.sqrt (frozenReplicaTotal D R.tree A σ 1)*Real.sqrt (frozenReplicaTotal D R.tree A σ 2)) := by
  let T := combTree c d p B
  let P := shiftAwaySet a p T R Ξ pNew lo hi
  let F := clippedShiftPanel D hρ.1 b G A a p T R Ξ pNew lo hi
  let S := {x : Z | (x,σ)∈P}
  have hS : MeasurableSet S := (shiftAwaySet_measurable a p T R Ξ hm.measurable pNew lo hi hm.target_measurable hm.lo_measurable hm.hi_measurable).preimage
    (measurable_id.prodMk measurable_const)
  have hf (i : ℕ) (hi : i∈A) : R.tree.sharedLevel (mark i false) (mark i true)∉T.forkNodes :=
    fun he => freeSlots_disjoint hU hR (hFresh i hi) (Finset.mem_insert_of_mem he)
  have hf' (i : ℕ) (hi : i∈A) : R.tree.sharedLevel (mark i false) (mark i true)≠1 :=
    fun he => hTopR (he ▸ hFresh i hi)
  let u (x : Z) := rootPanelAt a T (Ξ x) σ
  let v (x : Z) := Function.update (u x) p (pNew x)
  let σ' := Function.update (Function.update σ a 0) 1 1
  have hσ' : σ' 1=1 := Function.update_self ..
  have hp : p∈T.forkNodes := (comb_forks p).mpr (Or.inr rfl)
  have hp' : p≠1 := hm.pivot_ne_top
  have hAgree (x : Z) (q : ClockLevel) (hq : q∉T.forkNodes) :
      u x q=σ' q := panelAt_of_nmem T (Ξ x) (Function.update σ a 0) hq
  have hF₀ : (fun x => |F (x,σ)|)=S.indicator (fun x =>
      |truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks (v x))-
        truncatedProductMoment D hρ.1 b (G x) A (R.tree.retimeClocks (u x))|) := by
    funext x
    by_cases hx : x∈S
    · rw [indicator_of_mem hx]
      have he := clippedShiftPanel_apply D hρ.1 b G A a p T R Ξ pNew lo hi (x,σ) hx
      exact congrArg abs he
    · rw [indicator_of_notMem hx]
      have hz : F (x,σ)=0 := indicator_of_notMem (show (x,σ)∉P from hx) _
      rw [hz,abs_zero]
  change (∫ x,|F (x,σ)| ∂χ)≤_
  rw [hF₀,integral_indicator hS]
  have hχ' : χ.restrict S≤χ := Measure.restrict_le_self
  have hOcc (q : ClockLevel) : (χ.restrict S).real {x | q∈Icc (lo x) (hi x)}≤e :=
    (ENNReal.toReal_mono (measure_ne_top χ _) (hχ' _)).trans (hm.occupation q)
  have hRoot (i : ℕ) (hi : i∈A) : R.tree.sharedLevel (mark i false) (mark i true)≠a :=
    fun he => freeSlots_disjoint hU hR (hFresh i hi) (he ▸ Finset.mem_insert_self ..)
  have hCost (m : ℕ) : frozenReplicaTotal D R.tree A σ' m=frozenReplicaTotal D R.tree A σ m := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold frozenReplicaCharge σ'
    rw [Function.update_of_ne (hf' i hi),Function.update_of_ne (hRoot i hi)]
  have ha : ∀ᵐ x ∂χ.restrict S,ShiftAt a p T (Ξ x) (pNew x) (lo x) (hi x) :=
    hm.valid.filter_mono (ae_mono hχ')
  have hs : ∀ᵐ x ∂χ.restrict S,x∈S := ae_restrict_mem hS
  by_cases hempty : ∃ x,ShiftAt a p T (Ξ x) (pNew x) (lo x) (hi x) ∧ x∈S
  · obtain ⟨x₀,hx₀,hxS⟩ := hempty
    obtain ⟨hh₀,ho₀,ho₀'⟩ := show (x₀,σ)∈P from hxS
    obtain ⟨W,k,Y,hW⟩ := comb_frame (σ := u x₀) hU hR hNames hClocks ho₀
    have hFree (x : Z) (q : ClockLevel) (hq : q∈R.freeSlots) : u x q=σ q :=
      rootPanelAt_free σ (freeSlots_disjoint hU hR hq) (fun e => hTopR (e ▸ hq))
    have hOld (x : Z) (hx : ShiftAt a p T (Ξ x) (pNew x) (lo x) (hi x)) (q : ClockLevel) (hq : q∈T.forkNodes) :
        u x q∈Icc (lo x) (hi x) := by
      rw [show u x q=Ξ x q from hm.rootPanelAt_old x σ (Finset.mem_insert_of_mem hq) hx]
      exact hx.old_pocket q hq
    have hGap (q : ClockLevel) (hq : q∈R.freeSlots) (hqp : u x₀ q<u x₀ p) (r : ClockLevel) (hr : r∈T.forkNodes) :
        u x₀ q<u x₀ r := by
      have hSmall : u x₀ q<lo x₀ := by
        by_contra e'
        exact hh₀ ⟨q,hq,by
          change σ q∈Icc (lo x₀) (hi x₀)
          rw [←hFree x₀ q hq]
          exact ⟨le_of_not_gt e',hqp.le.trans (hOld x₀ hx₀ p hp).2⟩⟩
      exact hSmall.trans_le (hOld x₀ hx₀ r hr).1
    obtain ⟨U,V,he,hU',hV⟩ := hW.split hR ho₀ hGap
    subst W
    have hOff (x : Z) (hx : ShiftAt a p T (Ξ x) (pNew x) (lo x) (hi x))
        (hx' : x∈S) (i : ℕ) (hi' : i∈A) :
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠u x p ∧
        u x (R.tree.sharedLevel (mark i false) (mark i true))≠pNew x := by
      have hAway := (show (x,σ)∈P from hx').1
      rw [hFree x _ (hFresh i hi')]
      refine ⟨fun ee => hAway ⟨_,hFresh i hi',?_⟩,fun ee => hAway ⟨_,hFresh i hi',?_⟩⟩
      · change σ (R.tree.sharedLevel (mark i false) (mark i true))∈Icc (lo x) (hi x)
        rw [ee]
        exact hOld x hx p hp
      · change σ (R.tree.sharedLevel (mark i false) (mark i true))∈Icc (lo x) (hi x)
        rw [ee]
        exact hx.new_pocket
    have hSupport : ∀ᵐ x ∂χ.restrict S,(∀ q∉T.forkNodes,u x q=σ' q) ∧
        (R.tree.retimeClocks (u x)).orderedForks ∧ (R.tree.retimeClocks (v x)).orderedForks := by
      filter_upwards [hs] with x hx'
      have h₀ := show (x,σ)∈P from hx'
      exact ⟨hAgree x,h₀.2.1.2,h₀.2.2.2⟩
    have hCtop : ∀ᵐ x ∂χ.restrict S,u x 1=1 := .of_forall fun x => hm.rootPanelAt_top x σ
    have hD : ∀ᵐ x ∂χ.restrict S,lo x≤u x p ∧ u x p≤pNew x ∧ pNew x≤hi x := by
      filter_upwards [ha] with x hx
      have hEq : u x p=Ξ x p := hm.rootPanelAt_old x σ (Finset.mem_insert_of_mem hp) hx
      exact ⟨(hOld x hx p hp).1,hEq.symm ▸ hx.forward,hx.new_pocket.2⟩
    have hu : Measurable (fun x => u x p) := (measurable_pi_apply p).comp
      ((rootPanelAt_general_measurable a T Ξ hm.measurable).comp (measurable_id.prodMk measurable_const))
    have hM := panel_truncated_shift_majorant D hn hN hρ clock hν hb hC hW hp hp' hU' hV σ'
      (u x₀) hσ' (hm.rootPanelAt_top x₀ σ) (hAgree x₀) ho₀.2 A hLabel hf
      (fun i hi' => (hOff x₀ hx₀ hxS i hi').1) u G hG E hE hG' lo hi pNew hu hm.target_measurable
      hOcc hD hSupport hCtop (by filter_upwards [ha,hs] with x hx hx'; exact hOff x hx hx')
    have hBound := (hM.bound (.of_forall fun _ => abs_nonneg _)).trans
      (panelMovementBudget_three D R.tree Y A hA σ' (u x₀) (hm.rootPanelAt_top x₀ σ)
        (fun i hi' => hAgree x₀ _ (hf i hi')) hC hb hm.nonneg)
    exact hBound.trans_eq (by rw [hCost 1,hCost 2])
  · have hz : ∀ᵐ x ∂χ.restrict S, False := by
      filter_upwards [ha,hs] with x hx h'x
      exact hempty ⟨x,hx,h'x⟩
    have hzero : χ.restrict S=0 := ae_eq_bot.mp (by
      rw [← Filter.empty_mem_iff_bot]
      exact hz)
    rw [hzero,integral_zero_measure]
    have he := hm.nonneg
    positivity [frozenReplicaTotal_nonneg D R.tree A σ 1,frozenReplicaTotal_nonneg D R.tree A σ 2]

end
end SKSharp.Heat.Sites
