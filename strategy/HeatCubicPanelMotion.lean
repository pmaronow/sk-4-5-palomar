module
public import HeatCubicGoodSlots

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open SKSharp.Path CompactShape CompactTree

variable {X : Type}

structure PanelMotion (a p : ClockLevel) (T : CompactTree X) (l r s h δ : ℝ) (τ : ℝ → Times) : Prop where
  root : a∉T.forkNodes
  root_top : a≠1
  pivot : p∈T.forkNodes
  top : (1:ClockLevel)∉T.forkNodes
  measurable : Measurable τ
  start : ∀ x∈Ioc l r,τ x a=0
  original_order : ∀ x∈Ioc l r,StrictAt 0 (T.retimeClocks (τ x))
  same_order : ∀ x∈Ioc l r,SameOrder (τ x) (Function.update (τ x) p (level (x+s+h)))
    (insert a T.forkNodes)
  actual_pivot : ∀ x∈Ioc l r,τ x p=level (x+s)
  old_pocket : ∀ x∈Ioc l r,∀ q∈T.forkNodes,|(τ x q:ℝ)-(x+s)|≤δ
  new_pocket : ∀ x∈Ioc l r,|(level (x+s+h):ℝ)-(x+s)|≤δ

def rootPanelAt (a : ClockLevel) (T : CompactTree X) (τ σ : Times) : Times :=
  panelAt T τ (Function.update σ a 0)

theorem rootPanelAt_measurable (a : ClockLevel) (T : CompactTree X) (τ : ℝ → Times) (hτ : Measurable τ) :
    Measurable (fun z : ℝ×Times => rootPanelAt a T (τ z.1) z.2) :=
  (panelAt_measurable T τ hτ).comp (measurable_fst.prodMk ((measurable_update' (a := a)).comp
    (measurable_snd.prodMk measurable_const)))

variable {a p : ClockLevel} {T : CompactTree X} {l r s h δ : ℝ} {τ : ℝ → Times}

theorem PanelMotion.pivot_ne_root (hm : PanelMotion a p T l r s h δ τ) : p≠a :=
  fun e => hm.root (e ▸ hm.pivot)

theorem PanelMotion.pivot_ne_top (hm : PanelMotion a p T l r s h δ τ) : p≠1 :=
  fun e => hm.top (e ▸ hm.pivot)

theorem PanelMotion.rootPanelAt_root (hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (σ : Times) :
    rootPanelAt a T (τ x) σ a=0 :=
  (panelAt_at_free T (τ x) (Function.update σ a 0) hm.root hm.root_top).trans (Function.update_self ..)

theorem PanelMotion.rootPanelAt_top (hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (σ : Times) :
    rootPanelAt a T (τ x) σ 1=1 :=
  panelAt_at_top _ _ _ hm.top

theorem PanelMotion.rootPanelAt_old (hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (σ : Times)
    {q : ClockLevel} (hq : q∈insert a T.forkNodes) (hx : x∈Ioc l r) :
    rootPanelAt a T (τ x) σ q=τ x q := by
  rcases Finset.mem_insert.mp hq with rfl|h
  · rw [hm.rootPanelAt_root,hm.start x hx]
  exact panelAt_of_mem _ _ _ h

theorem PanelMotion.rootPanelAt_free (_hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (σ : Times)
    {q : ClockLevel} (hq : q∉insert a T.forkNodes) (h₁ : q≠1) :
    rootPanelAt a T (τ x) σ q=σ q := by
  obtain ⟨hna,hnt⟩ := show q≠a ∧ q∉T.forkNodes from by simpa only [Finset.mem_insert,not_or] using hq
  exact (panelAt_at_free _ _ _ hnt h₁).trans (Function.update_of_ne hna ..)

theorem PanelMotion.orders (hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (hx : x∈Ioc l r) (σ : Times) :
    let u := rootPanelAt a T (τ x) σ
    let v := Function.update u p (level (x+s+h))
    StrictAt (u a) (T.retimeClocks u) ∧ StrictAt (v a) (T.retimeClocks v) ∧
      SameOrder u v (insert a T.forkNodes) := by
  intro u v
  have ho : SameOrder (τ x) u (insert a T.forkNodes) := by
    intro q hq q' hq'
    rw [show u q=τ x q from hm.rootPanelAt_old x σ hq hx,
      show u q'=τ x q' from hm.rootPanelAt_old x σ hq' hx]
  have hu : StrictAt (u a) (T.retimeClocks u) := (strict_congr a T ho).mp
    (by rw [hm.start x hx]; exact hm.original_order x hx)
  have hv : SameOrder u v (insert a T.forkNodes) := by
    intro q hq q' hq'
    have eq (t : ClockLevel) (ht : t∈insert a T.forkNodes) :
        v t=Function.update (τ x) p (level (x+s+h)) t := by
      by_cases ht' : t=p
      · subst t
        simp only [v,Function.update_self]
      · unfold v
        rw [Function.update_of_ne ht',Function.update_of_ne ht']
        exact hm.rootPanelAt_old x σ ht hx
    rw [eq q hq,eq q' hq',show u q=τ x q from hm.rootPanelAt_old x σ hq hx,
      show u q'=τ x q' from hm.rootPanelAt_old x σ hq' hx]
    exact hm.same_order x hx q hq q' hq'
  exact ⟨hu,(strict_congr a T hv).mp hu,hv⟩

theorem PanelMotion.root_near {R : Route X} {L : List (X×ClockLevel)} (hU : Unused a T L)
    (hR : R∈routes a L T) (σ : Times) (x s δ : ℝ) :
    x∈nearAnySlot R.freeSlots (Function.update σ a 0) s δ ↔
      x∈nearAnySlot R.freeSlots σ s δ := by
  constructor <;> rintro ⟨q,hq,hx⟩ <;> refine ⟨q,hq,?_⟩
  all_goals
    have he : q≠a := fun e => freeSlots_disjoint hU hR hq (e ▸ Finset.mem_insert_self ..)
  · simpa only [Function.update_of_ne he] using hx
  · rwa [Function.update_of_ne he]

theorem PanelMotion.orderMask (hm : PanelMotion a p T l r s h δ τ) (x : ℝ) (hx : x∈Ioc l r)
    (σ : Times) {L : List (X×ClockLevel)} (hU : Unused a T L)
    {R : Route X} (hR : R∈routes a L T) (hTop : (1:ClockLevel)∉R.freeSlots)
    (hNear : x∉nearAnySlot R.freeSlots σ s δ) :
    let u := rootPanelAt a T (τ x) σ
    let v := Function.update u p (level (x+s+h))
    StrictAt (u a) (R.tree.retimeClocks u) ↔ StrictAt (v a) (R.tree.retimeClocks v) := by
  intro u v
  have ho := (hm.orders x hx σ).2.2
  apply order_mask hR ho
  let γ := Function.update (Function.update σ a 0) 1 1
  have hγ (q : ClockLevel) (hq : q∈R.freeSlots) : γ q=σ q := by
    have hq₁ : q≠1 := fun e => hTop (e ▸ hq)
    have hqa : q≠a := fun e => freeSlots_disjoint hU hR hq (e ▸ Finset.mem_insert_self ..)
    exact (Function.update_of_ne hq₁ ..).trans (Function.update_of_ne hqa ..)
  have hNear' : x∉nearAnySlot R.freeSlots γ s δ := by
    rintro ⟨q,hq,hq'⟩
    apply hNear
    exact ⟨q,hq,by rw [←hγ q hq]; exact hq'⟩
  have hOld : |(u p:ℝ)-(x+s)|≤δ := by
    rw [show u p=τ x p from hm.rootPanelAt_old x σ (Finset.mem_insert_of_mem hm.pivot) hx]
    exact hm.old_pocket x hx p hm.pivot
  exact fun q hq => near_slot_outside_single γ
    (fun z hz => freeSlots_disjoint hU hR hz) (Finset.mem_insert_of_mem hm.pivot) hNear'
    u (fun q hq => panelAt_of_nmem _ _ _ (fun e => hq (Finset.mem_insert_of_mem e))) _
    hOld (hm.new_pocket x hx) hq

end
end SKSharp.Heat.Placement
