module
public import HeatCubicPanelMotion

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

variable {Z X : Type} [MeasurableSpace Z]

structure ShiftAt (a p : ClockLevel) (T : CompactTree X) (Ξ : Times) (t lo hi : ClockLevel) : Prop where
  start : Ξ a=0
  original_order : StrictAt 0 (T.retimeClocks Ξ)
  same_order : SameOrder Ξ (Function.update Ξ p t) (insert a T.forkNodes)
  forward : Ξ p≤t
  old_pocket : ∀ q∈T.forkNodes,Ξ q∈Icc lo hi
  new_pocket : t∈Icc lo hi

structure ShiftMotion (a p : ClockLevel) (T : CompactTree X) (χ : Measure Z)
    (Ξ : Z → Times) (t lo hi : Z → ClockLevel) (e : ℝ) : Prop where
  root : a∉T.forkNodes
  root_top : a≠1
  pivot : p∈T.forkNodes
  top : (1:ClockLevel)∉T.forkNodes
  measurable : Measurable Ξ
  target_measurable : Measurable t
  lo_measurable : Measurable lo
  hi_measurable : Measurable hi
  valid : ∀ᵐ z ∂χ,ShiftAt a p T (Ξ z) (t z) (lo z) (hi z)
  occupation : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e

variable {a p : ClockLevel} {T : CompactTree X} {χ : Measure Z} {Ξ : Z → Times}
  {t lo hi : Z → ClockLevel} {e : ℝ}

theorem ShiftMotion.pivot_ne_root (hm : ShiftMotion a p T χ Ξ t lo hi e) : p≠a :=
  fun v => hm.root (v ▸ hm.pivot)

theorem ShiftMotion.pivot_ne_top (hm : ShiftMotion a p T χ Ξ t lo hi e) : p≠1 :=
  fun v => hm.top (v ▸ hm.pivot)

theorem ShiftMotion.nonneg (hm : ShiftMotion a p T χ Ξ t lo hi e) : 0≤e :=
  measureReal_nonneg.trans (hm.occupation 0)

theorem ShiftMotion.rootPanelAt_root (hm : ShiftMotion a p T χ Ξ t lo hi e) (z : Z) (σ : Times) :
    rootPanelAt a T (Ξ z) σ a=0 :=
  (panelAt_at_free T (Ξ z) (Function.update σ a 0) hm.root hm.root_top).trans (Function.update_self ..)

theorem ShiftMotion.rootPanelAt_top (hm : ShiftMotion a p T χ Ξ t lo hi e) (z : Z) (σ : Times) :
    rootPanelAt a T (Ξ z) σ 1=1 := panelAt_at_top _ _ _ hm.top

theorem ShiftMotion.rootPanelAt_old (hm : ShiftMotion a p T χ Ξ t lo hi e) (z : Z) (σ : Times)
    {q : ClockLevel} (hq : q∈insert a T.forkNodes) (hz : ShiftAt a p T (Ξ z) (t z) (lo z) (hi z)) :
    rootPanelAt a T (Ξ z) σ q=Ξ z q := by
  rcases Finset.mem_insert.mp hq with rfl|h
  · rw [hm.rootPanelAt_root,hz.start]
  exact panelAt_of_mem _ _ _ h

theorem rootPanelAt_free {Ψ : Times} (σ : Times)
    {q : ClockLevel} (hq : q∉insert a T.forkNodes) (h₁ : q≠1) :
    rootPanelAt a T Ψ σ q=σ q := by
  obtain ⟨hna,hnt⟩ := show q≠a ∧ q∉T.forkNodes from by simpa only [Finset.mem_insert,not_or] using hq
  exact (panelAt_at_free _ _ _ hnt h₁).trans (Function.update_of_ne hna ..)

theorem ShiftMotion.orders (hm : ShiftMotion a p T χ Ξ t lo hi e) (z : Z)
    (hz : ShiftAt a p T (Ξ z) (t z) (lo z) (hi z)) (σ : Times) :
    let u := rootPanelAt a T (Ξ z) σ
    let v := Function.update u p (t z)
    StrictAt (u a) (T.retimeClocks u) ∧ StrictAt (v a) (T.retimeClocks v) ∧
      SameOrder u v (insert a T.forkNodes) := by
  intro u v
  have he (q : ClockLevel) (hq : q∈insert a T.forkNodes) : u q=Ξ z q := hm.rootPanelAt_old z σ hq hz
  have ho : SameOrder (Ξ z) u (insert a T.forkNodes) := fun q hq r hr => by rw [he q hq,he r hr]
  have hu : StrictAt (u a) (T.retimeClocks u) := (strict_congr a T ho).mp
    (by rw [hz.start]; exact hz.original_order)
  have hv : SameOrder u v (insert a T.forkNodes) := by
    intro q hq r hr
    have h' (q : ClockLevel) (hq : q∈insert a T.forkNodes) : v q=Function.update (Ξ z) p (t z) q := by
      by_cases hh : q=p
      · subst q
        simp only [v,Function.update_self]
      · rw [show v q=u q from Function.update_of_ne hh _ _,Function.update_of_ne hh,he q hq]
    rw [h' q hq,h' r hr,he q hq,he r hr]
    exact hz.same_order q hq r hr
  exact ⟨hu,(strict_congr a T hv).mp hu,hv⟩

def shiftNear (L : List ClockLevel) (σ : Times) (l r : ClockLevel) : Prop :=
  ∃ q∈L,σ q∈Icc l r

theorem shiftNear_measurable (L : List ClockLevel) (lo hi : Z→ClockLevel)
    (hl : Measurable lo) (hr : Measurable hi) :
    MeasurableSet {z : Z×Times | shiftNear L z.2 (lo z.1) (hi z.1)} := by
  have h :
      {z : Z×Times | shiftNear L z.2 (lo z.1) (hi z.1)} =
        ⋃ q∈L.toFinset,{z : Z×Times | lo z.1≤z.2 q ∧ z.2 q≤hi z.1} := by
    ext z
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,List.mem_toFinset,exists_prop,shiftNear,mem_Icc]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun q _ =>
    (measurableSet_le (f := fun z : Z×Times => lo z.1) (g := fun z => z.2 q)
      (hl.comp measurable_fst) ((measurable_pi_apply q).comp measurable_snd)).inter
      (measurableSet_le (f := fun z : Z×Times => z.2 q) (g := fun z => hi z.1)
        ((measurable_pi_apply q).comp measurable_snd) (hr.comp measurable_fst))

theorem ShiftMotion.orderMask (hm : ShiftMotion a p T χ Ξ t lo hi e) (z : Z)
    (hz : ShiftAt a p T (Ξ z) (t z) (lo z) (hi z))
    (σ : Times) {L : List (X×ClockLevel)} (hU : Unused a T L)
    {R : Route X} (hR : R∈routes a L T) (hTop : (1:ClockLevel)∉R.freeSlots)
    (hNear : ¬shiftNear R.freeSlots σ (lo z) (hi z)) :
    let u := rootPanelAt a T (Ξ z) σ
    let v := Function.update u p (t z)
    StrictAt (u a) (R.tree.retimeClocks u) ↔ StrictAt (v a) (R.tree.retimeClocks v) := by
  intro u v
  apply order_mask hR (hm.orders z hz σ).2.2
  intro q hq
  have hqNot := freeSlots_disjoint hU hR hq
  have hq₁ : q≠1 := fun e => hTop (e ▸ hq)
  have hpq : q≠p := fun e => hqNot (e ▸ Finset.mem_insert_of_mem hm.pivot)
  have he : u q=σ q := rootPanelAt_free σ hqNot hq₁
  have he' : v q=u q := Function.update_of_ne hpq _ _
  refine ⟨he'.symm,fun j hj => ?_⟩
  by_cases hj' : j=p
  · subst j
    change u p=v p ∨ (u q<u p ∧ v q<v p) ∨ (u p<u q ∧ v p<v q)
    rw [he',he,show v p=t z from Function.update_self ..,
      show u p=Ξ z p from hm.rootPanelAt_old z σ (Finset.mem_insert_of_mem hm.pivot) hz]
    have H : σ q<lo z ∨ hi z<σ q := by
      by_contra h
      push Not at h
      exact hNear ⟨q,hq,h⟩
    rcases H with hl|hr
    · exact Or.inr (Or.inl ⟨hl.trans_le (hz.old_pocket p hm.pivot).1,hl.trans_le hz.new_pocket.1⟩)
    · exact Or.inr (Or.inr ⟨(hz.old_pocket p hm.pivot).2.trans_lt hr,hz.new_pocket.2.trans_lt hr⟩)
  exact Or.inl (Function.update_of_ne hj' _ _).symm

end
end SKSharp.Heat.Placement
