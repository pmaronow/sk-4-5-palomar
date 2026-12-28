module
public import ShortMixedSlotLimit
public import KCompactClockGate

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

variable {X I : Type} {l : Filter I}

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

theorem Route.clean_draws {a : ClockLevel} {xs : List (X × ClockLevel)} {T : CompactTree X}
    (h : Unused a T xs) (R : Route X) (hr : R∈routes a xs T) : ∀ d∈R.draws, d.Clean := by
  induction xs generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hr
    subst R
    simp
  | cons b xs ih =>
    obtain ⟨x,u⟩ := b
    rw [routes] at hr
    obtain ⟨s,hs,hmap⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hmap
    have hu : u∉insert a T.forkNodes := by
      simp only [Finset.mem_insert,not_or]
      exact h.head
    intro d hd
    simp only [Route.cons,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact clean_step x u a T hu hs
    · exact ih (h.tail hs) r hr' d hd

theorem Route.slotsAE_separated {ν : Measure ClockLevel} (hν : ∀ p,ν {p}=0)
    (R : Route X) (hc : ∀ d∈R.draws,d.Clean) (σ : Times) :
    SlotsAE ν (fun τ => ∀ d∈R.draws,d.Separated τ) R.freeSlots σ := by
  apply SlotsAE.forall_list R.draws R.freeSlots σ (fun τ d => d.Separated τ)
  intro d hd
  cases d with
  | stay | join =>
    exact SlotsAE.if_invariant R.freeSlots σ _ trivial (fun _ _ _ _ _ => trivial)
  | birth u a b =>
    have hu : u∈R.freeSlots := List.mem_flatMap.mpr ⟨.birth u a b,hd,by simp [Draw.fresh]⟩
    have hC := hc (.birth u a b) hd
    have hA := SlotsAE.avoid_pair hν R.freeSlots σ u a hC.1.symm (Or.inl hu)
    cases b with
    | none => exact SlotsAE.and R.freeSlots σ hA (SlotsAE.avoid_fixed hν R.freeSlots σ u 1 hu)
    | some v =>
      exact SlotsAE.and R.freeSlots σ hA
        (SlotsAE.avoid_pair hν R.freeSlots σ u v (hC.2 v (by simp)).symm (Or.inl hu))

theorem integrateSlots_updateOutside (ν : Measure ClockLevel) (F : Times → ℝ)
    (s : List ClockLevel) (σ : Times) (u r : ClockLevel) (hu : u∉s) :
    integrateSlots ν F s (Function.update σ u r) = integrateSlots ν (fun τ => F (Function.update τ u r)) s σ := by
  induction s generalizing σ with
  | nil => rfl
  | cons v s ih =>
    have hv : u≠v := fun he => hu (he.symm ▸ List.mem_cons_self)
    rw [integrateSlots,integrateSlots]
    apply integral_congr_ae (.of_forall fun z => ?_)
    rw [Function.update_comm hv,ih _ (fun h => hu (List.mem_cons_of_mem _ h))]

theorem Route.integrateSlots_moving_tendsto [l.IsCountablyGenerated] {w : CompactWeights}
    [IsFiniteMeasure w.free] (hν : ∀ p,w.free {p}=0) (R : Route X) (hc : ∀ d∈R.draws,d.Clean)
    (u : ClockLevel) (hu : u∉R.freeSlots) (r : I → ClockLevel) (q : ClockLevel) (hr : Tendsto r l (𝓝 q))
    (hL : Continuous w.left) (hR : Continuous w.right) (σ : Times) (F : Times → ℝ)
    (hF : Measurable F) (B : ℝ) (hb : ∀ τ, ‖R.factor w τ*F τ‖≤B)
    (hlim : ∀ τ, Tendsto (fun k => F (Function.update τ u (r k))) l (𝓝 (F (Function.update τ u q)))) :
    Tendsto (fun k => integrateSlots w.free (fun τ => R.factor w τ*F τ) R.freeSlots (Function.update σ u (r k))) l
      (𝓝 (integrateSlots w.free (fun τ => R.factor w τ*F τ) R.freeSlots (Function.update σ u q))) := by
  simp_rw [integrateSlots_updateOutside w.free (fun τ => R.factor w τ*F τ) R.freeSlots σ u _ hu]
  apply tendsto_integrateSlots R.freeSlots σ _ _ B
  · intro k
    have hu' : Measurable (fun τ : Times => Function.update τ u (r k)) :=
      (measurable_update' (a := u)).comp (measurable_id.prodMk measurable_const)
    have hA (ds : List Draw) : Measurable (fun τ => (ds.map (Draw.gate w τ)).prod) := by
      induction ds with
      | nil => exact measurable_const
      | cons d ds ih =>
        simpa only [List.map_cons,List.prod_cons,Pi.mul_def] using
          (d.measurable_gate hL.measurable hR.measurable).mul ih
    exact ((hA R.draws).mul hF).comp hu'
  · exact fun k τ => hb (Function.update τ u (r k))
  have hComm (P : Times → Prop) :
      SlotsAE w.free P R.freeSlots (Function.update σ u q) ↔
        SlotsAE w.free (fun τ => P (Function.update τ u q)) R.freeSlots σ := by
    have hGen (ds : List ClockLevel) (hU : u∉ds) (τ : Times) :
        SlotsAE w.free P ds (Function.update τ u q) ↔
          SlotsAE w.free (fun τ' => P (Function.update τ' u q)) ds τ := by
      induction ds generalizing τ with
      | nil => rfl
      | cons h ds ih =>
        have hne : u≠h := fun he => hU (he.symm ▸ List.mem_cons_self)
        simp only [SlotsAE,Function.update_comm hne]
        exact Filter.eventually_congr (Filter.Eventually.of_forall fun z =>
          ih (fun h => hU (List.mem_cons_of_mem _ h)) (Function.update τ h z))
    exact hGen R.freeSlots hu σ
  have hSep := hComm (fun τ => ∀ d∈R.draws,d.Separated τ) |>.mp
    (R.slotsAE_separated hν hc (Function.update σ u q))
  refine SlotsAE.mono R.freeSlots σ hSep ?_
  intro τ ht
  have hz (z : ClockLevel) : Tendsto (fun k => Function.update τ u (r k) z) l
      (𝓝 (Function.update τ u q z)) := by
    by_cases hz : z=u
    · subst z; simpa only [Function.update_self] using hr
    · simp only [Function.update_of_ne hz]
      exact tendsto_const_nhds
  exact (R.factor_tendsto hL hR _ _ hz ht).mul (hlim τ)

def Route.pairSlot (R : Route X) (x y : X) (slot : ClockLevel) : Prop :=
  ¬R.tree.shareLeaf x y ∧ R.tree.sharedLevel x y=slot

theorem Route.pairSlot_eq_clock {R : Route X} (σ : Times) (hTop : σ 1=1) (x y : X) (u : ClockLevel)
    (hUnique : ∀ r, σ r=σ u → r=u) :
    R.pairSlot x y u ↔ ¬(R.tree.retimeClocks σ).shareLeaf x y ∧
      (R.tree.retimeClocks σ).sharedLevel x y=σ u := by
  rw [Route.pairSlot,CompactTree.retime_shareLeaf,CompactTree.retime_sharedLevel σ hTop]
  exact and_congr_right fun _ => ⟨congrArg σ,hUnique _⟩

end
end SKSharp.Heat.Placement
