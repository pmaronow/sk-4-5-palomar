module
public import PlacementGates

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable {w : CompactWeights} [IsFiniteMeasure w.free] {A M : ℝ}
  {F G : Times → ℝ}

variable {l : List (X × ClockLevel)} {R : Route X}

def Route.freeSlots (R : Route X) := R.draws.flatMap Draw.fresh

def Route.factor (w : CompactWeights) (R : Route X) (σ : Times) := (R.draws.map (Draw.gate w σ)).prod

def Route.panel (w : CompactWeights) (f : CompactTree X → ℝ) (R : Route X) (σ : Times) :=
  R.factor w σ * f (R.tree.retimeClocks σ)

theorem Draw.short (d : Draw) (u : ClockLevel) (h : ∀ r∈d.fresh, r=u) :
    d.fresh=[] ∨ d.fresh=[u] := by
  cases d with
  | stay | join => exact Or.inl rfl
  | birth p a b =>
    have hp : p=u := h p (by simp [fresh])
    exact Or.inr (hp ▸ rfl)

theorem freeSlots_sub (h : R∈routes a l T) : R.freeSlots.Sublist (l.map Prod.snd) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at h
    subst R
    exact List.Sublist.slnil
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at h
    obtain ⟨s,hs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have hh := ih hr
    change (s.draw.fresh ++ r.freeSlots).Sublist (u::l.map Prod.snd)
    rcases s.draw.short u (step_bound T hs).fresh with e|e
    · rw [e,List.nil_append]
      exact hh.cons _
    rw [e,List.singleton_append]
    exact hh.cons_cons _

theorem freeSlots_unique (h : Unused a T l) (hR : R∈routes a l T) : R.freeSlots.Nodup :=
  h.1.sublist (freeSlots_sub hR)

theorem untouched {s : Step (CompactTree X)} (h : Unused a T ((x,u)::l)) (hs : s∈steps x u a T)
    (hR : R∈routes a l s.result) (v : ClockLevel) (hv : v∈R.freeSlots) : v∉s.draw.slots := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
  obtain ⟨hne,hout⟩ := h.2 z (List.mem_cons_of_mem _ hz)
  have hu := (List.nodup_cons.mp h.1).1
  intro hm
  have hb := (step_bound T hs).reads hm
  simp only [Finset.mem_insert] at hb
  rcases hb with he|he|he
  · exact hu (List.mem_map.mpr ⟨z,hz,he⟩)
  · exact hne he
  exact hout he

theorem flatten (w : CompactWeights) (f : CompactTree X → ℝ)
    (h : Unused a T l) (hR : R∈routes a l T) (σ : Times) :
    R.value w f σ = integrateSlots w.free (R.panel w f) R.freeSlots σ := by
  induction l generalizing T R σ with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    simp only [Route.value,scan,Route.panel,Route.factor,List.map_nil,List.prod_nil,one_mul,
      Route.freeSlots,List.flatMap_nil,integrateSlots]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    have hu : u∉insert a T.forkNodes := by
      simp only [Finset.mem_insert,not_or]
      exact h.head
    have he : r.value w f = integrateSlots w.free (r.panel w f) r.freeSlots :=
      funext (ih (h.tail hs) hr)
    have hey : (r.cons s.draw).panel w f =
        (fun τ => s.draw.gate w τ * r.panel w f τ) := by
      funext τ
      simp only [Route.cons,Route.panel,Route.factor,List.map_cons,List.prod_cons,mul_assoc]
    have hfac (τ : Times) := integrateSlots_factor w.free r.freeSlots
      (fun τ' => s.draw.gate w τ') (r.panel w f)
      (fun v hv => s.draw.gate_update w (untouched h hs hr v hv)) τ
    rw [Route.value_cons,Draw.apply_gate w σ _ (clean_step x u a T hu hs),he,hey]
    change _ = integrateSlots w.free _ (s.draw.fresh ++ r.freeSlots) σ
    rw [integrateSlots_append,funext hfac]

theorem run_panels (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    {f : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0≤C)
    (hb : ∀ V, ‖f V‖≤C) (h : Unused a T l) (σ : Times) :
    (T.retimeClocks σ).run w (σ a) (l.map Prod.fst) f =
      ((routes a l T).map (fun R => integrateSlots w.free (R.panel w f) R.freeSlots σ)).sum := by
  rw [run_routes hw hL hR hf hC hb h σ]
  congr 1
  exact List.map_congr_left (fun _ hr => flatten w f h hr σ)

end
end SKSharp.Heat.Placement
