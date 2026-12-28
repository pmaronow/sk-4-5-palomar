module
public import PlacementEval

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

structure Route (X : Type) where
  draws : List Draw
  tree : CompactTree X

def Route.cons (d : Draw) (R : Route X) : Route X :=
  ⟨d::R.draws,R.tree⟩

def routes (a : ClockLevel) : List (X × ClockLevel) → CompactTree X → List (Route X)
  | [], T => [⟨[],T⟩]
  | (x,u)::l, T => (steps x u a T).flatMap fun s =>
      (routes a l s.result).map (Route.cons s.draw)

def scan (w : CompactWeights) (F : Times → ℝ) : List Draw → Times → ℝ
  | [], σ => F σ
  | d::ds, σ => d.apply w σ (scan w F ds)

def Route.value (w : CompactWeights) (f : CompactTree X → ℝ) (R : Route X) : Times → ℝ :=
  scan w (fun σ => f (R.tree.retimeClocks σ)) R.draws

theorem Route.value_cons (w : CompactWeights) (f : CompactTree X → ℝ)
    (d : Draw) (R : Route X) (σ : Times) :
    (R.cons d).value w f σ = d.apply w σ (R.value w f) := rfl

theorem Route.regular (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    {f : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0≤C)
    (hb : ∀ V, ‖f V‖≤C) (R : Route X) : Regular (R.value w f) := by
  unfold value
  induction R.draws with
  | nil => exact ⟨times_eval f hf R.tree,C,hC,fun _ => hb _⟩
  | cons d _ ih => exact d.regular hw hL hR ih

def Unused (a : ClockLevel) (T : CompactTree X) (l : List (X × ClockLevel)) : Prop :=
  (l.map Prod.snd).Nodup ∧ ∀ z∈l, z.2 ≠ a ∧ z.2 ∉ T.forkNodes

variable {l : List (X × ClockLevel)}

theorem Unused.head (h : Unused a T ((x,u)::l)) : u ≠ a ∧ u ∉ T.forkNodes :=
  h.2 _ (List.mem_cons_self ..)

theorem Unused.tail (h : Unused a T ((x,u)::l)) {s : Step (CompactTree X)} (hs : s∈steps x u a T) :
    Unused a s.result l := by
  obtain ⟨hu,hN⟩ := List.nodup_cons.mp h.1
  refine ⟨hN,fun z hz => ?_⟩
  obtain ⟨hne,out⟩ := h.2 z (List.mem_cons_of_mem _ hz)
  refine ⟨hne,fun hmem => ?_⟩
  rcases Finset.mem_insert.mp ((step_bound T hs).support hmem) with he|ht
  · exact hu (List.mem_map.mpr ⟨z,hz,he⟩)
  exact out ht

private theorem bind_sum {ι κ : Type} (s : List ι) (g : ι → List κ) (f : κ → ℝ)
    (v : ι → ℝ) (h : ∀ i∈s, v i = ((g i).map f).sum) :
    (s.map v).sum = ((s.flatMap g).map f).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      h i (List.mem_cons_self ..),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem run_routes (hw : w.Bounded A M) (hL : Measurable w.left) (hR : Measurable w.right)
    {f : CompactTree X → ℝ} (hf : TreeTestMeasurable (fun _ : Unit => f)) {C : ℝ} (hC : 0≤C) (hb : ∀ V, ‖f V‖≤C)
    (h : Unused a T l) (σ : Times) :
    (T.retimeClocks σ).run w (σ a) (l.map Prod.fst) f =
      ((routes a l T).map (fun R => R.value w f σ)).sum := by
  induction l generalizing T σ with
  | nil => simp only [routes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,run,Route.value,scan]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [List.map_cons,run,choose_eq w σ x u a T h.head.2,routes]
    refine bind_sum _ _ _ _ (fun s hs => ?_)
    let G (V : CompactTree X) (τ : Times) :=
      (V.retimeClocks τ).run w (τ a) (l.map Prod.fst) f
    refine (push_eq w σ (s := s) (f := fun V τ => (V.retimeClocks τ).run w (σ a) (l.map Prod.fst) f)
      (g := G) (step_bound T hs).fresh rfl (fun z => ?_)).trans ?_
    · simp only [G,Function.update_of_ne (Ne.symm h.head.1)]
    have he : G s.result = fun τ => ((routes a l s.result).map (fun R => R.value w f τ)).sum :=
      funext fun τ => ih (h.tail hs) τ
    rw [Step.cost,he,Draw.sum w σ s.draw _ (Route.value w f) (fun R _ => R.regular hw hL hR hf hC hb)]
    rw [List.map_map]
    rfl

end
end SKSharp.Heat.Placement
