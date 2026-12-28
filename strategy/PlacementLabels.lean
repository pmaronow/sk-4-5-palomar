module
public import PlacementWeight
public import HeatChoiceSupport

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

def Draw.added (σ : Times) : Draw → Option ClockLevel
  | .birth u _ _ => some (σ u)
  | _ => none

mutual
  theorem step_realize (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s∈steps x u a T) (h : s.draw.Allows σ)
      (ho : (T.retimeClocks σ).orderedForks) (hl : (T.retimeClocks σ).occupied) :
      ChoiceResult x (σ a) (T.retimeClocks σ) (s.draw.added σ) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · exact choiceResult_leaf x _ _
      · exact choiceResult_branch h.1 (by rintro _ _ ⟨⟩) trivial trivial
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with ⟨d,hd,rfl⟩|rfl|rfl
      · obtain ⟨hr,hne⟩ := step_forest_realize σ x u p cs hd h ho hl.2
        exact hr.fork hne
      · exact choiceResult_atFork x _ _ ho hl
      · exact choiceResult_branch h.1 (by rintro _ _ ⟨⟩; exact h.2) ho hl
  termination_by structural T

  theorem step_forest_realize (σ : Times) (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s∈forestSteps x u a cs) (h : s.draw.Allows σ)
      (ho : orderedForest (σ a) (cs.retimeClocks σ)) (hl : (cs.retimeClocks σ).occupied) :
      ForestChoiceResult x (σ a) (cs.retimeClocks σ) (s.draw.added σ) (s.result.retimeClocks σ) ∧
        (s.result.retimeClocks σ).length≠0 := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      rcases hs with ⟨d,hd,rfl⟩|⟨d,hd,rfl⟩
      · have h₀ := step_realize σ x u a T hd h ho.2.1 hl.1
        exact ⟨h₀.left ho hl.2,by simp [Step.map,CompactForest.length]⟩
      · have h₀ := step_forest_realize σ x u a cs hd h ho.2.2 hl.2
        exact ⟨h₀.1.right ho hl.1,by simp [Step.map,CompactForest.length]⟩
  termination_by structural cs
end

theorem route_realize (σ : Times) (hr : R∈routes a l T) (h : R.allowed σ)
    (ho : (T.retimeClocks σ).orderedForks) (hl : (T.retimeClocks σ).occupied) :
    let U := R.tree.retimeClocks σ
    U.orderedForks ∧ U.occupied ∧ U.labels = (↑(l.map Prod.fst) : Multiset X) + (T.retimeClocks σ).labels ∧
    ∀ keep : X → Prop, (∀ z∈l, ¬keep z.1) → U.trimKeep keep = (T.retimeClocks σ).trimKeep keep := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hr
    subst R
    simp [ho,hl]
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hr
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    have hg := step_realize σ x u a T hs (h s.draw (List.mem_cons_self ..)) ho hl
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ih hr' (fun d hd => h d (List.mem_cons_of_mem _ hd)) hg.ordered hg.occupied
    refine ⟨h₀,h₁,?_,fun keep hk => ?_⟩
    · simp only [Route.cons,h₂,hg.labels,List.map_cons,← Multiset.cons_coe,cons_add,add_cons]
    exact (h₃ keep (fun j hj => hk j (List.mem_cons_of_mem _ hj))).trans
      (hg.pruned keep (hk _ (List.mem_cons_self ..)))

end
end SKSharp.Heat.Placement
