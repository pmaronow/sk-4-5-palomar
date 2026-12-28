module
public import PlacementBounds

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

variable (w : CompactWeights) (σ : Times)

theorem push_eq {s : Step Y} (h : ∀ r∈s.draw.fresh, r=u) {f g : Y → Times → ℝ}
    (h₀ : f s.result σ = g s.result σ)
    (h₁ : ∀ z, f s.result (Function.update σ u z) = g s.result (Function.update σ u z)) :
    s.cost w σ f = s.cost w σ g := by
  cases s with
  | mk d t =>
    cases d with
    | stay => exact h₀
    | join p k => exact congrArg ((w.left (σ p)-(k:ℝ)*w.right (σ p))*·) h₀
    | birth r a b =>
      have hr : r=u := h r (by simp [Draw.fresh])
      subst r
      simp only [Step.cost,Draw.apply,h₁]

private theorem push_map (ss : List (Step Y)) (g : Y → X)
    (h : ∀ s∈ss, ∀ r∈s.draw.fresh, r=u) (f : X → Times → ℝ) (F : Y → Times → ℝ)
    (h₀ : ∀ V, f (g V) σ=F V σ) (h₁ : ∀ V z, f (g V) (Function.update σ u z)=F V (Function.update σ u z)) :
    ((ss.map (Step.map g)).map (Step.cost w σ f)).sum = (ss.map (Step.cost w σ F)).sum := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro s hs
  exact push_eq w σ (f := fun y => f (g y)) (g := F) (h s hs) (h₀ s.result) (h₁ s.result)

mutual
  theorem choose_eq (x : X) (u a : ClockLevel) (T : CompactTree X) (hu : u∉T.forkNodes) (f : CompactTree X → ℝ) :
      (T.retimeClocks σ).choose w x (σ a) f =
        ((steps x u a T).map (Step.cost w σ (fun U τ => f (U.retimeClocks τ)))).sum := by
    cases T with
    | leaf A =>
      simp only [CompactTree.retimeClocks,CompactTree.choose,steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Step.cost,Draw.apply,Draw.domain,retimeBranch,Function.update_self,add_zero]
      rw [sub_eq_add_neg]
    | fork p cs =>
      simp only [forkNodes,Finset.mem_insert,not_or] at hu
      have h := push_map w σ (forestSteps x u p cs) (CompactTree.fork p)
        (fun _ hd => (forest_bound cs hd).fresh) (fun V τ => f (V.retimeClocks τ))
        (fun d τ => f (.fork (σ p) (d.retimeClocks τ))) (fun _ => rfl)
        (fun d z => by simp only [CompactTree.retimeClocks,Function.update_of_ne (Ne.symm hu.1)])
      rw [CompactTree.retimeClocks,CompactTree.choose,steps,List.map_append,List.sum_append,h,←chooseForest_eq x u p cs hu.2
        (fun d => f (.fork (σ p) d))]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Step.cost,Draw.apply,Draw.domain,
        retimeBranch,Function.update_self,CompactTree.retimeClocks,CompactForest.retimeClocks,CompactForest.retimeLength,
        retimeTwig,Function.update_of_ne (Ne.symm hu.1),update_forest _ _ hu.2,add_zero]
      ring
  termination_by structural T

  theorem chooseForest_eq (x : X) (u a : ClockLevel) (cs : CompactForest X) (hu : u∉forestForkNodes cs)
      (f : CompactForest X → ℝ) : chooseChildren w x (σ a) (cs.retimeClocks σ) f =
        ((forestSteps x u a cs).map (Step.cost w σ (fun d τ => f (d.retimeClocks τ)))).sum := by
    cases cs with
    | nil => rfl
    | cons T cs =>
      simp only [forestForkNodes,Finset.mem_union,not_or] at hu
      have h₁ := push_map w σ (steps x u a T) (fun V => CompactForest.cons V cs)
        (fun _ hd => (step_bound T hd).fresh) (fun d τ => f (d.retimeClocks τ))
        (fun V τ => f (.cons (V.retimeClocks τ) (cs.retimeClocks σ))) (fun _ => rfl)
        (fun V z => by simp only [CompactForest.retimeClocks,update_forest _ _ hu.2])
      have h₂ := push_map w σ (forestSteps x u a cs) (CompactForest.cons T)
        (fun _ hd => (forest_bound cs hd).fresh) (fun d τ => f (d.retimeClocks τ))
        (fun d τ => f (.cons (T.retimeClocks σ) (d.retimeClocks τ))) (fun _ => rfl)
        (fun d z => by simp only [CompactForest.retimeClocks,update_old _ _ hu.1])
      rw [CompactForest.retimeClocks,chooseChildren,forestSteps,List.map_append,List.sum_append,h₁,h₂,
        choose_eq x u a T hu.1,chooseForest_eq x u a cs hu.2]
  termination_by structural cs
end

end
end SKSharp.Heat.Placement
