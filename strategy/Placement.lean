module
public import KClockKnot
public import KCompactWindowSupport

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape CompactTree

set_option maxHeartbeats 800000
variable {X Y : Type} {x : X} {a b p q u v : ClockLevel} {T : CompactTree X} {cs : CompactForest X}

abbrev Times := ClockLevel → ClockLevel

inductive Draw
  | stay
  | join (p : ClockLevel) (k : ℕ)
  | birth (u a : ClockLevel) (b : Option ClockLevel)

def Draw.domain (σ : Times) (a : ClockLevel) : Option ClockLevel → Set ClockLevel
  | none => Ioc (σ a) 1
  | some b => Ioo (σ a) (σ b)

def Draw.apply (w : CompactWeights) (σ : Times) (F : Times → ℝ) : Draw → ℝ
  | .stay => F σ
  | .join p k => (w.left (σ p) - (k:ℝ)*w.right (σ p)) * F σ
  | .birth u a b => -∫ r in domain σ a b, F (Function.update σ u r) ∂w.free

def Draw.slots : Draw → Finset ClockLevel
  | .stay => ∅
  | .join p _ => {p}
  | .birth u a none => {u,a}
  | .birth u a (some b) => {u,a,b}

def Draw.fresh : Draw → List ClockLevel
  | .birth u _ _ => [u]
  | _ => []

structure Step (Y : Type) where
  draw : Draw
  result : Y

def Step.map (f : Y → X) (s : Step Y) : Step X := ⟨s.draw, f s.result⟩

def Step.cost (w : CompactWeights) (σ : Times) (f : Y → Times → ℝ) (s : Step Y) : ℝ :=
  s.draw.apply w σ (f s.result)

@[simp] theorem Step.cost_map (w : CompactWeights) (σ : Times) (f : X → Times → ℝ)
    (g : Y → X) (s : Step Y) :
    (s.map g).cost w σ f = s.cost w σ (fun y => f (g y)) := rfl

mutual
  def steps (x : X) (u a : ClockLevel) : CompactTree X → List (Step (CompactTree X))
    | .leaf A => [⟨.stay,.leaf (x ::ₘ A)⟩,⟨.birth u a none, branchAt u x (.leaf A)⟩]
    | .fork p cs =>
      (forestSteps x u p cs).map (Step.map (.fork p)) ++
      [⟨.join p cs.length,.fork p (.cons (twig x) cs)⟩,⟨.birth u a (some p),branchAt u x (.fork p cs)⟩]
  def forestSteps (x : X) (u a : ClockLevel) : CompactForest X → List (Step (CompactForest X))
    | .nil => []
    | .cons T cs =>
      (steps x u a T).map (Step.map (fun U => .cons U cs)) ++
      (forestSteps x u a cs).map (Step.map (.cons T))
end

theorem update_old (σ : Times) (r : ClockLevel) (h : u∉T.forkNodes) :
    T.retimeClocks (Function.update σ u r) = T.retimeClocks σ :=
  T.retime_congr_forkNodes _ _ (fun p hp => Function.update_of_ne (show p ≠ u from fun he => h (he ▸ hp)) r σ)

theorem update_forest (σ : Times) (r : ClockLevel) (h : u∉forestForkNodes cs) :
    cs.retimeClocks (Function.update σ u r) = cs.retimeClocks σ :=
  cs.retime_congr_forkNodes _ _ (fun p hp => Function.update_of_ne (show p ≠ u from fun he => h (he ▸ hp)) r σ)

mutual
  theorem steps_length (x : X) (u a : ClockLevel) (T : CompactTree X) :
      (steps x u a T).length = 2*T.size := by
    cases T with
    | leaf _ => rfl
    | fork p cs =>
      simp only [steps,List.length_append,List.length_map,List.length_cons,List.length_nil,
        forestSteps_length x u p cs,CompactTree.size]
      omega
  termination_by structural T

  theorem forestSteps_length (x : X) (u a : ClockLevel) (cs : CompactForest X) :
      (forestSteps x u a cs).length = 2*cs.size := by
    cases cs with
    | nil => rfl
    | cons T cs =>
      simp only [forestSteps,List.length_append,List.length_map,steps_length x u a T,
        forestSteps_length x u a cs,CompactForest.size]
      omega
  termination_by structural cs
end

end
end SKSharp.Heat.Placement
