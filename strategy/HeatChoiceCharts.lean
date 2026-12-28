module
public import HeatPositiveChoice

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {A B X : Type}

inductive ChoiceChart (A : Type) where
  | atom (weight : ℝ) (outcome : A)
  | edge (domain : Set ClockLevel) (outcome : ClockLevel → A)

namespace ChoiceChart

def map (f : A → B) : ChoiceChart A → ChoiceChart B
  | .atom c u => .atom c (f u)
  | .edge s u => .edge s (f ∘ u)

def apply (ν : Measure ClockLevel) (f : A → ℝ) : ChoiceChart A → ℝ
  | .atom c u => c*f u
  | .edge d u => ∫ q in d, f (u q) ∂ν

@[simp] theorem apply_map (ν : Measure ClockLevel) (f : B → ℝ) (g : A → B) (C : ChoiceChart A) :
    (C.map g).apply ν f = C.apply ν (f ∘ g) := by cases C <;> rfl

def supported (p : A → Prop) : ChoiceChart A → Prop
  | .atom _ u => p u
  | .edge s u => ∀ q∈s, p (u q)

@[simp] theorem supported_map (p : B → Prop) (g : A → B) (C : ChoiceChart A) :
    (C.map g).supported p ↔ C.supported (p ∘ g) := by cases C <;> rfl

def goodWeights (R : ℝ) : ChoiceChart A → Prop
  | .atom c _ => 0≤c ∧ c≤R
  | .edge _ _ => True

@[simp] theorem goodWeights_map (R : ℝ) (g : A → B) (C : ChoiceChart A) :
    (C.map g).goodWeights R ↔ C.goodWeights R := by cases C <;> rfl

def measurableDomain : ChoiceChart A → Prop
  | .atom _ _ => True
  | .edge s _ => MeasurableSet s

theorem apply_congr (ν : Measure ClockLevel) {f g : A → ℝ} {C : ChoiceChart A}
    (hC : C.measurableDomain) (h : C.supported (fun u => f u=g u)) : C.apply ν f=C.apply ν g := by
  cases C with
  | atom c u => exact congrArg (c*·) h
  | edge s u => exact setIntegral_congr_fun hC h

end ChoiceChart

namespace CompactTree

mutual
  def choiceCharts (w : CompactWeights) (x : X) (a : ClockLevel) : CompactTree X → List (ChoiceChart (CompactTree X))
    | .leaf M => [.atom 1 (.leaf (x ::ₘ M)),.edge (Ioc a 1) (fun q => branchAt q x (.leaf M))]
    | .fork q cs => [.atom (((cs.length:ℝ)-1)*w.right q) (.fork q (.cons (twig x) cs)),
        .edge (Ioo a q) (fun z => branchAt z x (.fork q cs))] ++
        (forestChoiceCharts w x q cs).map (ChoiceChart.map (.fork q))

  def forestChoiceCharts (w : CompactWeights) (x : X) (a : ClockLevel) : CompactForest X → List (ChoiceChart (CompactForest X))
    | .nil => []
    | .cons T ts => (choiceCharts w x a T).map (ChoiceChart.map (fun U => .cons U ts)) ++
        (forestChoiceCharts w x a ts).map (ChoiceChart.map (.cons T))
end

mutual
  theorem choiceCharts_sum (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactTree X) (f : CompactTree X → ℝ) :
      ((choiceCharts w x a T).map (ChoiceChart.apply w.free f)).sum = choosePositive w x a T f := by
    cases T with
    | leaf M => simp only [choiceCharts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ChoiceChart.apply,one_mul,add_zero,choosePositive]
    | fork q cs =>
      rw [choiceCharts,List.map_append,List.sum_append,List.map_map]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ChoiceChart.apply,add_zero]
      rw [show (ChoiceChart.apply w.free f ∘ ChoiceChart.map (.fork q)) =
        ChoiceChart.apply w.free (fun ds => f (.fork q ds)) by funext C; apply ChoiceChart.apply_map]
      rw [forestChoiceCharts_sum,choosePositive]
      ring
  termination_by structural T

  theorem forestChoiceCharts_sum (w : CompactWeights) (x : X) (a : ClockLevel) (ts : CompactForest X) (f : CompactForest X → ℝ) :
      ((forestChoiceCharts w x a ts).map (ChoiceChart.apply w.free f)).sum = chooseForestPositive w x a ts f := by
    cases ts with
    | nil => rfl
    | cons T ts =>
      rw [forestChoiceCharts,List.map_append,List.sum_append,List.map_map,List.map_map]
      rw [show (ChoiceChart.apply w.free f ∘ ChoiceChart.map (fun U => .cons U ts)) =
        ChoiceChart.apply w.free (fun U => f (.cons U ts)) by funext C; apply ChoiceChart.apply_map]
      rw [show (ChoiceChart.apply w.free f ∘ ChoiceChart.map (.cons T)) =
        ChoiceChart.apply w.free (fun us => f (.cons T us)) by funext C; apply ChoiceChart.apply_map]
      rw [choiceCharts_sum,forestChoiceCharts_sum,chooseForestPositive]
  termination_by structural ts
end

mutual
  theorem choiceCharts_length (w : CompactWeights) (x : X) (a : ClockLevel) (T : CompactTree X) :
      (choiceCharts w x a T).length=2*T.size := by
    cases T with
    | leaf => rfl
    | fork q cs => simp [choiceCharts,forestChoiceCharts_length,CompactTree.size,Nat.mul_add]; omega
  termination_by structural T

  theorem forestChoiceCharts_length (w : CompactWeights) (x : X) (a : ClockLevel) (ts : CompactForest X) :
      (forestChoiceCharts w x a ts).length=2*ts.size := by
    cases ts with
    | nil => rfl
    | cons T ts => simp [forestChoiceCharts,choiceCharts_length,forestChoiceCharts_length,CompactForest.size,Nat.mul_add]
  termination_by structural ts
end

end CompactTree
end
end SKSharp.Heat
