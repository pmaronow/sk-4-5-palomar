module
public import SpinePrune
public import SitesAverage

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open CompactTree Deletion
variable {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {T U : CompactTree X} {L R : CompactForest X} {keep : X → Prop}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

def Before (a : ClockLevel) (T : CompactTree X) :=
  ∀ p cs, T = .fork p cs → a < p

lemma no_twig (hx : ¬keep x) : (twig x).trimKeep keep = none := by
  simp [twig,trimKeep,hx]

lemma no_branch (hx : ¬keep x) (a : ClockLevel) (T : CompactTree X) :
    (branchAt a x T).trimKeep keep = T.trimKeep keep := by
  rw [branchAt,trim_fork,CompactForest.trimKeep,CompactForest.trimKeep,CompactForest.trimKeep,
    no_twig hx]
  cases T.trimKeep keep <;> rfl

mutual
  theorem choice_keep (w : CompactWeights) (hx : ¬keep x) (a : ClockLevel) (T : CompactTree X)
      (ho : T.orderedForks) (f g : CompactTree X → ℝ)
      (e : ∀ U, U.orderedForks → (Before a T → Before a U) →
        U.trimKeep keep = T.trimKeep keep → f U = g U) :
      T.choose w x a f = T.choose w x a g := by
    cases T with
    | leaf A =>
      rw [choose,choose,e (.leaf (x ::ₘ A)) trivial (by rintro _ _ _ ⟨⟩)
        (by simp [trimKeep,hx])]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      exact e _ ⟨by rintro _ _ ⟨⟩,trivial,by rintro _ _ ⟨⟩,trivial,trivial⟩
        (by rintro _ _ _ ⟨⟩; exact hz.1) (no_branch hx _ _)
    | fork p l =>
      rw [choose,choose,e (.fork p (.cons (twig x) l)) ⟨by rintro _ _ ⟨⟩,trivial,ho⟩
        (by rintro h _ _ ⟨⟩; exact h _ _ rfl)
        (by rw [trim_fork,trim_fork,CompactForest.trimKeep,no_twig hx])]
      apply congrArg₂ (· - ·)
      · exact congrArg (· + _) (forest_keep w hx p l ho (fun r => f (.fork p r))
          (fun r => g (.fork p r)) (fun r hr he => e (.fork p r) hr
            (by rintro h _ _ ⟨⟩; exact h _ _ rfl) (by rw [trim_fork,trim_fork,he])))
      · apply setIntegral_congr_fun measurableSet_Ioo
        intro z hz
        exact e _ ⟨by rintro _ _ ⟨⟩; exact hz.2, ho,by rintro _ _ ⟨⟩,trivial,trivial⟩
          (by rintro _ _ _ ⟨⟩; exact hz.1) (no_branch hx _ _)
  termination_by structural T

  theorem forest_keep (w : CompactWeights) (hx : ¬keep x) (a : ClockLevel) (L : CompactForest X)
      (ho : orderedForest a L) (f g : CompactForest X → ℝ)
      (e : ∀ U, orderedForest a U → U.trimKeep keep = L.trimKeep keep → f U = g U) :
      chooseChildren w x a L f = chooseChildren w x a L g := by
    cases L with
    | nil => rfl
    | cons t ts =>
      rw [chooseChildren,chooseChildren]
      exact congrArg₂ (· + ·)
        (choice_keep w hx a t ho.2.1 _ _ (fun u hu h he => e _ ⟨h ho.1,hu,ho.2.2⟩
          (by rw [CompactForest.trimKeep,CompactForest.trimKeep,he])))
        (forest_keep w hx a ts ho.2.2 _ _ (fun r hr he => e _ ⟨ho.1,ho.2.1,hr⟩
          (by rw [CompactForest.trimKeep,CompactForest.trimKeep,he])))
  termination_by structural L
end

end
end SKSharp.Heat.Sites
