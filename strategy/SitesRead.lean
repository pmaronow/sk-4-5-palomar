module
public import SitesTree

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

mutual
  theorem occurrence (x : X) (s : Configuration n) :
      ∀ (t : CompactShape X) (σ : Outcome (Configuration n) t), occurs x s t σ →
        occurs x (siteSpinPermutation π s) t (act π t σ)
    | .leaf _, _, h => ⟨h.1,congrArg (siteSpinPermutation π) h.2⟩
    | .fork _, _, h => forest_occurrence x s _ _ h
  theorem forest_occurrence (x : X) (s : Configuration n) :
      ∀ (t : CompactForestShape X) (σ : ForestOutcome (Configuration n) t), occursForest x s t σ →
        occursForest x (siteSpinPermutation π s) t (actForest π t σ)
    | .nil, _, h => False.elim h
    | .cons t ts, σ, h =>
      h.imp (occurrence x s t σ.1) (forest_occurrence x s ts σ.2)
end

lemma read_eq (x : X) {t : CompactShape X} (σ : Outcome (Configuration n) t)
    (hc : (shapeLabels t).count x = 1) :
    readName t (act π t σ) x = siteSpinPermutation π (readName t σ x) := by
  have hx : x ∈ shapeLabels t := Multiset.count_pos.mp (by omega)
  obtain ⟨s,hs⟩ := occurs_exists x t σ hx
  rw [readName_of_occurs t σ x hc.le hs,
    readName_of_occurs t _ x hc.le (occurrence π x s t σ hs)]

def permute {M : Finset X} (w : Assignment (Configuration n) M) :
    Assignment (Configuration n) M := fun x => siteSpinPermutation π (w x)

lemma readNames_eq (M : Finset X) {t : CompactShape X} (σ : Outcome (Configuration n) t)
    (hc : ∀ x ∈ M, (shapeLabels t).count x = 1) :
    readNames M t (act π t σ) = permute π (readNames M t σ) := by
  funext x
  exact read_eq π (t := t) x.val σ (hc _ x.property)

open SpinGlass.Targets

lemma overlap_eq (x y : Configuration n) :
    overlap n (siteSpinPermutation π x) (siteSpinPermutation π y) = overlap n x y := by
  simp only [overlap,siteSpinPermutation_apply]
  rw [Equiv.sum_comp π (fun i => Paper.spinSign (x i)*Paper.spinSign (y i))]

end
end SKSharp.Heat.Sites
