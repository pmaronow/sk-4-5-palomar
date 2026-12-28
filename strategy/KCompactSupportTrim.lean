module
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.run_congr_support_trim (w : CompactWeights) (J : Set ClockLevel) (hJ : w.free J=0)
    (a : ClockLevel) (xs : List X) (T : CompactTree X) (ho : T.orderedForks)
    (keep : X → Prop) (hkeep : ∀ x∈xs, ¬keep x) (f g : CompactTree X → ℝ)
    (he : ∀ U, T.InsertionSupport J xs U → U.trimKeep keep=T.trimKeep keep → f U=g U) :
    T.run w a xs f = T.run w a xs g := by
  let F (U : CompactTree X) := if U.trimKeep keep=T.trimKeep keep then f U else g U
  calc
    _ = T.run w a xs F := T.run_congr_ignoredTrim w a xs ho keep hkeep _ _
      (fun U _ hU => (ite_eq_left hU).symm)
    _ = _ := T.run_congr_support w J hJ a xs ho _ _ (fun U hU => by
      unfold F
      split_ifs with h
      · exact he U hU h
      · rfl)

end
end SKSharp.Heat
