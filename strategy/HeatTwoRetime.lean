module
public import HeatTwoInternal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

open SKSharp.Scalar

variable {S : Spine X} {p p' : Level} {T : Fin k → CompactTree X} {x y : X} {r : Fin k}

mutual
  theorem retime_split (σ : ClockLevel → ClockLevel) (x y : X) (V : CompactTree X)
      (hx : x∈V.labels) (hy : y∈V.labels) (hs : ¬ V.shareLeaf x y) :
      (V.retimeClocks σ).sharedLevel x y = σ (V.sharedLevel x y) := by
    cases V with
    | leaf A => exact False.elim (hs ⟨hx,hy⟩)
    | fork q cs => exact retime_split_forest σ x y q cs hs
  termination_by structural V

  theorem retime_split_forest (σ : ClockLevel → ClockLevel) (x y : X) (q : ClockLevel)
      (cs : CompactForest X) (hs : ¬ shareLeafForest x y cs) :
      sharedLevelForest x y (σ q) (cs.retimeClocks σ) = σ (sharedLevelForest x y q cs) := by
    cases cs with
    | nil => rfl
    | cons V vs =>
      simp only [CompactForest.retimeClocks,sharedLevelForest,retime_labels]
      split_ifs with h
      · exact retime_split σ x y V h.1 h.2 (fun e => hs (Or.inl e))
      exact retime_split_forest σ x y q vs (fun e => hs (Or.inr e))
  termination_by structural cs
end

theorem Internal.mem (h : Internal T x y r) (hn : (forestLabels (indexedForest T)).Nodup) :
    (T r).sharedLevel x y∈(T r).forkNodes :=
  sharedLevel_mem (child_nodup hn r) h.first h.second h.split

theorem Internal.clock (h : Internal T x y r) (σ : Placement.Times) :
    ((T r).retimeClocks σ).sharedLevel x y=σ ((T r).sharedLevel x y) :=
  retime_split σ _ _ _ h.first h.second h.split

end
end SKSharp.Heat.Cubic
