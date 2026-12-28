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

theorem fork_share_stable (S : Spine X) (P : CompactForest X) (p p' : Level) (x y : X) :
    (S.plug (.fork p P)).shareLeaf x y ↔ (S.plug (.fork p' P)).shareLeaf x y := by
  induction S with
  | hole => rfl
  | fork q L S R ih =>
    simp only [Spine.plug,shareLeaf,Rearranged.append_share,shareLeafForest,ih]

theorem fork_level_stable (S : Spine X) (P : CompactForest X) (p p' : Level) (x y : X)
    (hp : x∈forestLabels P → y∈forestLabels P →
      sharedLevelForest x y p P = sharedLevelForest x y p' P)
    (hx : x∈(S.plug (.fork p P)).labels) (hy : y∈(S.plug (.fork p P)).labels) :
    (S.plug (.fork p P)).sharedLevel x y = (S.plug (.fork p' P)).sharedLevel x y := by
  induction S with
  | hole => exact hp hx hy
  | fork q L S R ih =>
    have hL : (S.plug (.fork p' P)).labels = (S.plug (.fork p P)).labels := by
      simp only [Spine.plug_labels,CompactTree.labels]
    simp only [Spine.plug,sharedLevel,Rearranged.append_level,sharedLevelForest,hL]
    split_ifs with h
    · rw [ih h.1 h.2]
    · rfl

theorem compatible_level {A : Finset I} {a b : I → X}
    (hc : Compatible T A a b)
    (hn : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    {i : I} (hi : i∈A)
    (hx : a i∈(S.plug (.fork p (indexedForest T))).labels)
    (hy : b i∈(S.plug (.fork p (indexedForest T))).labels) (p' : Level) :
    (S.plug (.fork p (indexedForest T))).sharedLevel (a i) (b i) =
      (S.plug (.fork p' (indexedForest T))).sharedLevel (a i) (b i) := by
  refine fork_level_stable S _ _ _ _ _ ?_ hx hy
  intro hx' hy'
  have hd := forest_nodup hn
  obtain ⟨r,hr⟩ := (mem_indexedForest_labels T _).mp hx'
  obtain ⟨s,hs⟩ := (mem_indexedForest_labels T _).mp hy'
  have e := (activeChild_some T hd _ _).mpr hr
  have e' := (activeChild_some T hd _ _).mpr hs
  have h := (hc i hi r (by rw [pairChild,e])).2
  rw [e'] at h
  obtain rfl := Option.some.inj (h.resolve_left (by simp))
  have hlev (u : Level) : sharedLevelForest (a i) (b i) u (indexedForest T) = (T s).sharedLevel (a i) (b i) :=
    sharedLevel_indexedFork_of_same u _ _ T s ⟨hr,hs⟩ (fun j hj h => hj (unique_child_index T hd h.1 hr))
  rw [hlev,hlev]

end
end SKSharp.Heat.Cubic
