module
public import SX.Move.Statements.Orders

namespace SKSharp.Move.Proofs

open SKUpper SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

private theorem augment_clocks {P : Type} (B : Observations (Name P)) (p : Level) :
    (jointAugment B p).map Prod.fst = B.map Prod.fst ++ [p] := by
  simp only [jointAugment, List.map_append, List.map_cons, List.map_nil,
    renameObservations_clocks]

private theorem old_clock_lt {P : Type} (a b : P) (B : Observations (Name P)) (p : Level)
    (hS : StrictAt 0 (combTree (.inl a) (.inl b) p B)) :
    ∀ z ∈ B.map Prod.fst, z < p := by
  intro z hz
  have h := (List.pairwise_cons.mp ((comb_order _ _ _ _ _).mp hS)).2
  exact (List.pairwise_append.mp h).2.2 z hz p (List.mem_singleton_self p)

public theorem AugmentWindow : SKSharp.MoveAugmentWindowStatement := by
  intro P a b B p hp hS
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [augment_clocks]
    exact List.mem_append_right _ (List.mem_singleton_self p)
  · intro z hz
    rw [augment_clocks] at hz
    rcases List.mem_append.mp hz with h | h
    · exact (old_clock_lt a b B p hS z h).le
    · obtain rfl := List.mem_singleton.mp h
      exact le_rfl
  · obtain ⟨q, hpq, hq1⟩ := exists_between hp
    refine ⟨q, hpq, hq1, ?_⟩
    have hE : StrictAt 0 (combTree (Sum.inl (jointInclusion P a)) (Sum.inl (jointInclusion P b)) p
        (renameObservations (renameObserved (jointInclusion P)) B)) := by
      rw [comb_order, renameObservations_clocks]
      exact (comb_order _ _ _ _ _).mp hS
    unfold jointAugment
    exact augmentedComb_strict _ _ _ _ _ hE hpq

end SKSharp.Move.Proofs
