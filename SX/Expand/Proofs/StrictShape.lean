module
public import SX.Expand.Statements.StrictBase

namespace SKSharp.Expand.Proofs

open SKSharp.Heat SKSharp.Heat.Placement

private theorem occupied_comb_aux {X : Type} (x y : X) (p : ClockLevel) :
    ∀ b : Observations X, (combTree x y p b).occupied
  | [] => by
      rw [comb_empty]
      simp [SKSharp.Scalar.scalarPairTree, CompactTree.occupied,
        CompactForest.occupied, CompactForest.length, CompactTree.twig]
  | (q, c, d) :: s => by
      rw [comb_cons]
      have ih := occupied_comb_aux x y p s
      simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length,
        CompactTree.twig, ih]

private theorem map_fst_jointPast_aux {j : ℕ} (u : Fin j → ClockLevel) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  change ((List.ofFn (fun i => (u i,
    (Sum.inl ((some i, false) : SKSharp.JointName j) :
      SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
    (Sum.inl ((some i, true) : SKSharp.JointName j) :
      SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))))).map Prod.fst) = List.ofFn u
  rw [List.map_ofFn]
  rfl

public theorem StrictShape : SKSharp.expStrictShapeStatement := by
  unfold SKSharp.expStrictShapeStatement
  intro D j x hx
  change (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
    ∀ p ∈ List.ofFn x.1 ++ [x.2],
      p ∈ Set.Ioo (0 : SKUpper.Level) 1 ∩ SKUpper.freeSupport D at hx
  constructor
  · change StrictAt 0 (combTree (.inl (none, false)) (.inl (none, true))
      x.2 (SKSharp.jointPast x.1))
    rw [comb_order]
    rw [map_fst_jointPast_aux]
    apply List.pairwise_cons.mpr
    constructor
    · intro t ht
      exact (hx.2 t ht).1.1
    · exact hx.1
  · exact occupied_comb_aux _ _ _ _

end SKSharp.Expand.Proofs
