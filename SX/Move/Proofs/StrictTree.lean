module
public import SX.Move.Statements.Continuation

namespace SKSharp.Move.Proofs

private theorem past_clocks {j : ℕ} (u : Fin j → SKUpper.Level) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  simp [SKSharp.jointPast, List.map_ofFn, Function.comp_def]

private theorem snoc_ofFn {j : ℕ} (u : Fin j → SKUpper.Level) (a : SKUpper.Level) :
    List.ofFn (Fin.snoc u a : Fin (j+1) → SKUpper.Level) = List.ofFn u ++ [a] := by
  rw [List.ofFn_succ']
  simp

private theorem tree_strict_iff {j : ℕ} (x : SKSharp.JointTimes j) (a : SKUpper.Level) :
    SKSharp.Heat.Placement.StrictAt a (SKSharp.jointTree x) ↔
      List.Pairwise (· < ·) (a :: (List.ofFn x.1 ++ [x.2])) := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_order, past_clocks]

private theorem clocks_move {j : ℕ} (x : SKSharp.JointTimes j) (v : SKUpper.Level) :
    (SKSharp.jointPast (SKSharp.moveStage x v).1).map Prod.fst = List.ofFn x.1 ++ [x.2] := by
  rw [past_clocks]
  exact snoc_ofFn x.1 x.2

public theorem StrictTree : SKSharp.MoveStrictTreeStatement := by
  intro D j x hx
  obtain ⟨hpair, hmem⟩ := hx
  have hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], 0 < p := fun p hp => (hmem p hp).1.1
  have hlt : ∀ p ∈ List.ofFn x.1 ++ [x.2], p < 1 := fun p hp => (hmem p hp).1.2
  have hx2 : x.2 ∈ List.ofFn x.1 ++ [x.2] := List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
  have hx2lt : x.2 < 1 := hlt _ hx2
  have hx2pos : 0 < x.2 := hpos _ hx2
  have hle : ∀ z ∈ List.ofFn x.1 ++ [x.2], z ≤ x.2 := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact le_of_lt ((List.pairwise_append.mp hpair).2.2 z h x.2 (List.mem_singleton_self _))
    · exact le_of_eq (List.mem_singleton.mp h)
  have hbelow : ∀ z ∈ List.ofFn x.1 ++ [x.2], ∀ w : SKUpper.Level, x.2 < w → z < w :=
    fun z hz w hw => lt_of_le_of_lt (hle z hz) hw
  refine ⟨?_, hx2lt, ?_, ?_, ?_⟩
  · rw [tree_strict_iff]
    exact List.pairwise_cons.mpr ⟨fun b hb => hpos b hb, hpair⟩
  · rw [clocks_move]
    exact hx2
  · intro z hz
    rw [clocks_move] at hz
    exact hle z hz
  · intro v hv
    refine ⟨?_, ?_⟩
    · refine (tree_strict_iff (SKSharp.moveStage x v) 0).mpr ?_
      have e : List.ofFn (SKSharp.moveStage x v).1 = List.ofFn x.1 ++ [x.2] :=
        snoc_ofFn x.1 x.2
      show List.Pairwise (· < ·) (0 :: (List.ofFn (SKSharp.moveStage x v).1 ++ [v]))
      rw [e]
      have hMpos : ∀ b ∈ List.ofFn x.1 ++ [x.2] ++ [v], 0 < b := by
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · exact hpos b h
        · obtain rfl := List.mem_singleton.mp h
          exact lt_trans hx2pos hv
      have hM : List.Pairwise (· < ·) (List.ofFn x.1 ++ [x.2] ++ [v]) := by
        refine List.pairwise_append.mpr ⟨hpair, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        exact hbelow a ha v hv
      exact List.pairwise_cons.mpr ⟨hMpos, hM⟩
    · rw [clocks_move]
      intro h
      exact lt_irrefl v (hbelow v h v hv)

end SKSharp.Move.Proofs
