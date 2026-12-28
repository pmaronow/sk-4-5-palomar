module
public import SX.Move.Statements.Continuation

namespace SKSharp.Move.Proofs

private theorem names_list_nodup {j : ℕ} (x : SKSharp.JointTimes j) :
    ((SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
      [(Sum.inl (none, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
        Sum.inl (none, true)]).Nodup := by
  rw [List.nodup_append']
  refine ⟨?_, ?_, ?_⟩
  · unfold SKSharp.jointPast
    rw [List.nodup_flatMap]
    refine ⟨fun z hz => ?_, ?_⟩
    · simp only [List.mem_ofFn] at hz
      obtain ⟨k, rfl⟩ := hz
      simp
    · rw [List.pairwise_ofFn]
      intro i k hik
      have hne : i ≠ k := ne_of_lt hik
      dsimp only [Function.onFun]
      refine List.disjoint_left.2 ?_
      intro a ha hb
      simp at ha hb
      rcases ha with rfl | rfl <;> simp [hne] at hb
  · simp
  · refine List.disjoint_left.2 ?_
    intro a ha hb
    simp [SKSharp.jointPast] at ha hb
    all_goals aesop

private theorem names_list_mem {j : ℕ} (x : SKSharp.JointTimes j) (o : Option (Fin j) × Bool) :
    (Sum.inl o : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∈
      (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
        [(Sum.inl (none, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
          Sum.inl (none, true)] := by
  rcases o with ⟨_ | i, b⟩ <;> cases b <;> simp [SKSharp.jointPast]

public theorem Names : SKSharp.MoveNamesStatement := by
  intro j x
  have hlab : (SKSharp.jointTree x).labels =
      ↑((SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
        [(Sum.inl (none, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
          Sum.inl (none, true)]) := by
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_labels, ← Multiset.coe_add]
    rfl
  rw [hlab]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (names_list_nodup x))
    (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).nodup).2 ?_
  intro a
  simp only [Finset.mem_val, Multiset.mem_coe]
  rcases a with o | ⟨i, b⟩
  · exact iff_of_true (names_list_mem x o) (SKSharp.Heat.MarkedNames.active_original _ _)
  · have hn : (Sum.inr (i, b) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∉
        SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅ := by
      intro h
      have h' := (SKSharp.Heat.MarkedNames.active_mark (O := SKSharp.JointName j) ∅ i b).1 h
      simp at h'
    refine ⟨fun h => ?_, fun h => absurd h hn⟩
    exfalso
    simp [SKSharp.jointPast] at h

end SKSharp.Move.Proofs
