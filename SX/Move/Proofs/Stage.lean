module
public import SX.Move.Statements.Continuation

namespace SKSharp.Move.Proofs

private theorem snoc_coord_continuous {α : Type*} [TopologicalSpace α] (j : ℕ) (i : Fin (j+1)) :
    Continuous (fun p : (Fin j → α) × α => (Fin.snoc (α := fun _ => α) p.1 p.2 : Fin (j+1) → α) i) := by
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact continuous_snd
  | cast k =>
    simp only [Fin.snoc_castSucc]
    exact (continuous_apply k).comp continuous_fst

public theorem Stage : SKSharp.MoveStageStatement := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · unfold SKSharp.moveStage
    refine Continuous.prodMk ?_ continuous_snd
    refine continuous_pi fun i => ?_
    exact (snoc_coord_continuous j i).comp continuous_fst
  · intro x v
    simp [SKSharp.moveStage]
  · intro D rel y hy
    simp only [SKSharp.jointContinuation, Set.mem_ofPred_eq] at hy
    obtain ⟨hpair, hsupp, hlast, hlt⟩ := hy
    have hsnoc := Fin.snoc_init_self y.1
    have hts : List.ofFn (fun i : Fin j => y.1 i.castSucc) ++ [y.1 (Fin.last j)] =
        List.ofFn y.1 := by
      rw [List.ofFn_succ', List.concat_eq_append]
    refine ⟨(fun i : Fin j => y.1 i.castSucc, y.1 (Fin.last j)), ?_, ?_, hlast, hlt⟩
    · simp only [SKSharp.jointDomain, Set.mem_ofPred_eq]
      rw [hts]
      exact ⟨hpair, hsupp⟩
    · exact Prod.ext hsnoc.symm rfl

end SKSharp.Move.Proofs
