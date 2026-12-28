module
public import SKUpper.Assemblies.II.DepartureProjectionV2
public import SKUpper.Statements.II.RankCoefficientExpansionV2

@[expose] public section
namespace SKUpper

theorem ChronologyChoice.selected_mem_completeBlocks {I : Type} (B : ChronologyChoice I)
    (u : Option ℕ) (h j : ℕ) (q : Level) {b : ℕ}
    (hb : chronologicalBlock (B.approx u h q + 1) j = some b) :
    b ∈ B.completeBlocks u h j := by
  simp only [ChronologyChoice.completeBlocks, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨B.selector_in_rangeV2 u h j q hb,
    (chronologicalBlock_end_le hb).trans (Nat.succ_le_succ (B.approxValid u h q))⟩

theorem rankCoefficientExpansionV2_of_deps
    (departure : DepartureProjectionV2Statement)
    (forward : RankCoefficientExpansionForwardHaarPartitionStatement)
    (reverse : RankCoefficientExpansionReverseHaarPartitionStatement)
    (squares : RankCoefficientExpansionChronologySquaresV2Statement)
    (bound : RankCoefficientExpansionJointDepthBoundV2Statement) :
    RankCoefficientExpansionV2Statement :=
  ⟨forward, reverse, squares, bound departure forward reverse squares⟩

end SKUpper
