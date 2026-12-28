module
public import SKUpper.Statements.III.RestrictedRanks

@[expose] public section
namespace SKUpper

theorem restrictedRank_of_deps :
    QuantileBorelAndPushforwardStatement → RankSliceProbabilityStatement → RestrictedRankStatement := by
  intro pushforward probability η finite positive
  obtain ⟨measurable, whole⟩ := pushforward η finite positive
  exact ⟨measurable, whole, probability η finite positive⟩

end SKUpper
