module

public import SX.Short.Statements.GrowthPartition
public import SX.Short.Assembly.GrowthCut

@[expose] public section

open Filter

namespace SKSharp
noncomputable section

theorem growth_partition_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (s : GrowthSlicesStatement) (r : GrowthMixedRankStatement) (a : GrowthMixedBudgetStatement)
    (u : GrowthSuffixStatement) (h : GrowthFirstUnaryStatement) (f : GrowthFirstMixedStatement)
    (l : GrowthLaterStatement) : GrowthPartitionStatement := by
  intro ex er p
  have d := growth_both b (v ex er)
  have i := growth_both d (growth_next d s)
  have m := growth_next (growth_both b (growth_next b r)) a
  have first := growth_next i h
  have mixed := growth_next (growth_both i m) f
  have later := growth_next (growth_both i (growth_next d u)) l
  filter_upwards [first p,mixed p,later p] with k hf hm hl
  filter_upwards [hf,hm,hl] with N af am al
  intro R w
  rcases Nat.eq_zero_or_pos R.m with hz|hp
  · rcases w.kind with h1|⟨h2,_⟩
    · exact af R hz w h1
    · exact am R hz w h2
  · exact al R hp w

end
end SKSharp
