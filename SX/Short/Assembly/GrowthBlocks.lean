module

public import SX.Short.Statements.GrowthBlocks
public import SX.Short.Assembly.GrowthBase

@[expose] public section

namespace SKSharp
noncomputable section

theorem growth_blocks_of_parts (b : GrowthBaseStatement) (e : GrowthExpansionStatement)
    (c : GrowthChartStatement) (i : GrowthInvariantStatement) (l : GrowthMarginalsStatement)
    (s : GrowthSlotMomentsStatement) (p : GrowthProductsStatement) (k : GrowthCoefficientsStatement) :
    GrowthBlocksStatement := by
  intro ex er
  have v := growth_both b e
  have a := growth_next b (l ex.2.2.1 er.2.2.1)
  have f := growth_next (growth_both b a) s
  have g := growth_next (growth_both b f) p
  have u := growth_next (growth_both b (growth_both e g)) k
  exact growth_both (growth_both e (growth_next v (c ex.2.2.2.2)))
    (growth_both (growth_next v i) (growth_both f u))

end
end SKSharp
