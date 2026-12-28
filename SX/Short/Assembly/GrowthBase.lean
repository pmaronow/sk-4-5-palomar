module

public import SX.Short.Statements.GrowthBase

@[expose] public section

open MeasureTheory Filter

namespace SKSharp
noncomputable section

theorem growth_both {F G : GrowthRule} (f : GrowthReady F) (g : GrowthReady G) :
    GrowthReady (growthBoth F G) := by
  intro p
  filter_upwards [f p,g p] with k hf hg
  filter_upwards [hf,hg] with N af ag
  exact fun R => ⟨af R,ag R⟩

theorem growth_next {F G : GrowthRule} (f : GrowthReady F) (g : GrowthNext F G) :
    GrowthReady G := by
  intro p
  obtain ⟨j,hj⟩ := (f p).exists
  filter_upwards [g p j] with k hk
  filter_upwards [hj,hk] with N a b
  exact fun R => b R (a R)

theorem growth_base_of_parts (s : GrowthScalesStatement) (r : GrowthRanksStatement)
    (o : GrowthOrdersStatement) (m : GrowthMomentsStatement) : GrowthBaseStatement := by
  have b := growth_both s (growth_next s r)
  exact growth_both b (growth_both (growth_next s o) (growth_next b m))

end
end SKSharp
