module

public import SX.Short.Statements.GrowthCut
public import SX.Short.Assembly.GrowthBlocks

@[expose] public section

namespace SKSharp
noncomputable section

theorem growth_site_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (u : GrowthRawCutStatement) (s : GrowthScreenStatement) (a : GrowthSiteMassStatement)
    (t : GrowthSiteNearStatement) : GrowthSiteStatement := by
  intro ex er
  have d := growth_both b (v ex er)
  have c := growth_both (growth_next d s) (growth_next d (u er.2.1))
  have m := growth_next (growth_both d c) (a ex.2.2.1)
  exact growth_next (growth_both d m) (t ex.2.2.2.2 er.1)

theorem growth_fifth_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (f : GrowthFrameStatement) (t : GrowthTruncationStatement)
    (c : GrowthConstantFifthStatement) (e : GrowthEighthNearStatement)
    (a : GrowthFifthNearStatement) : GrowthFifthStatement := by
  intro ex er
  have d := growth_both b (v ex er)
  have u := growth_next b (f ex.2.2.2.1 er.1)
  have g := growth_next (growth_both b (growth_both u (growth_next b t))) c
  have h := growth_next b (e ex.2.2.2.2)
  exact growth_next (growth_both d (growth_both g h)) (a er.1)

theorem growth_cut_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (s : GrowthSiteStatement) (f : GrowthFifthStatement) (t : GrowthCutTraceStatement) :
    GrowthCutStatement := by
  intro ex er
  exact growth_next (growth_both (growth_both b (v ex er)) (growth_both (s ex er) (f ex er)))
    (t ex.2.2.2.1 ex.2.2.2.2)

end
end SKSharp
