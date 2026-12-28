module

public import SX.Short.Statements.GrowthTransfer
public import SX.Short.Assembly.GrowthCut
public import SX.Short.Assembly.GrowthThermal

@[expose] public section

namespace SKSharp
noncomputable section

theorem growth_replacement_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (s : GrowthScreenStatement) (u : GrowthUnaryStatement) (a : GrowthSlotLossStatement)
    (t : GrowthTelescopingStatement) (r : GrowthReplacementRateStatement) :
    GrowthReplacementStatement := by
  intro ex er
  have d := growth_both b (v ex er)
  have g := growth_next b (a er.2.2.1)
  have h := growth_next (growth_both d (growth_both (growth_next d s) g)) (t ex.2.2.1)
  exact growth_next (growth_both b (growth_both (growth_next b u) (growth_both g h))) r

theorem growth_terminal_of_parts (b : GrowthBaseStatement) (v : GrowthBlocksStatement)
    (p : GrowthPruneChargeStatement) (s : GrowthStrictSlopeStatement)
    (a : GrowthTerminalTraceStatement) : GrowthTerminalStatement := by
  intro ex er
  have c := growth_next b (p ex.2.2.2.1)
  have t := growth_next (growth_both b c) (s ex.2.2.2.1 er.1)
  exact growth_next (growth_both (growth_both b (v ex er)) t) (a ex.2.2.2.2)

end
end SKSharp
