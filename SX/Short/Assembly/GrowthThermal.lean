module

public import SX.Short.Statements.GrowthThermal
public import SX.Short.Assembly.GrowthBase

@[expose] public section

namespace SKSharp
noncomputable section

theorem growth_degree_of_parts (r : GrowthRankRatesStatement) (e : GrowthErrorRatesStatement)
    (t : GrowthTotalRatesStatement) : GrowthDegreeStatement := by
  intro s hs J
  obtain ⟨a,b,c⟩ := r s hs J
  obtain ⟨u,v⟩ := e s hs J a b c
  exact t s hs J a u v

theorem growth_thermal_of_parts (b : GrowthBaseStatement) (d : GrowthDegreeStatement)
    (u : GrowthUnaryStatement) (a : GrowthPairStatement) (t : GrowthWordStatement) :
    GrowthThermalStatement :=
  growth_next (growth_both b (growth_both (growth_next b u) (growth_next b (a d)))) t

end
end SKSharp
