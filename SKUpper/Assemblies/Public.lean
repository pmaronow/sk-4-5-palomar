module
public import SKUpper.Statements.Closure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

theorem upper_of_deps : FiniteSizeStatement → SKMeanBias.FourFifthsStatement := fun h => h.2

theorem upper_from_blocks_of_deps : FiniteSizeAssemblyStatement →
    HardDefectStatement → TimeSumBiasStatement → SKMeanBias.FourFifthsStatement :=
  fun assemble hard sum => (assemble hard sum).2

theorem two_sided_of_deps : SKMeanBias.FourFifthsStatement → SKMeanBias.SlackLowerStatement →
    SKMeanBias.TwoSidedStatement :=
  fun u l β h => ⟨SKMeanBias.thermodynamic_limit β (by linarith), u β h, l β h⟩
end SKUpper
