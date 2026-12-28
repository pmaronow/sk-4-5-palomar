module
public import EnergyActiveRawKernel
public import PathSpine

@[expose] public section

open MeasureTheory SKUpper SKSharp.Energy
open scoped InnerProductSpace ProbabilityTheory
namespace SKSharp.Heat.Sites
noncomputable section

def stemMean (D : Trial) (z t q p : Level) (U : Option Level) (w : ℝ) (j : ℕ) :=
  ∫ ω, (Path.law D)[Path.sidePair D q w j|Path.past D t] ω *
    ⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D z ω)⟫_ℝ ∂Path.law D

end
end SKSharp.Heat.Sites
