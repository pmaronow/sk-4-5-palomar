module
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

def scalarPrimitiveInterior (D : Trial) (w : Level) : ℝ :=
  -oneOriginalBothFreshQuadratic D (Function.invFun (varianceMap D) w)

def scalarPrimitive (D : Trial) (w : Level) : ℝ :=
  if w = 0 then limUnder (𝓝[Ioi (0 : Level)] 0) (scalarPrimitiveInterior D)
  else if w = 1 then limUnder (𝓝[Iio (1 : Level)] 1) (scalarPrimitiveInterior D)
  else scalarPrimitiveInterior D w

def singleForkNearCost (D : Trial) (j : ℕ) (b : ℝ) (J : Set Level) : ℝ :=
  (clockMass D.N D.β D.ρ * bandValue D.s j)⁻¹ +
    b * integratedVariance D ((freeMeasure D).restrict J) +
    D.ρ * ∫ q in J, |expectedSelfOverlap D q - (q : ℝ)| ∂freeMeasure D

def singleForkFarCost (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (CΔ : ℝ) (j m : ℕ) : ℝ :=
  let v := bandValue D.s j
  let Δ := comparisonWidth D tag CΔ CΔ
  let I := farShell D j m K.far
  v * paddedDefect D + (1 + Δ / v) / clockMass D.N D.β D.ρ +
    ((2 : ℝ) ^ m)⁻¹ * integratedVariance D ((freeMeasure D).restrict I) +
    D.ρ * ∫ q in I, |expectedSelfOverlap D q - (q : ℝ)| ∂freeMeasure D

def singleForkNearDisplacement (D : Trial) (q : Level) : ℝ :=
  scalarDisplacement D (varianceMap D q) - scalarPrimitive D (varianceMap D q)

def singleForkFarDisplacement (D : Trial) (q : Level) : ℝ :=
  scalarDisplacement D (varianceMap D q)

end SKUpper
