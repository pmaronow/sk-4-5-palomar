module
public import SX.Mid.Statements.Trial

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

structure MidSurvivorData (D : Trial) (i : ℕ) (far : ℝ) : Prop where
  measurable : MeasurableSet (nativeLongKeep D i far)
  supported : ∀ᵐ q ∂(freeMeasure D).restrict (nativeLongKeep D i far),
    q ∈ nativeLongKeep D i far
  band : (freeMeasure D).restrict (nativeLongKeep D i far) ≤
    (freeMeasure D).restrict (cdfBand D i)
  point : ∀ q ∈ nativeLongKeep D i far,
    q ∈ (hardNear D i far ∩ freeSupport D) ∩ physicalInterior ∧
    |rightCurvature D (varianceMap D q)| ≤ 2*nativeNearHeight D ∧
    |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4
  outside : ∀ q ∈ nativeLongKeep D i far,
    varianceMap D q ∉ curvatureSelection D (scalarNearBand D i far) (nativeNearHeight D)

def MidRestrictionStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (far : ℝ), VarianceClockGeometry D → MidCutData D i far →
    MidSurvivorData D i far

def MidMeanRangeStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (far : ℝ) (η : Measure Level),
    2 ≤ D.N → D.ρ ≤ 1/2 → (∀ᵐ q ∂η, q ∈ hardNear D i far ∩ freeSupport D) →
    ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ (3*far)*bandValue D.s i

def MidRegularCellsStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (far Creg : ℝ), 0 < far → 0 < Creg →
    MidPhysicalData D far Creg → MidSurvivorData D i far →
    let H := rankWidth (radius D.N) (D.ρ/hardStart D.N)
    let B := nativeNearHeight D
    let S := nativeLongKeep D i far
    let η := (freeMeasure D).restrict S
    let F := actualCurvaturePairCell D i S (3*far+1) far Creg H H B
    ∀ j : ℕ, ActualOrderedGeometry D η S H H B (orderedGeneration η F j)

structure MidBandData (D : Trial) (i : ℕ) (far Creg : ℝ) : Prop where
  survivor : MidSurvivorData D i far
  range : ∀ᵐ q ∂(freeMeasure D).restrict (nativeLongKeep D i far),
    expectedSelfOverlap D q ≤ (3*far)*bandValue D.s i
  regularCells :
    let H := rankWidth (radius D.N) (D.ρ/hardStart D.N)
    let B := nativeNearHeight D
    let S := nativeLongKeep D i far
    let η := (freeMeasure D).restrict S
    let F := actualCurvaturePairCell D i S (3*far+1) far Creg H H B
    ∀ j : ℕ, ActualOrderedGeometry D η S H H B (orderedGeneration η F j)

def MidBandStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (far Creg : ℝ), 0 < far → 0 < Creg →
    MidPhysicalData D far Creg → MidCutData D i far → MidBandData D i far Creg

end
end SKSharp
