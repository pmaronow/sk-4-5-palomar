module
public import SX.Mid.Statements.Width
public import SX.Mid.Statements.Cone

@[expose] public section

open Filter MeasureTheory SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

structure MidGenerationData {β : ℝ} (K : Constants β) (D : Trial) (hDB : D.β = β)
    (i : ℕ) (Creg R : ℝ) : Prop where
  band : MidBandData D i K.far Creg
  rows :
    let A := D.ρ/hardStart D.N
    let H := rankWidth (radius D.N) A
    let B := nativeNearHeight D
    let S := nativeLongKeep D i K.far
    let η := (freeMeasure D).restrict S
    ∀ Cv : ℝ, 0 < Cv →
      let F := actualCurvaturePairCell D i S (3*K.far+1) K.far Cv H H B
      ∀ j < recoveryDepth A,
        let π := orderedGeneration η F j
        ActualOrderedGeometry D η S H H B π →
        MidConeIntegrals D B π ∧ LongGeometry K D hDB i R η π

def MidGenerationStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁,
    ∀ (D : Trial) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
      lateNativeTime D → ∀ Creg C Δ : ℝ, 0 < Creg →
      MidNativeData D K.far Creg C → MidComparisonData D R Δ →
      ∀ i ∈ nativeHighBandIndices D (D.ρ/hardStart D.N),
        MidGenerationData K D hDB i Creg R

def MidUniformGeometryStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ Creg R : ℝ, 0 < Creg ∧ 1 ≤ R ∧
    ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → ∀ hDB : D.β = β,
      SectionFive D (hDB.symm ▸ K) .middle → lateNativeTime D →
      ∀ i ∈ nativeHighBandIndices D (D.ρ/hardStart n),
        ScalarNearBandOn D i K.far Creg ∧ MidGenerationData K D hDB i Creg R

end
end SKSharp
