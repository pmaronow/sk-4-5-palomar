module
public import SKUpper.Definitions.Local.IV.HeightCuts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def HeightCutsHeightComponentsStatement : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (I : Set Level) (v : ℝ), 0 < D.ρ → 0 < v →
      HeightBandGeometryOn D I v C →
      ∃ components, HeightComponentsOn D I v B components

def HeightCutsEndComponentOwnershipStatement : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (I : Set Level) (H v : ℝ) (base : List ℕ)
        (components : List (Set Level)),
      0 < D.ρ → 0 < H → 0 < v → MeasurableSet I → IsIntervalPart I →
      HeightBaseCellsOn D I H v C base → HeightComponentsOn D I v C components →
      ∃ overlay, HeightOverlayOn D I H v B base components overlay

def HeightCutsSurvivorGapStatement : Prop :=
  ∀ (D : Trial) (I : Set Level) (H : ℝ),
    0 < D.ρ → 0 ≤ responseFactor D → responseFactor D ≤ 1-D.ρ →
    (∀ p ∈ I, 0 ≤ imageMultiplier D p) →
    ∀ q : Level, varianceMap D q ∈ I \ (curvatureSelection D I H ∪ heightTestUnion D I H) →
      3*D.ρ/4 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 1

end SKUpper
