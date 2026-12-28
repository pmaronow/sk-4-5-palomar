module
public import SKUpper.Definitions.Local.IV.HeightCutsV2
public import SKUpper.Statements.IV.HeightCuts

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def HeightCutsEndComponentOwnershipV2Statement : Prop :=
  ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ (D : Trial) (I : Set Level) (H v : ℝ) (base : List ℕ)
        (components : List (Set Level)),
      0 < D.ρ → 0 < H → 0 < v → MeasurableSet I → IsIntervalPart I →
      HeightBaseCellsOn D I H v C base → HeightComponentsOn D I v C components →
      ∃ overlay, HeightOverlayOnV2 D I H v B base components overlay

def HeightCutsHeightBalanceV2Statement : Prop :=
  ∀ (C k B : ℝ), 0 < C → 0 ≤ k → 0 < B →
    ∃ A > 0, ∃ a ≥ (0 : ℝ),
      ∀ (D : Trial) (K : Constants D.β) (i : ℕ) (base : List ℕ)
        (components : List (Set Level)) (overlay : HeightOverlay) (P : Level → ℝ),
        let v := bandValue D.s i
        let H := bottomWidth D.N D.ρ
        let I := scalarNearBand D i K.far
        let J := heightTestUnion D I H
        let μ := scalarTestMeasure D J
        let χ := fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D
        let M := clockMass D.N D.β D.ρ
        let e := scalarPrimitiveError D P J
        0 < D.ρ → v ≤ 1 → D.ρ ≤ B*v → Real.sqrt D.ρ ≤ B*H →
        StrictMono (varianceMap D) → Continuous (varianceMap D) →
        HeightBandGeometryOn D I v B → HeightOverlayOnV2 D I H v B base components overlay →
        ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2*v →
        Integrable χ (freeMeasure D) →
        Integrable (fun q => |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)|) μ →
        BddAbove (range fun p => |P p|) → eVariationOn P univ < ⊤ →
        (∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
          scalarDisplacement D y - scalarDisplacement D x =
            ∫ p in (x : ℝ)..(y : ℝ), imageMultiplier D p - 1) →
        IntervalFamilyPriceOn D i C k →
        integratedVariance D μ ≤ A * logSize D.N ^ a *
          ((1+v/Real.sqrt D.ρ+v/H)/(M*v) +
            M^(-(2/3 : ℝ)) * (D.ρ^(-(1/3 : ℝ))*e^(2/9 : ℝ) +
              v^(-(1/3 : ℝ))*(scalarPrimitiveBV P/D.ρ)^(2/3 : ℝ)))

abbrev HeightCutsHeightStationarityV2Statement : Prop :=
  HeightCutsHeightStationarityStatement

abbrev HeightCutsHeightAbsorptionV2Statement : Prop :=
  HeightCutsHeightAbsorptionStatement

def HeightCutsHeightIntersectionPriceV2Statement : Prop :=
  HeightCutsHeightBalanceV2Statement ∧ HeightCutsHeightStationarityV2Statement ∧
    HeightCutsHeightAbsorptionV2Statement

def HeightCutsV2Statement : Prop :=
  HeightCutsHeightComponentsStatement ∧ HeightCutsEndComponentOwnershipV2Statement ∧
    HeightCutsHeightIntersectionPriceV2Statement ∧ HeightCutsSurvivorGapStatement

end SKUpper
