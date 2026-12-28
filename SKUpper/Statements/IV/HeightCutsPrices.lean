module
public import SKUpper.Statements.IV.HeightCutsParts
public import SKUpper.Definitions.Local.IV.CurvatureCuts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def HeightCutsHeightBalanceStatement : Prop :=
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
        HeightBandGeometryOn D I v B → HeightOverlayOn D I H v B base components overlay →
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

def HeightCutsHeightStationarityStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (far C k mismatch : ℝ) (P : Level → ℝ),
    0 < D.ρ → 0 < C → 0 ≤ k → 0 ≤ mismatch →
    let I := scalarNearBand D i far
    let H := bottomWidth D.N D.ρ
    let J := heightTestUnion D I H
    let μ := scalarTestMeasure D J
    let δ := fun q : Level => expectedSelfOverlap D q - (q : ℝ)
    let M := clockMass D.N D.β D.ρ
    let v := bandValue D.s i
    StrictMono (varianceMap D) → Continuous (varianceMap D) →
    ScalarNearStationarityOn D P C k →
    MeasurableSet J → (∀ p ∈ I \ curvatureSelection D I H, |rightCurvature D p| ≤ 2*H) →
    (freeMeasure D) univ ≤ 1 →
    Integrable (fun q => (δ q)^2) (freeMeasure D) →
    (∫ q, (δ q)^2 ∂freeMeasure D) ≤ mismatch^2 →
    scalarPrimitiveError D P J ≤
      C * logSize D.N ^ k * ((M*v)⁻¹ + (2*H)*integratedVariance D μ + D.ρ*mismatch)

def HeightCutsHeightAbsorptionStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (A a C k : ℝ),
    1 < β → 0 < A → 0 ≤ a → 0 < C → 0 ≤ k →
    ∃ B > 0, ∃ b ≥ (0 : ℝ), ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β) (tag : TrialClass) (i : ℕ) (P : Level → ℝ),
        (tag = .hard ∨ tag = .middle) → N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) tag →
        let K' : Constants D.β := hβ.symm ▸ K
        let H := bottomWidth D.N D.ρ
        let v := bandValue D.s i
        let M := clockMass D.N D.β D.ρ
        let I := scalarNearBand D i K'.far
        let J := heightTestUnion D I H
        let S := integratedVariance D (scalarTestMeasure D J)
        let e := scalarPrimitiveError D P J
        let mismatch := nearMismatchTolerance D tag
        bandScale D.N D.ρ ≤ v → v ≤ 1 →
        0 ≤ scalarPrimitiveBV P → 0 ≤ defect D →
        scalarPrimitiveBV P ≤ C * logSize D.N ^ k * paddedDefect D →
        paddedDefect D ≤ C * logSize D.N ^ k * baseDefect D.N D.β D.ρ →
        (tag = .middle → S ≤ middleDefectBudget D K') →
        e ≤ C * logSize D.N ^ k * ((M*v)⁻¹ + 2*H*S + D.ρ*mismatch) →
        S ≤ A * logSize D.N ^ a *
          ((1+v/Real.sqrt D.ρ+v/H)/(M*v) +
            M^(-(2/3 : ℝ)) * (D.ρ^(-(1/3 : ℝ))*e^(2/9 : ℝ) +
              v^(-(1/3 : ℝ))*(scalarPrimitiveBV P/D.ρ)^(2/3 : ℝ))) →
        (tag = .hard → S ≤ B * logSize D.N ^ b * (varianceBudget D.N D.β D.ρ +
          (M*v)⁻¹ + (M*endpointWidth D.N)⁻¹)) ∧
        (tag = .middle → D.ρ*S ≤ B * logSize D.N ^ b * pressureBudget D.N *
          (1+defectRatio D ^ (2/9 : ℝ)))

def HeightCutsHeightIntersectionPriceStatement : Prop :=
  HeightCutsHeightBalanceStatement ∧ HeightCutsHeightStationarityStatement ∧
    HeightCutsHeightAbsorptionStatement

end SKUpper
