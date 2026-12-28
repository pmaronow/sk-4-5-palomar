module
public import SKUpper.Definitions.Local.IV.CurvatureCuts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

def CurvatureCutsVariationThresholdMeshStatement : Prop :=
  ∀ (D : Trial) (I : Set Level) (C v : ℝ), 0 < C → 0 < v →
    ScalarNearCurvatureOn D I C v →
    ContinuousOn (nearVariation D I) (closure I) ∧ MonotoneOn (nearVariation D I) (closure I) ∧
    (∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
      nearVariation D I y - nearVariation D I x =
        (eVariationOn (rightCurvature D) (Icc x y)).toReal) ∧
    ∀ b > (0 : ℝ), ∃ A : VariationMesh,
      VariationMeshOn D I b A ∧ (A.indices.card : ℝ) ≤ 1 + 4*C*v/b

def CurvatureCutsDyadicCurvatureLegsStatement : Prop :=
  ∀ C > (0 : ℝ), ∃ C' > (0 : ℝ),
    ∀ (D : Trial) (I : Set Level) (H v : ℝ), 0 < H → 0 < v →
      ScalarNearCurvatureOn D I C v →
      ∃ A : CurvatureMesh, CurvatureMeshOn D I H v C' A ∧
        MeasurableSet (curvatureSelection D I H) ∧
        (curvatureSelection D I H ⊆ ⋃ j : ℕ, testedVariationUnion D I ((2 : ℝ)^j*H)) ∧
        (∀ p ∈ I \ curvatureSelection D I H, |rightCurvature D p| ≤ 2*H) ∧
        ∀ b > (0 : ℝ),
          MeasurableSet (testedVariationUnion D I b) ∧
          (testedVariationUnion D I b = ⋃ j : ℕ,
            if variationCellHits D I b j then variationCell D I b j else ∅) ∧
          ∀ j, variationCellHits D I b j →
            let cell := variationCell D I b j
            ((∀ p ∈ cell, 3*b/4 ≤ rightCurvature D p) ∨
              (∀ p ∈ cell, rightCurvature D p ≤ -(3*b/4))) ∧
            (∀ p ∈ cell, |rightCurvature D p| ≤ 9*b/4) ∧
            CurvatureLegOn D cell b

def CurvatureCutsLegSublevelStatement : Prop :=
  ∀ (D : Trial) (P : Level → ℝ) (cell : Set Level) (b η : ℝ),
    0 < b → 0 < η → BddAbove (range fun p => |P p|) → CurvatureLegOn D cell b →
    ∀ sign : Bool,
      let A := variationLeg D cell sign
      let B := variationLegBalanceHull D P A η
      (∀ x ∈ B, ∀ y ∈ B, |(x : ℝ) - (y : ℝ)| ≤
        Real.sqrt (8*(2*η + scalarPrimitiveOscillation P A)/(3*b))) ∧
      (∀ p ∈ A \ B, η < |scalarDisplacement D p - P p|) ∧
      ∃ L R : Set Level, L ∪ R = A \ B ∧ Disjoint L R ∧
        MeasurableSet L ∧ MeasurableSet R ∧ IsIntervalPart L ∧ IsIntervalPart R

def CurvatureCutsTestedSubsetPriceStatement : Prop :=
  ∀ (C₀ k₀ Cv : ℝ), 0 < C₀ → 0 ≤ k₀ → 0 < Cv →
    ∃ C > 0, ∃ k ≥ (0 : ℝ),
      ∀ (D : Trial) (i : ℕ) (far b : ℝ) (P : Level → ℝ),
        0 < D.ρ → 0 < b → IntervalFamilyPriceOn D i C₀ k₀ →
        ScalarNearBandOn D i far Cv →
        Measurable P → BddAbove (range fun p => |P p|) → eVariationOn P univ < ⊤ →
        let I := scalarNearBand D i far
        let J := testedVariationUnion D I b
        let v := bandValue D.s i
        let M := clockMass D.N D.β D.ρ
        let S := integratedVariance D (scalarTestMeasure D J)
        let e := scalarPrimitiveError D P J
        let K₀ := scalarPrimitiveBV P
        (J = ∅ → scalarTestMeasure D J = 0 ∧ e = 0 ∧ S = 0) ∧
        S ≤ C * logSize D.N ^ k *
          ((M*b)⁻¹ + M^(-(2/3 : ℝ)) *
            (v^(1/6 : ℝ)*e^(1/6 : ℝ)/Real.sqrt b + K₀^(1/3 : ℝ)*b^(-(2/3 : ℝ))))

def CurvatureCutsBaseAbsorptionStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (C₀ k₀ C₁ k₁ Cb kb Cv : ℝ),
    1 < β → 0 < C₀ → 0 ≤ k₀ → 0 < C₁ → 0 ≤ k₁ → 0 < Cb → 0 ≤ kb → 0 < Cv →
    ∃ C > 0, ∃ k ≥ (0 : ℝ), ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β) (tag : TrialClass) (i : ℕ) (P : Level → ℝ),
        (tag = .hard ∨ tag = .middle) → N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) tag →
        let v := bandValue D.s i
        let u := bandScale D.N D.ρ
        let H := bottomWidth D.N D.ρ
        let M := clockMass D.N D.β D.ρ
        let I := scalarNearBand D i K.far
        let f := fun q : Level => (expectedSelfOverlap D q - (q : ℝ))^2
        u ≤ v → IntervalFamilyPriceOn D i C₀ k₀ → ScalarNearBandOn D i K.far Cv →
        ScalarNearStationarityOn D P C₁ k₁ →
        Integrable f (freeMeasure D) → (∫ q, f q ∂freeMeasure D) ≤ (nearMismatchTolerance D tag)^2 →
        0 ≤ paddedDefect D → paddedDefect D ≤ Cb * logSize D.N ^ kb * baseDefect D.N D.β D.ρ →
        (∀ j : ℕ,
          let b := (2 : ℝ)^j*H
          let J := testedVariationUnion D I b
          let S := integratedVariance D (scalarTestMeasure D J)
          let e := scalarPrimitiveError D P J
          e ≤ C * logSize D.N ^ k * ((M*v)⁻¹ + b*S +
            D.ρ * nearMismatchTolerance D tag * Real.sqrt (2*v)) ∧
          S ≤ C * logSize D.N ^ k * (varianceBudget D.N D.β D.ρ + (M*v)⁻¹ + (M*H)⁻¹)) ∧
        ∃ A : CurvatureMesh, CurvatureMeshOn D I H v C A ∧
          (A.activeHeights.card : ℝ) ≤ C * logSize D.N ∧
          integratedVariance D (scalarTestMeasure D (curvatureSelection D I H)) ≤
            C * logSize D.N ^ k * (varianceBudget D.N D.β D.ρ + (M*v)⁻¹ + (M*H)⁻¹)

def CurvatureCutsTestedSubsetAbsorptionStatement : Prop :=
  CurvatureCutsLegSublevelStatement ∧ CurvatureCutsTestedSubsetPriceStatement ∧
    CurvatureCutsBaseAbsorptionStatement

end SKUpper
