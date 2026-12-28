module
public import SKUpper.Definitions.Local.IV.CompleteShellPrice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

def CompleteShellPriceFiniteIntervalFamilyStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C > 0, ∃ k ≥ (0 : ℝ), ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β) (tag : TrialClass),
        (tag = .hard ∨ tag = .middle) → N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) tag →
        ∀ i, IntervalFamilyPriceOn D i C k

def CompleteShellPriceFarGeometryStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (Cg cLo CLo r Cb Cw : ℝ),
    1 < β → 0 < Cg → 0 < cLo → 0 ≤ CLo → r ∈ Ioo (0 : ℝ) 1 →
    0 < Cb → 0 < Cw → 2 ≤ K.far → 4*Cg ≤ K.far → CLo / K.far ≤ cLo/6 →
    ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β) (tag : TrialClass) (Δ : ℝ),
        (tag = .hard ∨ tag = .middle) → N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) tag → 0 ≤ Δ →
        FarShellComparisonOn D Δ r Cg cLo CLo Cb Cw →
        (∀ i m, 1 ≤ m → CompleteFarShellGeometryOn D i m K.far Δ r (cLo/6) C) ∧
        (∀ i m B, tag = .middle → 0 ≤ B → scalarExcess D.β (imageProfile D) ≤ Cb*B →
          (farShell D i m K.far).Nonempty → farRadius m ≤ C * B^(1/5 : ℝ))

def CompleteShellPriceFarSublevelStatement : Prop :=
  ∀ (D : Trial) (i m : ℕ) (far Δ r c C e η : ℝ),
    1 ≤ m → 0 < c → 0 < η → 0 ≤ e →
    CompleteFarShellGeometryOn D i m far Δ r c C →
    Continuous (varianceMap D) →
    farShellDisplacement D i m far ≤ e →
    let A := farShell D i m far
    let B := farBalanceHull D i m far η
    let v := bandValue D.s i
    let j := farRadius m
    (∀ x ∈ B, ∀ y ∈ B, |(x : ℝ) - y| ≤ 2*η/(c*j^2)) ∧
    ((freeMeasure D).restrict (A ∩ (varianceMap D ⁻¹' B))).real univ ≤ 2*v ∧
    ∃ L R : Set Level, L ∪ R = A \ (varianceMap D ⁻¹' B) ∧ Disjoint L R ∧
      MeasurableSet L ∧ MeasurableSet R ∧ IsIntervalPart L ∧ IsIntervalPart R ∧
      ((freeMeasure D).restrict L).real univ + ((freeMeasure D).restrict R).real univ ≤ e/η

def CompleteShellPriceFarBalanceStatement : Prop :=
  ∀ (c C₀ k₀ C₁ k₁ : ℝ), 0 < c → 0 < C₀ → 0 ≤ k₀ → 0 < C₁ → 0 ≤ k₁ →
    ∃ C > 0, ∃ k ≥ (0 : ℝ),
      ∀ (D : Trial) (i m : ℕ) (far Δ r Cg : ℝ),
        1 ≤ m → 0 < D.ρ → 0 ≤ Δ → 0 ≤ paddedDefect D →
        IntervalFamilyPriceOn D i C₀ k₀ → ScalarFarStationarityOn D far Δ C₁ k₁ →
        CompleteFarShellGeometryOn D i m far Δ r c Cg → Continuous (varianceMap D) →
        let v := bandValue D.s i
        let M := clockMass D.N D.β D.ρ
        let j := farRadius m
        let A := farShell D i m far
        let μ := (freeMeasure D).restrict A
        let S := integratedVariance D μ
        (μ = 0 → S = 0 ∧ farShellDisplacement D i m far = 0) ∧
        S ≤ C * logSize D.N ^ k *
          ((M*v)⁻¹ + M^(-(2/3 : ℝ)) * v^(-(5/9 : ℝ)) *
            farShellError D i m far Δ ^(2/9 : ℝ) +
            M^(-(6/7 : ℝ)) * v^(-(5/7 : ℝ)) * j^(2/7 : ℝ))

def CompleteShellPriceCompleteShellPriceBalanceStatement : Prop :=
  CompleteShellPriceFarGeometryStatement ∧ CompleteShellPriceFarSublevelStatement ∧
    CompleteShellPriceFarBalanceStatement

end SKUpper
