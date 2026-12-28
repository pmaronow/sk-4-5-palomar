module
public import SKUpper.Statements.VI.HardSignedPricePartsV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper

def HardReservedOnV2 (D : Trial) {μ : Profile D.s} (i : ℕ)
    (B : HardBandDataV2 D μ) (precision A k output : ℝ) : Prop :=
  let X := B.test precision
  let π := orderedTest X
  π ≠ 0 → ∀ a : ℝ, endpointWidth D.N ≤ a →
    |signedClassIntegral D 3 π| + |signedClassIntegral D 6 π| ≤
      A * logSize D.N^k * hardRadiusPrice D i X a + A * (D.N : ℝ)^(-output)

def HardFixedExteriorPriceOnV2 (D : Trial) (K : Constants D.β) {μ : Profile D.s}
    (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) (W : HardComparisonWidthV2)
    (Cgeom precision C Csite output : ℝ) : Prop :=
  (∀ i ∈ I, HardIndexedOnV2 D i (B i) precision ∧
    HardRecoveryOnV2 D i (B i) Cgeom precision C output ∧
    HardNonreservedOnV2 D K i (B i) W Cgeom precision C C Csite output ∧
    HardReservedOnV2 D i (B i) precision C C output) ∧
  (∑ i ∈ I, (orderedTest ((B i).test precision)).real univ) ≤ 1 - D.s ∧
  HardClipAnchorOnV2 D ∧ HardIntegratedFourthOn D C ∧
  ∀ a : HardRadiusChoiceV2 D I B precision,
    D.ρ * defect D ≤ C * logSize D.N^C *
      (hardBeforeCapPrice D + hardRadiusSumV2 D I B precision a) +
        Csite * (D.N : ℝ)⁻¹ + C * (D.N : ℝ)^(-output)

def HardSignedPriceFixedExteriorSignedPriceV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ Csite : ℝ, 0 < Csite ∧
    ∀ (K : Constants β) (Cgeom : ℝ) (W : HardComparisonWidthV2), 1 ≤ Cgeom →
      ∀ output : ℝ, 0 < output → ∃ C precision : ℝ, 0 < C ∧ output < precision ∧
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N K.cutoff),
          ∀ (D : Trial) (hβ : D.β = β), HardNode N β K.cutoff j D →
            ∀ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
              HardPhysicalVarianceOnV2 D (hβ.symm ▸ K) μ I B Cgeom →
              HardComparisonWidthOnV2 D I B W →
              HardFixedExteriorPriceOnV2 D (hβ.symm ▸ K) I B W Cgeom precision C Csite output

def HardBeforeCapOnV2 (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) (W : HardComparisonWidthV2)
    (Cgeom precision C Csite output : ℝ) : Prop :=
  HardPhysicalVarianceOnV2 D K μ I B Cgeom ∧
  HardComparisonWidthOnV2 D I B W ∧
  HardFixedExteriorPriceOnV2 D K I B W Cgeom precision C Csite output ∧
  ∀ i ∈ I, HardCapToMarginalOnV2 D i ((B i).test precision)

def HardSignedPriceV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom Csite : ℝ, 1 ≤ Cgeom ∧ 0 < Csite ∧
      ∃ W : HardComparisonWidthV2,
        ∃ Ngeom : ℕ, 2 ≤ Ngeom ∧ ∀ output : ℝ, 0 < output →
          ∃ C precision : ℝ, 0 < C ∧ output < precision ∧
            ∃ N₀ : ℕ, Ngeom ≤ N₀ ∧ ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
              ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
                ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
                  HardBeforeCapOnV2 D (hβ.symm ▸ K) μ I B W Cgeom precision C Csite output

def HardBeforeCapV2Statement : Prop := HardSignedPriceV2Statement

end SKUpper
