module
public import SKUpper.Statements.VI.HardSignedPriceV2
public import SKUpper.Statements.VI.HardDefectScale

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def HardDefectReportUncappedSignedReceiptV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom Csite C precision : ℝ,
      1 ≤ Cgeom ∧ 0 < Csite ∧ 0 < C ∧ 3 < precision ∧
      ∃ W : HardComparisonWidthV2,
        ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
          ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
            ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
              ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
                HardBeforeCapOnV2 D (hβ.symm ▸ K) μ I B W Cgeom precision C Csite 3

def HardSweepBottomCapV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ Ccap : ℝ, 0 < Ccap ∧
      ∀ k₀ : ℝ, 0 < k₀ → ∃ Ctail : ℝ, 0 < Ctail ∧
        ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
          let K' := hβ.symm ▸ K
          let threshold := Ccap * logSize D.N^Ccap * bottomWidth D.N D.ρ
          ∀ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ) (Cgeom : ℝ),
            HardPhysicalVarianceOnV2 D K' μ I B Cgeom →
            endpointWidth D.N ≤ threshold ∧
            ∀ i ∈ I, ∀ p ∈ (B i).rawInput.carrier,
              Real.sqrt (hardLaterTailSq D p threshold) ≤ Ctail * (D.N : ℝ)^(-k₀)

def HardBottomCapOnV2 (D : Trial) {μ : Profile D.s} (I : Finset ℕ)
    (B : ℕ → HardBandDataV2 D μ) (precision Ccap Ctail k₀ C : ℝ) : Prop :=
  let N := D.N
  let T := endpointWidth N
  let H := bottomWidth N D.ρ
  let M := clockMass N D.β D.ρ
  let threshold := Ccap * logSize N^Ccap * H
  T ≤ threshold ∧
  ∃ a : HardRadiusChoiceV2 D I B precision,
    (∀ i : {i : ℕ // i ∈ I ∧ orderedTest ((B i).test precision) ≠ 0},
      let X := (B i).test precision
      let π := orderedTest X
      let v := bandValue D.s i
      let J := orderedOverflow D π (a i).val
      (a i).val = threshold ∧
      (∀ p ∈ (B i).rawInput.carrier,
        Real.sqrt (hardLaterTailSq D p threshold) ≤ Ctail * (N : ℝ)^(-k₀)) ∧
      J ≤ 4 * Ctail^2 * v * (N : ℝ)^(-2*k₀) ∧
      (a i).val / M = Ccap * logSize N^Ccap * signedBudget N D.β D.ρ ∧
      T * Real.sqrt (v * J / M) / signedBudget N D.β D.ρ ≤
        2 * Ctail * bandScale N D.ρ * v * Real.sqrt M * (N : ℝ)^(-k₀)) ∧
    hardRadiusSumV2 D I B precision a ≤ C * logSize N^C * signedBudget N D.β D.ρ ∧
    D.ρ * defect D ≤ C * logSize N^C * hardPrice D

def HardDefectReportApplyBottomCapV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (Cgeom Csite Cuncapped precision : ℝ)
    (W : HardComparisonWidthV2),
    1 < β → 1 ≤ Cgeom → 0 < Csite → 0 < Cuncapped → 3 < precision →
    ∃ Ccap : ℝ, 0 < Ccap ∧
      ∀ k₀ : ℝ, 1 < k₀ →
        ∃ Ctail C : ℝ, 0 < Ctail ∧ 0 < C ∧ ∃ N₀ : ℕ,
          2 ≤ N₀ ∧ ∀ N ≥ N₀,
            ∀ j ∈ doublingNodes (hardStart N) (middleStart N K.cutoff),
              ∀ (D : Trial) (hβ : D.β = β), HardNode N β K.cutoff j D →
                ∀ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
                  HardBeforeCapOnV2 D (hβ.symm ▸ K) μ I B W Cgeom precision Cuncapped Csite 3 →
                    HardBottomCapOnV2 D I B precision Ccap Ctail k₀ C

def HardDefectReportV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧
      ∃ Cgeom Csite Cuncapped precision Ccap Ctail CcapPrice Cscale C : ℝ,
        1 ≤ Cgeom ∧ 0 < Csite ∧ 0 < Cuncapped ∧ 3 < precision ∧
        0 < Ccap ∧ 0 < Ctail ∧ 0 < CcapPrice ∧ 0 < Cscale ∧ 0 < C ∧
        ∃ W : HardComparisonWidthV2,
          ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
            ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
              ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
                ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
                  HardBeforeCapOnV2 D (hβ.symm ▸ K) μ I B W Cgeom precision Cuncapped Csite 3 ∧
                  HardBottomCapOnV2 D I B precision Ccap Ctail 2 CcapPrice ∧
                  HardPriceScalesOn D Cscale ∧
                  D.ρ * defect D ≤ C * logSize N^C * hardPrice D ∧
                  hardPrice D ≤ C * logSize N^C * pressureBudget N

end SKUpper
