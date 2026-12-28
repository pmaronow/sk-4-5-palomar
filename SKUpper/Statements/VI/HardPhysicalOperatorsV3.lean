module
public import SKUpper.Statements.VI.HardPhysicalV3
public import SKUpper.Statements.II.CommonRootWidth
public import SKPortable.Scales

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def HardPhysicalMomentProducerV3Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) .hard →
        ∀ μ : Profile D.s, HardTrialAgainst D μ → HardPhysicalMomentsOnV3 D C

def HardPhysicalWidthAtV3 (D : Trial) (W : HardComparisonWidthV2) : Prop :=
  0 ≤ W.width D ∧ (W.width D)^2 ≤ W.bound * logSize D.N ^ W.bound * D.s ∧
    ∀ i : ℕ, bandValue D.s i ≤ 1 →
      bandScale D.N D.ρ ≤ bandValue D.s i → W.width D ≤ bandValue D.s i

def HardPhysicalWidthProducerV3Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ W : HardComparisonWidthV2, ∃ N₀ : ℕ,
      ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
        SectionFive D (hβ.symm ▸ K) .hard →
        ∀ μ : Profile D.s, HardTrialAgainst D μ → HardPhysicalWidthAtV3 D W

def HardPhysicalBandLedgerProducerV3Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ cutoff : ℝ, 0 < cutoff →
    ∃ K : Constants β, K.cutoff = cutoff ∧ ∃ Cgeom : ℝ, 1 ≤ Cgeom ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ j ∈ doublingNodes (hardStart N) (middleStart N cutoff),
        ∀ (D : Trial) (hβ : D.β = β), HardNode N β cutoff j D →
          ∃ (μ : Profile D.s) (I : Finset ℕ) (B : ℕ → HardBandDataV2 D μ),
            SectionFive D (hβ.symm ▸ K) .hard ∧ HardTrialAgainst D μ ∧
            HardPhysicalBandLedgerOnV3 D (hβ.symm ▸ K) μ I B Cgeom

end SKUpper
