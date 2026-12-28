module
public import SKUpper.Definitions.Local.IV.BandCutsV2
public import SKUpper.Statements.IV.HardCutsParts
public import SKUpper.Statements.IV.MiddleCutsParts

@[expose] public section
noncomputable section

namespace SKUpper

def BandCutTrialInputsV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → BandCutFamilyInputV2 D K

def HardCutAnalyticBoundsV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B : ℝ, 0 < B ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .hard →
          ∀ μ : Profile D.s, HardTrialAgainst D μ →
            ∀ inputs : BandCutFamilyInputV2 D (h ▸ K),
              HardCutBandBounds D (h ▸ K) (bandCutFamilyV2 D (h ▸ K) false inputs) B

def MiddleCutAnalyticBoundsV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B : ℝ, 0 < B ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .middle →
          ∀ inputs : BandCutFamilyInputV2 D (h ▸ K),
            MiddleCutBandBounds D (h ▸ K) (bandCutFamilyV2 D (h ▸ K) true inputs) B

def HardCutsV2Statement : Prop :=
  HardNearWidthPowerStatement ∧
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B C k : ℝ, 0 < B ∧ 0 < C ∧ 0 ≤ k ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .hard →
          ∀ μ : Profile D.s, HardTrialAgainst D μ →
            ∃ inputs : BandCutFamilyInputV2 D (h ▸ K),
              let cuts := bandCutFamilyV2 D (h ▸ K) false inputs
              BandCutFamilyOnV2 D (h ▸ K) false cuts ∧
                HardCutBandBounds D (h ▸ K) cuts B ∧ HardCutBudgetOn D cuts C k

def MiddleCutsV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B C k : ℝ, 0 < B ∧ 0 < C ∧ 0 ≤ k ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .middle →
          ∃ inputs : BandCutFamilyInputV2 D (h ▸ K),
            let cuts := bandCutFamilyV2 D (h ▸ K) true inputs
            BandCutFamilyOnV2 D (h ▸ K) true cuts ∧ MiddleCutBandBounds D (h ▸ K) cuts B ∧
              (∀ i ∈ cutBandIndices D.s, MiddlePhysicalStripOn D (h ▸ K) i) ∧
              MiddleCutBudgetOn D cuts C k

end SKUpper
