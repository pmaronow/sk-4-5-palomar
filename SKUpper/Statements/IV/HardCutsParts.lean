module
public import SKUpper.Definitions.Local.IV.HardCuts
public import SKUpper.Statements.IV.CutPowerLedger

@[expose] public section
noncomputable section

namespace SKUpper

def HardCutsHardCutOwnershipStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B : ℝ, 0 < B ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .hard →
          ∀ μ : Profile D.s, HardTrialAgainst D μ →
            let cuts := hardCutFamily D μ (h ▸ K)
            HardCutFamilyOn D (h ▸ K) cuts ∧ HardCutBandBounds D (h ▸ K) cuts B

def HardCutsOmittedVarianceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .hard →
          ∀ μ : Profile D.s, HardTrialAgainst D μ →
          ∀ cuts : ℕ → CutData, HardCutFamilyOn D (h ▸ K) cuts →
            HardCutBudgetOn D cuts C k

end SKUpper
