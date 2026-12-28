module
public import SKUpper.Definitions.Local.IV.MiddleCuts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace SKUpper

def MiddleCutsPreMaskNearBandStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ B : ℝ, 0 < B ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .middle →
          let cuts := middleCutFamily D (h ▸ K)
          MiddleCutFamilyOn D (h ▸ K) cuts ∧ MiddleCutBandBounds D (h ▸ K) cuts B

def MiddleCutsMiddlePhysicalStripStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    ∀ K : Constants β, ∃ N₀ : ℕ,
      ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .middle →
        ∀ i ∈ cutBandIndices D.s, MiddlePhysicalStripOn D (h ▸ K) i

def MiddleCutsMiddleCutBudgetStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ far₀ : ℝ, 0 < far₀ ∧
    ∀ K : Constants β, far₀ ≤ K.far →
      ∃ N₀ : ℕ, ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (D : Trial) (h : D.β = β), N₀ ≤ D.N → SectionFive D (h ▸ K) .middle →
          ∀ cuts : ℕ → CutData, MiddleCutFamilyOn D (h ▸ K) cuts →
            MiddleCutBudgetOn D cuts C k

def MiddleCutsMiddleFarPowerLedgerStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β) (Cw kw : ℝ), 1 < β → 0 < Cw → 0 ≤ kw →
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
      ∀ (N : ℕ) (ρ v Z Δ j : ℝ), Standing K N →
        ρ ∈ Icc (middleStart N K.cutoff) (stableStart N) →
        v ∈ Icc (scheduledFloor N β) 1 → 1 ≤ Z →
        let M := clockMass N β ρ
        let Dc := K.defectFactor * pressureBudget N * Z / ρ
        let F := C * logSize N ^ k * pressureBudget N
        0 ≤ Δ → Δ ≤ Cw * logSize N ^ kw * Dc^(1/5 : ℝ) →
        0 ≤ j → j ≤ Cw * Dc^(1/5 : ℝ) →
        let pref := ρ * M^(-(2/3 : ℝ)) * v^(-(5/9 : ℝ))
        pref * (v*Dc)^(2/9 : ℝ) ≤ F * Z^(2/9 : ℝ) ∧
        pref * (M⁻¹)^(2/9 : ℝ) ≤ F ∧
        pref * (Δ/(M*v))^(2/9 : ℝ) ≤ F * Z^(2/45 : ℝ) ∧
        pref * (ρ*rampWeight N*Real.sqrt (2*v))^(2/9 : ℝ) ≤ F ∧
        ρ * M^(-(6/7 : ℝ)) * v^(-(5/7 : ℝ)) * j^(2/7 : ℝ) ≤ F * Z^(2/35 : ℝ)

def MiddleCutsMiddleStripPowerLedgerStatement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
    ∃ C > 0, ∀ (N : ℕ) (ρ v : ℝ), Standing K N →
      ρ ∈ Icc (middleStart N K.cutoff) (stableStart N) →
      v ∈ Icc (scheduledFloor N β) 1 →
      ρ*(rampWeight N)^2/(K.far*v)^2 ≤ C*pressureBudget N

end SKUpper
