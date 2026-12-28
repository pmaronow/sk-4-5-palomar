module
public import SKUpper.Definitions.Local.V.SweepHierarchyV2
public import SKUpper.Statements.V.BottomCapV2

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def HardSweepV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
  ∃ C cap p : ℝ, 0 < C ∧ 1 ≤ cap ∧ 1 ≤ p ∧
  (∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
    ∀ (μ : Profile D.s) i h cuts E firstPayment payment,
      let K' : Constants D.β := hβ.symm ▸ K
      HardSweepOnV2 D μ K' i h cuts E firstPayment payment →
      endpointWidth D.N ≤ C * (logSize D.N)^C * bottomWidth D.N D.ρ ∧
      SweepFlankCaps D h cap p ∧ SweepBottomTails D K' i E cap p) ∧
  ∀ k₀ : ℝ, 0 < k₀ → ∃ tailConstant : ℝ, 0 < tailConstant ∧
    ∃ N₀ : ℕ, ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
    ∀ (μ : Profile D.s) i h cuts E firstPayment payment,
      let K' : Constants D.β := hβ.symm ▸ K
      HardSweepOnV2 D μ K' i h cuts E firstPayment payment →
      ∀ z ∈ E.carrier,
        let b := C * (logSize D.N)^C * bottomWidth D.N D.ρ
        Real.sqrt (∫ ω, (max (|centeredSelf D z ω| - b) 0)^2 ∂physicalLaw D) ≤
          tailConstant * (D.N : ℝ)^(-k₀)

end SKUpper
