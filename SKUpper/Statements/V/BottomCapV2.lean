module
public import SKUpper.Definitions.Local.V.SweepHierarchyV2
public import SKUpper.Statements.V.BottomCapPartsV2

@[expose] public section
noncomputable section
namespace SKUpper

def BottomCapV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
  ∃ cap p depthBound : ℝ, 1 ≤ cap ∧ 1 ≤ p ∧ 0 ≤ depthBound ∧ ∃ N₀ : ℕ,
  ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
  ∀ (μ : Profile D.s) i h cuts E firstPayment payment,
    let K' : Constants D.β := hβ.symm ▸ K
    HardSweepOnV2 D μ K' i h cuts E firstPayment payment →
    (sweepDepth D K' i : ℝ) ≤ depthBound * logSize D.N ∧
    SweepFlankCaps D h cap p ∧ SweepBottomTails D K' i E cap p

end SKUpper
