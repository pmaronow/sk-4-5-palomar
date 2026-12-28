module
public import SKUpper.Definitions.Local.V.SweepHierarchyV2
public import SKUpper.Definitions.Local.V.BottomCap

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def BottomCapWidthInductionV2Statement : Prop :=
  ∀ (β : ℝ) (K : Constants β), 1 < β →
  ∃ cap p depthBound : ℝ, 1 ≤ cap ∧ 1 ≤ p ∧ 0 ≤ depthBound ∧ ∃ N₀ : ℕ,
  ∀ (D : Trial) (hβ : D.β = β), N₀ ≤ D.N →
  ∀ (μ : Profile D.s) i h cuts E firstPayment payment,
    let K' : Constants D.β := hβ.symm ▸ K
    HardSweepOnV2 D μ K' i h cuts E firstPayment payment →
    (sweepDepth D K' i : ℝ) ≤ depthBound * logSize D.N ∧
    (∀ c ∈ h.bottom, ∃ path ∈ h.formed, ∃ l r, path.getLast? = some c ∧
      c.flanks = some (l,r) ∧ c.width = bottomWidth D.N D.ρ ∧ path.length - 1 = sweepDepth D K' i) ∧
    SweepFlankCaps D h cap p

end SKUpper
