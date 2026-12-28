module
public import SKUpper.Statements.I.RankSlopeDensityParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

def RankSlopeDensityStatement : Prop :=
  ∀ (D : Trial) (C : ℝ → ℝ) (E : Set ℝ) (κ : ℝ),
    Penalized D C → MeasurableSet E → 0 < κ → RankSlope C E κ →
    ∀ J : Set Level, MeasurableSet J → rankImage D E (Jᶜ) = 0 →
      ∀ η : Measure Level, η ≤ rankImage D E →
        η ≤ ENNReal.ofReal (2 / κ) • levelLength.restrict J

end SKUpper
