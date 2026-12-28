module
public import ImageClock
public import HeatTrialExpansion
public import UClockMismatch
public import KPlacementRectangleWeight

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

def PhysicalNormalizationStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := Heat.CompactRow.ofTrial D hm ht hc
    (∀ w : ℝ, freeQuantile D w = totalQuantile D.profile.val (D.s+w)) ∧
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D ∧
    (∀ p, freeMeasure D {p} = 0) ∧
    oldTime D = 1-D.ρ ∧ hardStart D.N = radius D.N ^ 2 ∧ pressureBudget D.N = radius D.N ^ 4 ∧
    Q.alpha = incidentVariance D ∧ Q.scalarRate = scalarSpeed D ∧
    (∀ p ∈ freeSupport D, (varianceMap D p : ℝ) = clock D D.profile p ∧
      Q.center p = expectedSelfOverlap D p ∧
      Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p ∧
      scalarDisplacement D (varianceMap D p) - nearClockMismatch D p =
        imageGamma D (varianceMap D p) - expectedSelfOverlap D p)

def oneSpinGap (D : Trial) (q : Level) : ℝ :=
  1 - blend D * imageMultiplier D (varianceMap D q)

def ResponseCorrectionStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    responseFactor D = (((D.N:ℝ)-1)/D.N) * blend D ∧
    blend D - responseFactor D = blend D / D.N ∧
    ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (q : X → Level) (f : X → ℝ),
      let g := fun x => imageMultiplier D (varianceMap D (q x)) * f x
      let e := fun x => (multiplierGap D (q x) - oneSpinGap D (q x)) * f x
      Integrable g χ → Integrable e χ ∧
        (∫ x, |e x| ∂χ) ≤ (∫ x, |g x| ∂χ) / D.N

def NormalizeStatement : Prop := PhysicalNormalizationStatement ∧ ResponseCorrectionStatement

theorem normalize_of_parts (h : PhysicalNormalizationStatement) (c : ResponseCorrectionStatement) :
    NormalizeStatement := ⟨h, c⟩

end
end SKSharp
