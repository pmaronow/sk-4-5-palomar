module
public import SX.Normalize.Interface

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp

def NormFactorStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ →
    responseFactor D = (((D.N:ℝ)-1)/D.N) * blend D ∧
    blend D - responseFactor D = blend D / D.N ∧
    blend D ∈ Ico (0:ℝ) 1

def NormSignedGapStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ (p : Level) (f : ℝ),
    (multiplierGap D p - oneSpinGap D p) * f =
      (blend D / D.N) * (imageMultiplier D (varianceMap D p) * f)

def NormScaleTransferStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (a : ℝ) (g e : X → ℝ),
    Integrable g χ → e =ᵐ[χ] (fun x => a * g x) →
      Integrable e χ ∧
      (∫ x, e x ∂χ) = a * ∫ x, g x ∂χ ∧
      (∫ x, |e x| ∂χ) = |a| * ∫ x, |g x| ∂χ

def NormCorrectionPriceStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (g e : X → ℝ),
    Integrable g χ → e =ᵐ[χ] (fun x => (blend D / D.N) * g x) →
      Integrable e χ ∧
      (∫ x, e x ∂χ) = (blend D / D.N) * ∫ x, g x ∂χ ∧
      (∫ x, |e x| ∂χ) ≤ (∫ x, |g x| ∂χ) / D.N

end SKSharp
