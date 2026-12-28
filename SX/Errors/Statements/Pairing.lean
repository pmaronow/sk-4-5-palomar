module
public import SX.Errors.Interface
public import EnergyArmIntegral

@[expose] public section

open MeasureTheory
namespace SKSharp

def ErrRootDominationStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (f u v g h : X → ℝ),
    (∀ᵐ z ∂χ, 0 ≤ g z ∧ u z ≤ g z) →
    (∀ᵐ z ∂χ, 0 ≤ h z ∧ v z ≤ h z) →
    (∀ᵐ z ∂χ, 0 ≤ u z ∧ 0 ≤ v z ∧ f z^2 ≤ u z*v z) →
    ∀ᵐ z ∂χ, |f z| ≤ Real.sqrt (g z)*Real.sqrt (h z)

def ErrRootProductStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (g h : X → ℝ),
    Integrable g χ → Integrable h χ → 0 ≤ᵐ[χ] g → 0 ≤ᵐ[χ] h →
    Integrable (fun z => Real.sqrt (g z)*Real.sqrt (h z)) χ

def ErrRootIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X) (f g h : X → ℝ) (A B : ℝ),
    AEStronglyMeasurable f χ → Integrable g χ → Integrable h χ →
    0 ≤ᵐ[χ] g → 0 ≤ᵐ[χ] h →
    (∫ z, g z ∂χ) ≤ A → (∫ z, h z ∂χ) ≤ B →
    (∀ᵐ z ∂χ, |f z| ≤ Real.sqrt (g z)*Real.sqrt (h z)) →
    Integrable f χ ∧ (∫ z, |f z| ∂χ) ≤ Real.sqrt (A*B)

def ErrPairingTestStatement : Prop := ResidualPairingStatement

end SKSharp
