module
public import SKUpper.Definitions.Local.II.MomentData
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def MeanBinTailsStatement : Prop :=
  ∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → MomentTrial D →
      ∀ (j : ℕ) (y : ℝ), 0 < y → y ≤ 2 →
      ∀ J : Set ℝ, MeasurableSet J → J.OrdConnected →
        (∀ x ∈ J, ∀ z ∈ J, |x - z| ≤ y / 4) →
        ∀ side : Bool,
          let η := (freeMeasure D).restrict (cdfBand D j ∩ expectedSelfOverlap D ⁻¹' J)
          (∫ q, (∫ z in {z | y < (if side then 1 else -1) * centeredSelf D q z},
              (centeredSelf D q z)^2 ∂physicalLaw D) ∂η) ≤
            C * logSize D.N ^ C / (clockMass D.N D.β D.ρ * bandValue D.s j)

end SKUpper
