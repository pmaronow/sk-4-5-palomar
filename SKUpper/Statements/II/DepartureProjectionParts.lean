module
public import SKUpper.Definitions.Local.II.Projection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace SKUpper

def DepartureProjectionJointTerminalVersionStatement : Prop :=
  ∀ (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Paper.Overlap m), UsualProjectionFiltration P F →
    ∀ (A : I → Ω → ℝ) (B : ℝ), 0 ≤ B →
      Measurable (Function.uncurry A) → (∀ i, ∀ᵐ x ∂P, |A i x| ≤ B) →
      ∃ V, JointProjectionVersion μ P F A B V

def DepartureProjectionDepartureSquareSumStatement : Prop :=
  ∀ (I Ω : Type) [MeasurableSpace I] [m : MeasurableSpace Ω]
    (μ : Measure I) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Paper.Overlap m), UsualProjectionFiltration P F →
    ∀ (A : I → Ω → ℝ) (R Amax : ℝ), Measurable (Function.uncurry A) →
    0 ≤ Amax → (∀ i, ∀ᵐ x ∂P, |A i x| ≤ Amax) → MaskedPinBound μ P A R →
    ∀ (Z : Ω → ℝ) (B ε : ℝ), Measurable Z →
    0 ≤ B → (∀ᵐ x ∂P, |Z x| ≤ B) → 0 < ε → ε ≤ 1 →
    ∀ (V : Paper.Overlap → Ω → ℝ),
      Measurable (Function.uncurry V) → (∀ q x, |V q x| ≤ B) →
      (∀ q, V q =ᵐ[P] P[Z | F q]) →
      ∃ G, DepartureGridOn P F Z ε B G ∧
        ∀ (d : I → Paper.Overlap), Measurable d →
          DepartureEstimateOn μ P A V d
            ((Nat.log2 (G.last + 1) + 2 : ℕ) * R * lpNorm Z 2 P +
              ε * Amax * B * μ.real univ)

end SKUpper
