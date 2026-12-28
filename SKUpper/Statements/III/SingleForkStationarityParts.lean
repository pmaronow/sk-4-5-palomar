module
public import SKUpper.Definitions.Local.III.Stationarity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

def SingleForkStationaritySingleSourcePrimitiveStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      Measurable (scalarPrimitive D) ∧
      (∀ q ∈ physicalInterior, scalarPrimitive D (varianceMap D q) = -oneOriginalBothFreshQuadratic D q) ∧
      Tendsto (scalarPrimitiveInterior D) (𝓝[Ioi (0 : Level)] 0) (𝓝 (scalarPrimitive D 0)) ∧
      Tendsto (scalarPrimitiveInterior D) (𝓝[Iio (1 : Level)] 1) (𝓝 (scalarPrimitive D 1)) ∧
      ∀ w : Level,
        ENNReal.ofReal |scalarPrimitive D w| + eVariationOn (scalarPrimitive D) univ ≤
          ENNReal.ofReal (C * logSize D.N ^ k * paddedDefect D)

def SingleForkStationarityNearCurvaturePriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (j : ℕ) (b : ℝ) (J : Set Level), 0 ≤ b → MeasurableSet J →
        J ⊆ cdfBand D j ∩ physicalInterior →
        (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
        Integrable (singleForkNearDisplacement D) ((freeMeasure D).restrict J) ∧
        (∫ q in J, |singleForkNearDisplacement D q| ∂freeMeasure D) ≤
          C * logSize D.N ^ k * singleForkNearCost D j b J

def SingleForkStationarityFarShellParityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ f₀ : ℝ, 0 < f₀ ∧
    ∀ CΔ : ℝ, 1 ≤ CΔ → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        β = D.β → N₀ ≤ D.N → f₀ ≤ K.far → tag ≠ .ordinary → SectionFive D K tag →
        ∀ (j m : ℕ), 1 ≤ m →
          let I := farShell D j m K.far
          MeasurableSet I ∧
          Integrable (singleForkFarDisplacement D) ((freeMeasure D).restrict I) ∧
          (∫ q in I, |singleForkFarDisplacement D q| ∂freeMeasure D) ≤
            C * logSize D.N ^ k * singleForkFarCost D K tag CΔ j m

end SKUpper
