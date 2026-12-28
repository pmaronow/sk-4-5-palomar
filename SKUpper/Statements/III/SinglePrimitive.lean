module
public import SKUpper.Statements.III.SingleForkStationarity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

def SinglePrimitiveStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ farThreshold : ℝ, 0 < farThreshold ∧
    ∀ CΔ : ℝ, 1 ≤ CΔ →
      ∃ Cp kp Cn kn Cf kf : ℝ,
        0 < Cp ∧ 0 ≤ kp ∧ 0 < Cn ∧ 0 ≤ kn ∧ 0 < Cf ∧ 0 ≤ kf ∧
        ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
          β = D.β → N₀ ≤ D.N → farThreshold ≤ K.far →
          tag ≠ .ordinary → SectionFive D K tag →
          Measurable (scalarPrimitive D) ∧
          (∀ q ∈ physicalInterior,
            scalarPrimitive D (varianceMap D q) = -oneOriginalBothFreshQuadratic D q) ∧
          Tendsto (scalarPrimitiveInterior D) (𝓝[Ioi (0 : Level)] 0) (𝓝 (scalarPrimitive D 0)) ∧
          Tendsto (scalarPrimitiveInterior D) (𝓝[Iio (1 : Level)] 1) (𝓝 (scalarPrimitive D 1)) ∧
          (∀ w : Level,
            ENNReal.ofReal |scalarPrimitive D w| + eVariationOn (scalarPrimitive D) univ ≤
              ENNReal.ofReal (Cp * logSize D.N ^ kp * paddedDefect D)) ∧
          (∀ (j : ℕ) (b : ℝ) (J : Set Level), 0 ≤ b → MeasurableSet J →
            J ⊆ cdfBand D j ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            Integrable (singleForkNearDisplacement D) ((freeMeasure D).restrict J) ∧
            (∫ q in J, |singleForkNearDisplacement D q| ∂freeMeasure D) ≤
              Cn * logSize D.N ^ kn * singleForkNearCost D j b J) ∧
          ∀ (j m : ℕ), 1 ≤ m →
            let I := farShell D j m K.far
            let price := Cf * logSize D.N ^ kf * singleForkFarCost D K tag CΔ j m
            MeasurableSet I ∧
            Integrable (singleForkFarDisplacement D) ((freeMeasure D).restrict I) ∧
            (∫ q in I, |singleForkFarDisplacement D q| ∂freeMeasure D) ≤ price ∧
            ∀ (J : Set Level) (w : Level → ℝ), MeasurableSet J → J ⊆ I → Measurable w →
              (∀ᵐ q ∂(freeMeasure D).restrict J, |w q| ≤ 1) →
              Integrable (fun q => w q * singleForkFarDisplacement D q) ((freeMeasure D).restrict J) ∧
              |∫ q in J, w q * singleForkFarDisplacement D q ∂freeMeasure D| ≤ price

end SKUpper
