module
public import SKUpper.Definitions.Local.II.MomentData
public import QuantitativeFollowup.FoundationMartingaleContact
public import QuantitativePaper.VectorTiltedBrownian

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper
open scoped Topology
namespace SKUpper

def SpinMomentsBracketsConditionalMomentsStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    (∀ q : Level, observedPast D q = brownianPast D q) ∧
    (∀ q : Level, ∀ i j : Fin D.N,
      let μ := physicalLaw D
      let first := fun z : Sample D => Paper.spinSign (z.2 i)
      let second := fun z : Sample D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)
      let covariance := fun z : Sample D => spinCovariance D q z.1 i j +
        spinMean D q z.1 i * spinMean D q z.1 j
      μ[first | observedPast D q] =ᵐ[μ] (fun z => spinMean D q z.1 i) ∧
      μ[second | observedPast D q] =ᵐ[μ] covariance ∧
      physicalProjection D q first =ᵐ[μ] (fun z => spinMean D q z.1 i) ∧
      physicalProjection D q second =ᵐ[μ] covariance)

def SpinMomentsBracketsMatrixOrderStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    (∀ z : Sample D, Continuous (fun q : Level => spinMean D q z.1)) ∧
    (∀ z : Sample D, Continuous (fun q : Level => spinHessian D q z.1)) ∧
    (∀ z : Sample D, spinMean D 0 z.1 = 0) ∧
    (∀ᵐ z ∂physicalLaw D, ∀ q : Level,
      (spinCovariance D q z.1).PosSemidef ∧
      (spinHessian D q z.1 - cdf D q • spinCovariance D q z.1).PosSemidef ∧
      (spinCovariance D q z.1 - spinHessian D q z.1).PosSemidef ∧
      fieldSpeed D.β D.ρ / (D.N : ℝ) *
        (spinHessian D q z.1 * spinHessian D q z.1).trace ≤ clockMass D.N D.β D.ρ)

def SpinMomentsBracketsMeanEvolutionStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    Continuous (meanHessianSquare D) ∧ Monotone (expectedSelfOverlap D) ∧
    expectedSelfOverlap D 0 = 0 ∧
    ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧
      (∀ q : Level, h q = expectedSelfOverlap D q) ∧
      ∀ q : Level, HasDerivAt h (clockMass D.N D.β D.ρ * meanHessianSquare D q) (q : ℝ)

def SpinMomentsBracketsStochasticStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    let Ω := NullMeasurableSpace (Sample D) (physicalLaw D)
    let μ : Measure Ω := (physicalLaw D).completion
    let X := fun q (z : Ω) => spinMean D q z.1
    let B := fun (q : Level) (z : Ω) => disorderVectorBrownian (q : ℝ).toNNReal z.1
    ∃ F : Filtration Level (inferInstance : MeasurableSpace Ω),
      (∀ q : Level, F q = augmentedPast (physicalLaw D) (observedPast D) q) ∧
      (∀ z : Ω, B 0 z = 0 ∧ Continuous (fun q => B q z)) ∧
      StronglyAdapted F B ∧
      (∀ a b : Level, a ≤ b →
        HasLaw (fun z => B b z - B a z)
          (fieldIncrementLaw D.N ((b : ℝ).toNNReal - (a : ℝ).toNNReal)) μ ∧
        Indep (MeasurableSpace.comap (fun z => B b z - B a z) inferInstance) (F a) μ) ∧
      Martingale X F μ ∧
      (∀ (a b : Level) (hab : a ≤ b),
        TendstoInMeasure μ
          (fun n (z : Ω) => vectorMeanLeftSum D.profile.val D.β (oldTime D)
            (oldTimeBound D) a b hab n z.1) atTop (fun z => X b z - X a z)) ∧
      ∀ i j : Fin D.N,
        Martingale (fun q z =>
          (X q z i * X q z j) / (D.N : ℝ) -
            ∫ r in (0 : ℝ)..(q : ℝ),
              fieldSpeed D.β D.ρ / (D.N : ℝ) *
                (let H := spinHessian D (projIcc 0 1 zero_le_one r) z.1
                 (H * H) i j)) F μ

def SpinMomentsBracketsStatement : Prop :=
  SpinMomentsBracketsConditionalMomentsStatement ∧ SpinMomentsBracketsMatrixOrderStatement ∧
    SpinMomentsBracketsMeanEvolutionStatement ∧ SpinMomentsBracketsStochasticStatement

end SKUpper
