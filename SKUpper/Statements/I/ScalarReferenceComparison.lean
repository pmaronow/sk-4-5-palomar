module
public import SKUpper.Definitions.Local.I.ScalarReference

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper

def ScalarReferenceComparisonReferenceSupportStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    let μ := scalarReference β
    ∃ q r c C : ℝ,
      q ∈ Ioo 0 1 ∧ r ∈ Ioc 0 1 ∧ 0 < c ∧ c ≤ C ∧
      FRSB.parisiSupport μ = Icc 0 q ∧
      (∀ p ∈ Icc 0 q, FRSB.Gamma β μ p = p ∧ FRSB.GammaPrime β μ p = 1) ∧
      (∀ p ∈ Icc q 1, Paper.parisiCDF μ p = 1 ∧
        FRSB.GammaPrime β μ p ≤ Real.exp (-β ^ 2 * (p - q) / 2)) ∧
      (μ : Measure Level) {0} = 0 ∧
      (∀ p ∈ Icc 0 r, c * p ≤ Paper.parisiCDF μ p ∧ Paper.parisiCDF μ p ≤ C * p) ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < q →
        Paper.parisiCDF μ y - Paper.parisiCDF μ x ≤ C * (y - x)

def ScalarReferenceGrowthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
    ∀ p ∈ Icc (0 : ℝ) 1,
      c * p ≤ Paper.parisiCDF (scalarReference β) p ∧
        Paper.parisiCDF (scalarReference β) p ≤ C * p

def ScalarReferenceControlTaylorStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ μ : Paper.ParisiMeasure,
    let Y := fun ω => FRSB.optimalStateReal β (scalarReference β) ω 1
    let Z := scalarReferenceControlShift β μ
    let remainder := fun ω =>
      Real.log (Real.cosh (Y ω + β ^ 2 * Z ω)) - Real.log (Real.cosh (Y ω)) -
        Real.tanh (Y ω) * (β ^ 2 * Z ω)
    Integrable remainder Paper.canonicalBrownianMeasure ∧
    (∀ ω, |Z ω| ≤ 1) ∧
    (∫ ω, remainder ω ∂Paper.canonicalBrownianMeasure) ≤ scalarExcess β μ

def ScalarReferenceShiftIsometryStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ μ : Paper.ParisiMeasure,
    let Z := scalarReferenceControlShift β μ
    Integrable (fun ω => (Z ω)^2) Paper.canonicalBrownianMeasure ∧
    (∫ ω, (Z ω)^2 ∂Paper.canonicalBrownianMeasure) =
      ∫ p in (0 : ℝ)..1,
        scalarReferencePrimitive β μ p ^ 2 * FRSB.GammaPrime β (scalarReference β) p

def ScalarReferenceWeightedLeftSumLimitStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (hβ : β ≠ 0) (μ : Paper.ParisiMeasure),
    TendstoInMeasure Paper.canonicalBrownianMeasure (scalarReferenceWeightedLeftSum β hβ μ)
      atTop (scalarReferenceControlShift β μ) ∧
    Tendsto (scalarReferenceWeightedClock β μ) atTop (𝓝 (scalarReferencePrimitiveEnergy β μ))

def ScalarReferenceWeightedLeftSumFourthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (n : ℕ),
    let Z := scalarReferenceWeightedLeftSum β hβ μ n
    Integrable (fun ω => (Z ω)^4) Paper.canonicalBrownianMeasure ∧
    (∫ ω, (Z ω)^4 ∂Paper.canonicalBrownianMeasure) ≤
      6 * β ^ 4 * scalarReferenceWeightedClock β μ n ^ 2

def ScalarReferenceShiftFourthMomentStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ μ : Paper.ParisiMeasure,
    let Z := scalarReferenceControlShift β μ
    Integrable (fun ω => (Z ω)^4) Paper.canonicalBrownianMeasure ∧
    (∫ ω, (Z ω)^4 ∂Paper.canonicalBrownianMeasure) ≤
      6 * β ^ 4 * scalarReferencePrimitiveEnergy β μ ^ 2

def ScalarReferenceMultiplierLowerStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ Icc (0 : ℝ) 1, c ≤ FRSB.GammaPrime β (scalarReference β) p

def ScalarReferenceComparisonPrimitiveCoercivityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    scalarReferencePrimitiveEnergy β μ ≤ C * scalarExcess β μ

def ScalarReferenceComparisonRootInterpolationStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    ∀ p ∈ Icc (0 : ℝ) 1,
      Paper.parisiCDF μ p ≤ C * (p + rootWidthTerm β μ) ∧
      p ≤ C * (Paper.parisiCDF μ p + rootWidthTerm β μ)

def ScalarReferenceBandDiameter (β C : ℝ) (μ : Paper.ParisiMeasure) : Prop :=
  ∀ v : ℝ, 0 < v → ∀ η : Measure Level, η ≤ (μ : Measure Level) →
    (∀ᵐ p : Level ∂η, Paper.parisiCDF μ p ∈ Icc v (2 * v)) →
    Metric.diam η.support ≤ C * (v + rootWidthTerm β μ)

def ScalarReferenceComparisonPhysicalRootWidthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    (∀ r ∈ Ioo (0 : ℝ) 1, (totalQuantile μ r : ℝ) ≤ C * (r + rootWidthTerm β μ)) ∧
    ScalarReferenceBandDiameter β C μ

def ScalarReferenceComparisonReferenceRootWidthStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    (∫ p in (0 : ℝ)..1, |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤
      C * scalarExcess β μ ^ (1 / 4 : ℝ)

def ScalarReferenceComparisonStatement : Prop :=
  ScalarReferenceComparisonReferenceSupportStatement ∧
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ μ : Paper.ParisiMeasure,
    scalarReferencePrimitiveEnergy β μ ≤ C * scalarExcess β μ ∧
    (∀ p ∈ Icc (0 : ℝ) 1,
      Paper.parisiCDF μ p ≤ C * (p + rootWidthTerm β μ) ∧
      p ≤ C * (Paper.parisiCDF μ p + rootWidthTerm β μ)) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, (totalQuantile μ r : ℝ) ≤ C * (r + rootWidthTerm β μ)) ∧
    (∫ p in (0 : ℝ)..1, |Paper.parisiCDF μ p - Paper.parisiCDF (scalarReference β) p|) ≤
      C * scalarExcess β μ ^ (1 / 4 : ℝ) ∧
    ScalarReferenceBandDiameter β C μ

end SKUpper
