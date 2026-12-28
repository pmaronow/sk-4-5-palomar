module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace SKUpper

def imageCDF (D : Trial) : ℝ → ℝ := Paper.parisiCDF (imageProfile D)

def imageFreeMeasure (D : Trial) : Measure Level := (freeMeasure D).map (varianceMap D)

def VarianceClockSupport (D : Trial) : Prop :=
  VarianceMapDomain D ∧ 2 ≤ D.N ∧ D.ρ ≤ 1 / 2 ∧
  expectedSelfOverlap D 0 = 0 ∧
  (∀ q ∈ freeSupport D, 0 ≤ expectedSelfOverlap D q ∧
    expectedSelfOverlap D q ≤ 1 ∧
    expectedSelfOverlap D q ≤ 4 * (q : ℝ) ∧
    1 - expectedSelfOverlap D q ≤ 4 * (1 - (q : ℝ))) ∧
  (∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D, p ≤ q →
    0 ≤ expectedSelfOverlap D q - expectedSelfOverlap D p ∧
    expectedSelfOverlap D q - expectedSelfOverlap D p ≤ 4 * ((q : ℝ) - (p : ℝ)))

def VarianceClockGeometry (D : Trial) : Prop :=
  VarianceMapDomain D ∧ 0 < incidentVariance D ∧ 0 < scalarSpeed D ∧
  (∃ e : Level ≃ₜ Level, ∀ q, e q = varianceMap D q) ∧
  StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 ∧
  (∀ p q : Level, p < q →
    fieldSpeed D.β D.ρ / scalarSpeed D * ((q : ℝ) - (p : ℝ)) ≤
      (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ∧
    (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ))) ∧
  (∀ q : Level, (varianceMap D q : ℝ) =
    (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D) ∧
  (∀ p ∈ freeSupport D, ∀ q ∈ freeSupport D,
    |expectedSelfOverlap D q - expectedSelfOverlap D p| ≤
      scalarSpeed D / incidentVariance D * |(varianceMap D q : ℝ) - (varianceMap D p : ℝ)|) ∧
  (∀ q ∈ freeSupport D,
    extendedMean D q = expectedSelfOverlap D q ∧
    expectedSelfOverlap D q ≤ scalarSpeed D / incidentVariance D * (varianceMap D q : ℝ) ∧
    (varianceMap D q : ℝ) - (q : ℝ) =
      (incidentVariance D / scalarSpeed D) * (expectedSelfOverlap D q - (q : ℝ))) ∧
  scalarSpeed D / incidentVariance D ≤ 4

def VarianceClockMassTransport (D : Trial) : Prop :=
  (∀ q : Level,
    imageCDF D (varianceMap D q) = cdf D q ∧
    imageFreeMeasure D (Iic (varianceMap D q)) = freeMeasure D (Iic q) ∧
    imageFreeMeasure D (Iio (varianceMap D q)) = freeMeasure D (Iio q)) ∧
  (imageProfile D ∈ QuantitativePaper.scalarFloor D.s) ∧
  imageFreeMeasure D = QuantitativeFollowup.parisiFreeMeasure (imageProfile D) D.s ∧
  Continuous (fun q : Level => cdf D q) ∧ Continuous (fun p : Level => imageCDF D p) ∧
  (∀ q : Level, imageFreeMeasure D {q} = 0) ∧
  (∀ C : ℝ≥0, Measure.map Subtype.val (freeMeasure D) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ) →
    Measure.map Subtype.val (imageFreeMeasure D) ≤
      ENNReal.ofReal ((C : ℝ) * (scalarSpeed D / fieldSpeed D.β D.ρ)) • (volume : Measure ℝ))

end SKUpper
