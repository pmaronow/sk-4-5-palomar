module
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
namespace SKUpper

inductive BandIntervalAxis where
  | physical
  | scalar

def BandIntervalAxis.coordinate (D : Trial) : BandIntervalAxis → Level → ℝ
  | .physical => fun q => (q : ℝ)
  | .scalar => fun q => (varianceMap D q : ℝ)

def IntervalFamilyPriceOn (D : Trial) (i : ℕ) (C k : ℝ) : Prop :=
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  ∀ (a : BandIntervalAxis) (n : ℕ) (η : Fin n → Measure Level) (lo hi : Fin n → ℝ),
    (∀ j, lo j ≤ hi j ∧ η j ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (η j).restrict (a.coordinate D ⁻¹' Icc (lo j) (hi j)) = η j) →
    (∀ j, ∀ x ∈ occupiedHull (η j) (expectedSelfOverlap D),
      ∀ y ∈ occupiedHull (η j) (expectedSelfOverlap D), |x-y| ≤ 4*(hi j-lo j)) ∧
    let nI := (Finset.univ.filter (fun j => η j ≠ 0)).card
    let l₀ := ∑ j, (hi j-lo j)
    let a₀ := ∑ j, (η j).real univ
    ∑ j, integratedVariance D (η j) ≤
      C * logSize D.N ^ k * ((nI : ℝ)/(M*v) + (M*v)^(-(2/3 : ℝ)) *
        l₀^(2/3 : ℝ) * a₀^(1/3 : ℝ))

def scalarTestMeasure (D : Trial) (J : Set Level) : Measure Level :=
  (freeMeasure D).restrict ((varianceMap D ⁻¹' J) ∩ physicalInterior)

def scalarPrimitiveError (D : Trial) (P : Level → ℝ) (J : Set Level) : ℝ :=
  ∫ q, |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)| ∂scalarTestMeasure D J

def scalarPrimitiveBV (P : Level → ℝ) : ℝ :=
  sSup (range fun p => |P p|) + (eVariationOn P univ).toReal

def ScalarNearStationarityOn (D : Trial) (P : Level → ℝ) (C k : ℝ) : Prop :=
  Measurable P ∧ BddAbove (range fun p => |P p|) ∧ eVariationOn P univ < ⊤ ∧
  scalarPrimitiveBV P ≤ C * logSize D.N ^ k * paddedDefect D ∧
  ∀ (i : ℕ) (J : Set Level) (b : ℝ),
    MeasurableSet J → J ⊆ cdfBand D i ∩ physicalInterior → 0 ≤ b →
    (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ
    let μ := (freeMeasure D).restrict J
    (∫ q, |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)| ∂μ) ≤
      C * logSize D.N ^ k * ((M*v)⁻¹ + b * integratedVariance D μ +
        D.ρ * ∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂μ)

def farRadius (m : ℕ) : ℝ := ((2 : ℝ)^m)⁻¹

def farShellError (D : Trial) (i m : ℕ) (far Δ : ℝ) : ℝ :=
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let μ := (freeMeasure D).restrict (farShell D i m far)
  v * paddedDefect D + (1 + Δ/v)/M +
    D.ρ * ∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂μ

def farShellDisplacement (D : Trial) (i m : ℕ) (far : ℝ) : ℝ :=
  ∫ q, |scalarDisplacement D (varianceMap D q)| ∂(freeMeasure D).restrict (farShell D i m far)

def ScalarFarStationarityOn (D : Trial) (far Δ C k : ℝ) : Prop :=
  ∀ (i m : ℕ), 1 ≤ m →
    farShellDisplacement D i m far ≤ C * logSize D.N ^ k *
      (farShellError D i m far Δ + farRadius m *
        integratedVariance D ((freeMeasure D).restrict (farShell D i m far)))

def farBalanceHull (D : Trial) (i m : ℕ) (far η : ℝ) : Set Level :=
  let A := (varianceMap D '' farShell D i m far) ∩
    {p : Level | |scalarDisplacement D p / (p : ℝ)| ≤ η / farRadius m}
  if A = ∅ then ∅ else Icc (sInf A) (sSup A)

def scalarFullCDF (D : Trial) (p : Level) : ℝ :=
  Paper.parisiCDF (imageProfile D) (p : ℝ)

def CompleteFarShellGeometryOn (D : Trial) (i m : ℕ) (far Δ r c C : ℝ) : Prop :=
  let A := farShell D i m far
  let I := varianceMap D '' A
  let v := bandValue D.s i
  let j := farRadius m
  let μ := (freeMeasure D).restrict A
  StrictMono (varianceMap D) ∧ MeasurableSet A ∧ IsIntervalPart A ∧ IsIntervalPart I ∧
  μ.real univ ≤ 2*v ∧
  Integrable (fun q => |scalarDisplacement D (varianceMap D q)|) μ ∧
  (A.Nonempty →
    C⁻¹ * D.s ≤ j ∧ j ≤ C*(v+Δ) ∧
    j ≤ C * baseDefect D.N D.β D.ρ ^ (1/5 : ℝ) ∧
    ∀ p ∈ closure I, (p : ℝ) ≤ r) ∧
  (∀ p ∈ I, ∀ x ≤ p, scalarFullCDF D x ≤ 2*v) ∧
  ∀ p ∈ I,
    let x : ℝ := p
    x * (imageMultiplier D x - 1) - scalarDisplacement D p =
      ∫ y in (0 : ℝ)..x, y * rightCurvature D (projIcc 0 1 (by norm_num) y) ∧
    c*x^3 ≤ x * (imageMultiplier D x - 1) - scalarDisplacement D p ∧
    ∃ a ≥ c*j, HasDerivAt (fun y : ℝ => (imageGamma D y - y) / y) a x

def FarShellComparisonOn (D : Trial) (Δ r Cg cLo CLo Cb Cw : ℝ) : Prop :=
  let E := scalarExcess D.β (imageProfile D)
  StrictMono (varianceMap D) ∧ Continuous (varianceMap D) ∧ Function.Surjective (varianceMap D) ∧
  Continuous (scalarFullCDF D) ∧
  (∀ q, scalarFullCDF D (varianceMap D q) = cdf D q) ∧
  (∀ q : Level, (freeMeasure D) {q} = 0) ∧ (1 : Level) ∉ freeSupport D ∧
  0 ≤ E ∧ E ≤ Cb * baseDefect D.N D.β D.ρ ∧
  (∀ p : Level, (p : ℝ) ≤ Cg*(scalarFullCDF D p + E^(1/5 : ℝ))) ∧
  (∀ p : Level, (p : ℝ) ≤ r → cLo*(p : ℝ) - CLo*scalarFullCDF D p ≤ rightCurvature D p) ∧
  (∀ q ∈ freeSupport D, (varianceMap D q : ℝ) ≤ Cw*(cdf D q + Δ)) ∧
  (∀ p : Level, (p : ℝ) ≤ r →
    let x : ℝ := p
    x * (imageMultiplier D x - 1) - scalarDisplacement D p =
      ∫ y in (0 : ℝ)..x, y * rightCurvature D (projIcc 0 1 (by norm_num) y)) ∧
  ∀ p : Level, 0 < (p : ℝ) → (p : ℝ) ≤ r →
    HasDerivAt (fun y : ℝ => (imageGamma D y - y) / y)
      (((p : ℝ) * (imageMultiplier D (p : ℝ) - 1) - scalarDisplacement D p) / (p : ℝ)^2)
      (p : ℝ)

end SKUpper
