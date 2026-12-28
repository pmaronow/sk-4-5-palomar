module
public import SX.Errors.Statements.Slots

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal

namespace SKSharp
noncomputable section
open Heat Heat.Spine Heat.Sites Moving Energy

def errSlotInner (D : Trial) (p : Level) (H : Path.Point D → ℝ) : Prop :=
  let J := fun ω => Path.covarianceForm D p (Path.x D p ω) ω
  Integrable (fun ω => |H ω| * J ω) (Path.law D) ∧
  Integrable (fun ω => (H ω)^2 * J ω) (Path.law D) ∧
  Integrable (fun ω => |H ω| * V D p ω) (Path.law D) ∧
  Integrable (fun ω => (H ω)^2 * V D p ω) (Path.law D)

def SlotsInnerStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ → ∀ (O : Type) (S : Spine O) (p : Level)
    (f : Path.Point D → SideOutcome D.N S → ℝ) (B : SideOutcome D.N S → ℝ),
    (∀ y, Measurable (fun ω => f ω y)) →
    (∀ᵐ ω ∂Path.law D, ∀ y, |f ω y| ≤ B y) →
    errSlotInner D p (fun ω => ∫ y, f ω y ∂S.trialSideKernel D ω)

def errSlotUnary {X : Type} [MeasurableSpace X] (D : Trial) (χ : Measure X)
    (p : X → Level) (C : ℝ) : Prop :=
  Majorant χ (fun z => SKUpper.longitudinal D (p z)) C ∧
  Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) C

def errSlotPair {X : Type} [MeasurableSpace X] (D : Trial) (χ : Measure X)
    (p t : X → Level) (w : ℝ) (m : ℕ) (C E : ℝ) : Prop :=
  Majorant χ (fun z => weightedJ D (p z) (t z) w m) C ∧
  Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) w m ω * V D (p z) ω ∂Path.law D) E

def errSlotWords {X ι : Type} [MeasurableSpace X] (D : Trial) (χ : Measure X)
    (p : X → Level) (t : ι → X → Level) (w : ι → ℝ) (s : Finset ι)
    (d P e : ℕ) (E : ℝ) : Prop :=
  ∀ (O : Type) (S : X → Spine O)
    (f : (z : X) → Path.Point D → SideOutcome D.N (S z) → ℝ)
    (g : ι → (z : X) → SideOutcome D.N (S z) → ℝ),
    (∀ᵐ z ∂χ, ∀ y, Measurable (fun ω => f z ω y)) →
    (∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y, |f z ω y| ≤
      Sides.price d P * ∏ i ∈ s, (1 + |g i z y|)^e) →
    (∀ i ∈ s, ∀ᵐ z ∂χ, ∃ c : SidePairSlot (p z) (t i z) (S z), g i z = c.charge D (w i)) →
    let H := fun z ω => ∫ y, f z ω y ∂(S z).trialSideKernel D ω
    WordThermalPrice D χ p H E ∧ (∀ᵐ z ∂χ, errSlotInner D (p z) (H z))

def SlotsWordStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (χ : Measure X) (p : X → Level) (d m J P e I : ℕ) (R : ℝ), 0 ≤ R →
    2*m ≤ J*(d+1) → errSlotUnary D χ p (Sides.price d I * R) →
    ∀ (ι : Type) (s : Finset ι) (t : ι → X → Level) (w : ι → ℝ),
      s.card ≤ J*(d+1) → 2*e*s.card ≤ m →
      (∀ i ∈ s, errSlotPair D χ p (t i) (w i) m (Sides.price d I * R) (Sides.price d I * R)) →
      errSlotWords D χ p t w s d P e (Sides.price d (P+P+J+(1+J)+I) * R)

open LowerFork in
def SlotsSignedWordStatement : Prop :=
  ∀ (β η M₀ A₀ : ℝ), 1 < β → ∀ K : Core β, 0 < η → 2*η ≤ K.c-K.a →
    ShapeBound M₀ → 0 < A₀ → ∀ J P e : ℕ, ∃ I : ℕ,
    ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N=n → D.β=β → D.ρ=r^2 → D.s=(r^4/b^10)/β →
      ∀ σ : Fin (countTiles K L) → Bool,
        Formula D.profile (K.spreadCDF D.s R) (tileLeft K L) L (1/b^11) σ →
        defect D ≤ A₀*R^2 →
      ∀ d m : ℕ, 2 ≤ m → Even m → 2*m ≤ J*(d+1) →
        (∀ i<d, r^10 < 1/(2:ℝ)^(i^3)) →
      ∀ (χ : Measure ℝ) [IsFiniteMeasure χ], χ ≤ volume →
        (∀ᵐ z ∂χ, z ∈ retainedRegion D K (tileLeft K L) L r η) →
      ∀ (u W : ℝ), Sides.Stage r d u W →
      ∀ (ι : Type) (s : Finset ι) (a w : ι → ℝ),
        s.card ≤ J*(d+1) → 2*e*s.card ≤ m → (∀ i ∈ s, Sides.Stage r d (a i) (w i)) →
        errSlotWords D χ (translatedMark u) (fun i => translatedMark (a i)) w s d P e
          (Sides.price d I * r^3)

def SlotsBandDegreeStatement : Prop :=
  ∀ (s : UpperWeightedScales), s.Positive → ∀ (d m : ℕ) (A : ℝ), 1 ≤ A →
    s.total d m A ≤ s.total d m 1 * A^28

def SlotsBandBoundStatement : Prop :=
  ∀ (s : UpperWeightedScales), s.Positive → ∀ J : ℕ, ∃ I : ℕ,
    ∀ (d m : ℕ), m ≤ J*(d+1) → ∀ A : ℝ, 1 ≤ A →
      s.total d m A ≤ Sides.price d I * A^28 ∧
      s.trace d A ≤ Sides.price d I * A^28

open UpperFlank BudgetScale

def errSlotShortRows (X : Type) [MeasurableSpace X] (β top C Q D₀ : ℝ) (B J n : ℕ)
    (G : Trial → ℝ → ℝ → ℝ → ℕ → ℕ → Measure Level → Measure X →
      (X → ℝ) → (X → Level) → Option ℝ → Prop) : Prop :=
  ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
  ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
  ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
  let D := atProfile O μ
  let A := ρ/hardStart n
  let W := UpperFlank.width (radius n) A
  let M := clockMass D.N D.β D.ρ
  ∀ Δ : ℝ, CDFControls D top C Δ → pressureWidth D ≤ Δ → Δ ≤ Q*(root n)^40 →
  A ≤ (ell n)^B → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
  ∀ d m : ℕ, 2 ≤ m → Even m → 2*m ≤ J*(d+1) → (d:ℝ)+1 ≤ D₀*(ell n)^(1/3:ℝ) →
  ∀ (ν ζ : Measure Level) [IsFiniteMeasure ν] [IsFiniteMeasure ζ],
    ν ≤ fineMeasure O D v → (∀ᵐ p ∂ν, p ∈ closedBand D top A v) →
    ζ ≤ trimmedMeasure ν W (W/flankFactor A v) →
  ∀ (χ : Measure X) [IsFiniteMeasure χ] (x : X → ℝ) (q : X → Level),
    Measurable x → Measurable q → χ.map x ≤ volume → χ.map q ≤ ζ →
    (∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)) →
    (∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))) →
  ∀ a : Option ℝ, rankHistoryActive ζ x χ a → G D A W M d m ζ χ x q a

def errSlotShortPairs {X : Type} [MeasurableSpace X] (n : ℕ)
    (cost : ℕ → ℕ → ℝ → ℝ → ℝ × ℝ) (D : Trial) (A W M : ℝ) (d m : ℕ)
    (ζ : Measure Level) (χ : Measure X) (x : X → ℝ) (q : X → Level) (a : Option ℝ) : Prop :=
  ∀ b : Option ℝ, rankHistoryActive ζ x χ b →
    let p := rankHistoryMark ζ x q a
    let t := rankHistoryMark ζ x q b
    (∀ᵐ z ∂χ, |(t z:ℝ)-(p z:ℝ)| ≤ √(radius n)) →
    errSlotPair D χ p t W m (cost d m A M).1 (cost d m A M).2

def SlotsShortPreparedStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (β top C Q D₀ : ℝ), 1 < β → top ∈ Ioo (0:ℝ) 1 →
    1 ≤ C → 1 ≤ Q → 0 ≤ D₀ → ∀ B J : ℕ,
    ∃ s : UpperWeightedScales, s.Positive ∧
      ∀ᶠ n in atTop, errSlotShortRows X β top C Q D₀ B J n
        (errSlotShortPairs n (fun d m A M => (s.total d m A / M, s.trace d A / M)))

def SlotsShortWeightedStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (β top C Q D₀ : ℝ), 1 < β → top ∈ Ioo (0:ℝ) 1 →
    1 ≤ C → 1 ≤ Q → 0 ≤ D₀ → ∀ B J : ℕ, ∃ I : ℕ,
      ∀ᶠ n in atTop, errSlotShortRows X β top C Q D₀ B J n
        (errSlotShortPairs n (fun d _ A M =>
          (Sides.price d I * (A^28/M), Sides.price d I * (A^28/M))))

def SlotsShortWordStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (β top C Q D₀ : ℝ), 1 < β → top ∈ Ioo (0:ℝ) 1 →
    1 ≤ C → 1 ≤ Q → 0 ≤ D₀ → ∀ B J P e : ℕ, ∃ I : ℕ,
      ∀ᶠ n in atTop, errSlotShortRows X β top C Q D₀ B J n fun D A W M d m ζ χ x q a =>
        ∀ (ι : Type) (s : Finset ι) (b : ι → Option ℝ),
          s.card ≤ J*(d+1) → 2*e*s.card ≤ m → (∀ i ∈ s, rankHistoryActive ζ x χ (b i)) →
          let p := rankHistoryMark ζ x q a
          let t := fun i => rankHistoryMark ζ x q (b i)
          (∀ i ∈ s, ∀ᵐ z ∂χ, |(t i z:ℝ)-(p z:ℝ)| ≤ √(radius n)) →
          errSlotWords D χ p t (fun _ => W) s d P e (Sides.price d I * (A^28/M))

end
end SKSharp
