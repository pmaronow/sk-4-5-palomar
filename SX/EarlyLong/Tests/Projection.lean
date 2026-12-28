module
public import SX.Long.Path
public import SX.Expand.Interface

@[expose] public section

open Set MeasureTheory SKUpper
open scoped ENNReal
namespace SKSharp.EL
noncomputable section
open UpperFlank

def Pairing (D : Trial) (χ : Measure LongList) (f : LongTest)
    (w : Option (LongList → Level)) (cost : ℝ) : Prop :=
  (∃ P, LongVersion D χ f w P) ∧
  ∀ P, LongVersion D χ f w P →
  ∀ (b : Bool) (l u : LongList → Level), Measurable l → Measurable u →
    let H := fun z y => ∫ ω, P z ω * longFreshObservation D b y ω ∂Path.law D
    let J := fun z => ∫ y in Icc (l z) (u z), H z y ∂freeMeasure D
    Integrable (Function.uncurry H) (χ.prod (freeMeasure D)) ∧ Integrable J χ ∧
      (∫ z, |J z| ∂χ) ≤ cost

def FreshAt (D : Trial) (i : ℕ) (c : ℝ) : Prop :=
  ∀ (χ : Measure LongList) [IsFiniteMeasure χ], χ.real univ ≤ bandValue D.s i →
    χ.map Prod.fst ≤ (freeMeasure D).restrict (cdfBand D i) →
    χ.map Prod.snd ≤ (freeMeasure D).restrict (cdfBand D i) →
    (∀ᵐ z ∂χ, z.2 ≤ z.1) →
    ∀ (L : ℝ) (f : LongTest), 0 ≤ L →
    Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2) →
    (∀ z, f z 0 0 = 0) →
    (∀ z x y x' y', |f z x y - f z x' y'| ≤ L*(|x-x'|+|y-y'|)) →
    ∀ w : Option (LongList → Level),
      w = none ∨ w = some Prod.fst ∨ w = some Prod.snd ∨ (∃ t, w = some (fun _ => t)) →
      Pairing D χ f w (c*L / clockMass D.N D.β D.ρ)

def clippedTest (D : Trial) (H b : ℝ) (a : LongList → ℝ) : LongTest :=
  fun z x y => a z * (SKUpper.clip H x * SKUpper.clip (2*|x|+b) y - clipMeanAt D H z.2 * y)

def ProjectionTestStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (c H W b : ℝ) (η : Measure Level) (S : Set Level)
    (π : Measure LongList), 0 < D.ρ → 0 ≤ H → H ≤ b → FreshAt D i c →
    η ≤ (freeMeasure D).restrict (cdfBand D i) → η.real univ ≤ 2*bandValue D.s i →
    ActualOrderedGeometry D η S H W b π →
    ∀ (E : Set LongList), MeasurableSet E → ∀ a : LongList → ℝ, Measurable a →
    (∀ z, |a z| ≤ 1) →
    Pairing D (π.restrict E) (clippedTest D H b a) (some Prod.snd)
      (2 * (c*(5*b)/clockMass D.N D.β D.ρ)) ∧
    Pairing D ((π.restrict E).map fun z => (z.2,z.2)) (clippedTest D H b a)
      (some Prod.snd) (2 * (c*(5*b)/clockMass D.N D.β D.ρ))

def DiagonalTestStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (c : ℝ) (η : Measure Level), FreshAt D i c →
    η ≤ (freeMeasure D).restrict (cdfBand D i) → η.real univ ≤ 2*bandValue D.s i →
    ∀ w : Option (LongList → Level),
      w = none ∨ w = some Prod.fst ∨ w = some Prod.snd ∨ (∃ t, w = some (fun _ => t)) →
      Pairing D (η.map fun q => (q,q)) (fun _ x _ => x) w
        (2 * (c*1/clockMass D.N D.β D.ρ))

end
end SKSharp.EL
