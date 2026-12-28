module
public import SKUpper.Statements.III.SingleForkNearCurvatureV2
public import SKUpper.Definitions.Local.II.MomentFork

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper

def singleForkFarBothOriginalQuadratic (D : Trial) (q : Level) : ℝ :=
  if h : Nonempty (singleForkAppendsChoice D q) then
    let A := (Classical.choice h).val
    sourcePrefactor D false * A.integral (fun u v =>
      let X := A.summand u v
      if atOriginalTag X.history X.first q ∧ atOriginalTag X.history X.second q then
        scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)
      else 0)
  else 0

def singleForkFarMixedQuadratic (D : Trial) (q : Level) : ℝ :=
  singleForkNearQuadratic D q - singleForkFarBothOriginalQuadratic D q

def SingleForkFarShellRawParityStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ f₀ C : ℝ, 1 ≤ f₀ ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), β = D.β →
      N₀ ≤ D.N → f₀ ≤ K.far → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (j m : ℕ), 1 ≤ m →
        let η := (freeMeasure D).restrict (farShell D j m K.far)
        AEStronglyMeasurable (singleForkFarBothOriginalQuadratic D) η ∧
        ∀ᵐ q ∂η, |singleForkFarBothOriginalQuadratic D q| ≤
          C * ((2 : ℝ) ^ m)⁻¹ * (singleForkPrefixVariance D q + physicalThermalSquare D q)

def SingleForkFarShellMixedPriceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ f₀ C k : ℝ, 1 ≤ f₀ ∧ 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → f₀ ≤ K.far → tag ≠ .ordinary → SectionFive D K tag →
      ∀ (j m : ℕ), 1 ≤ m →
        let I := farShell D j m K.far
        Integrable (singleForkFarMixedQuadratic D) ((freeMeasure D).restrict I) ∧
        (∫ q in I, |singleForkFarMixedQuadratic D q| ∂freeMeasure D) ≤
          C * logSize D.N ^ k / clockMass D.N D.β D.ρ

end SKUpper
