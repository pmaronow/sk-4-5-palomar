module
public import SX.Long.Statements.PathBase
public import SKUpper.Statements.II.PinnedGradientEnergyParts

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.Long
noncomputable section

def density (D : Trial) (χ : Measure LongList) (q : Level) :=
  ((χ.map Prod.fst).rnDeriv (freeMeasure D) q).toReal +
    ((χ.map Prod.snd).rnDeriv (freeMeasure D) q).toReal

def scoreTest (D : Trial) (f : LongTest) : Field D := fun z ω =>
  let F := fun u : Path.Point D => f z (Thermal.planted D z.2 u) (Thermal.planted D z.1 u)
  F ω - ∫ u, F u ∂Path.law D

def traceCost (D : Trial) (χ : Measure LongList) (L : ℝ) :=
  4*L^2/(D.N:ℝ)^2 * ∫ q, density D χ q ^ 2 * plantedPinTrace D q ∂freeMeasure D

def DensityData (D : Trial) (i : ℕ) (χ : Measure LongList) : Prop :=
  let d := density D χ
  MemLp d 2 (freeMeasure D) ∧
  Integrable (fun q => d q ^ 2 / cdf D q) (freeMeasure D) ∧
  (∫ q, d q ^ 2 / cdf D q ∂freeMeasure D) ≤ 4*χ.real univ / bandValue D.s i

def DensityStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (χ : Measure LongList), ListLaw D i χ → DensityData D i χ

def GradientStatement : Prop :=
  Local fun D i _ χ L f => DensityData D i χ →
    Sq D (average χ (scoreTest D f)) (traceCost D χ L)

def TraceBoundStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (χ : Measure LongList), MomentTrial D → ListLaw D i χ →
    DensityData D i χ → ∀ L : ℝ, 0 ≤ L →
      Integrable (fun q => density D χ q ^ 2 * plantedPinTrace D q) (freeMeasure D) ∧
      traceCost D χ L ≤ 64 * rate D i χ L

def PlantedStatement : Prop :=
  Local fun D i _ χ L f => Sq D (average χ (scoreTest D f)) (64 * rate D i χ L)

def TestBoundsStatement : Prop :=
  Local fun D _ _ χ L f =>
    Bounded D χ L (longCenteredTest D f) ∧ Bounded D χ (4*L) (scoreTest D f) ∧
      ∀ z, ∀ᵐ ω ∂Path.law D, |longCenteredTest D f z ω| ≤ 4*L

def mismatch (D : Trial) (f : LongTest) : Field D := fun z ω =>
  f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω) -
    f z (Thermal.planted D z.2 ω) (Thermal.planted D z.1 ω)

def MismatchStatement : Prop :=
  Local fun D _ _ χ L f =>
    let G := mismatch D f
    Measurable (Function.uncurry G) ∧
    Integrable (fun u : LongList × Path.Point D => G u.1 u.2 ^ 2) (χ.prod (Path.law D)) ∧
    ∀ z, Integrable (fun ω => G z ω ^ 2) (Path.law D) ∧
      (∫ ω, G z ω ^ 2 ∂Path.law D) ≤ 8*L^2*(longitudinal D z.1 + longitudinal D z.2)

def LongitudinalStatement : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t → ∀ χ, ListLaw D i χ →
    let h := fun z : LongList => longitudinal D z.1 + longitudinal D z.2
    Integrable h χ ∧ (∫ z, h z ∂χ) ≤ 2*t^2/(mass D * bandValue D.s i)

def CenteringStatement : Prop :=
  Local fun D _ _ χ L f =>
    Bounded D χ L (longCenteredTest D f) → Bounded D χ (4*L) (scoreTest D f) →
    let G := mismatch D f
    Measurable (Function.uncurry G) →
    Integrable (fun u : LongList × Path.Point D => G u.1 u.2 ^ 2) (χ.prod (Path.law D)) →
    Sq D (fun ω => average χ (longCenteredTest D f) ω - average χ (scoreTest D f) ω)
      (χ.real univ * (∫ z, ∫ ω, G z ω ^ 2 ∂Path.law D ∂χ))

def TransferStatement : Prop :=
  Local fun D i t χ L f =>
    Sq D (fun ω => average χ (longCenteredTest D f) ω - average χ (scoreTest D f) ω)
      (16*t^2 * rate D i χ L)

def PinLeavesStatement : Prop :=
  DensityStatement ∧ GradientStatement ∧ TraceBoundStatement ∧ TestBoundsStatement ∧
    MismatchStatement ∧ LongitudinalStatement ∧ CenteringStatement

end
end SKSharp.Long
