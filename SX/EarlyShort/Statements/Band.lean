module
public import SX.EarlyShort.Interface
public import UWideTailScale

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

def ESLineStatement : Prop :=
  ∀ (n : ℕ) (β ρ : ℝ), 2 ≤ n → hardStart n ≤ ρ →
    ∀ O : Trial, AtTimeSumNode n β ρ O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    A ≤ r^(-(7/20:ℝ)) → ∀ v : ℝ, A^(-(501/500:ℝ)) ≤ v →
      rankWidth r A ≤ v ∧
      fineMeasure O D v ≤ ENNReal.ofReal (fineDensity A v) • levelLength

def ESRestrictionStatement : Prop :=
  ∀ (O D : Trial) (top : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ × ℝ)),
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let W := UpperFlank.width r A
    let v := bandValue D.s i
    let η := earlyLongOriginal O D top i far U
    η ≤ trimmedMeasure (baseBand O D top A i) W (W/flankFactor A v) ∧
    η ≤ baseBand O D top A i ∧
    η ≤ fineMeasure O D v ∧
    η ≤ (freeMeasure D).restrict (hardNear D i far)

def ESRetentionStatement : Prop :=
  ∀ (O D : Trial) (top : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ × ℝ)),
    let A := D.ρ/hardStart D.N
    let η := earlyLongOriginal O D top i far U
    VarianceClockGeometry D → VarianceClockMassTransport D →
    η ≤ baseBand O D top A i →
    η ≤ (freeMeasure D).restrict (hardNear D i far) →
    η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior) ∧
    ∀ᵐ q ∂η, q ∈ closedBand D top A (bandValue D.s i) ∧
      BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard U

structure ESBandData (O D : Trial) (top : ℝ) (i : ℕ) (far : ℝ)
    (U : Finset (ℝ × ℝ)) : Prop where
  clock : VarianceClockGeometry D
  transport : VarianceClockMassTransport D
  width_le : rankWidth (radius D.N) (D.ρ/hardStart D.N) ≤ bandValue D.s i
  trim :
    let A := D.ρ/hardStart D.N
    let W := UpperFlank.width (radius D.N) A
    earlyLongOriginal O D top i far U ≤
      trimmedMeasure (baseBand O D top A i) W (W/flankFactor A (bandValue D.s i))
  density : earlyLongOriginal O D top i far U ≤
    ENNReal.ofReal (fineDensity (D.ρ/hardStart D.N) (bandValue D.s i)) • levelLength
  interior : earlyLongOriginal O D top i far U ≤
    (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)
  retained : ∀ᵐ q ∂earlyLongOriginal O D top i far U,
    q ∈ closedBand D top (D.ρ/hardStart D.N) (bandValue D.s i) ∧
      BandIntervalAxis.coordinate D .scalar q ∉ coarseDiscard U

def ESBandStatement : Prop :=
  ∀ (n : ℕ) (β ρ : ℝ), 2 ≤ n → hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    let A := D.ρ/hardStart D.N
    A ≤ (radius D.N)^(-(7/20:ℝ)) →
    ∀ (top : ℝ) (i : ℕ) (far : ℝ) (U : Finset (ℝ × ℝ)),
    A^(-(501/500:ℝ)) ≤ bandValue D.s i → ESBandData O D top i far U

end
end SKSharp
