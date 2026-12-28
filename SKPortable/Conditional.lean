module

public import SKPortable.Clipping
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

namespace SKPortable

universe u v

def ConditionalMarkovStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : MeasurableSpace Ω) (X : Ω → ℝ) (d ε : ℝ),
    G ≤ m → Integrable X μ → 0 ≤ d → 0 < ε →
    (∀ᵐ sample ∂μ, positivePart (μ[X | G] sample - d) ≤
      μ[(fun x => positivePart (X x - d)) | G] sample) ∧
    (∀ᵐ sample ∂μ, positivePart (|μ[X | G] sample| - d) ≤
      μ[(fun x => positivePart (|X x| - d)) | G] sample) ∧
    μ.real {sample | d + ε < |μ[X | G] sample|} ≤
      (∫ sample, positivePart (|X sample| - d) ∂μ) / ε

def AveragedMarkovStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {Θ : Type v} [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (Z : Θ × Ω → ℝ≥0∞) (d ε : ℝ),
    Measurable Z → 0 ≤ d → 0 < ε →
    μ {sample | ENNReal.ofReal (d + ε) < ∫⁻ θ, Z (θ, sample) ∂ρ} ≤
      (∫⁻ sample, ∫⁻ θ, Z (θ, sample) - ENNReal.ofReal d ∂ρ ∂μ) / ENNReal.ofReal ε

def AveragedProjectedMarkovStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {Θ : Type v} [MeasurableSpace Θ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (G : Θ → MeasurableSpace Ω) (Z Zproj : Θ × Ω → ℝ) (d ε : ℝ),
    (∀ θ, G θ ≤ m) → Measurable Z → Measurable Zproj → (∀ p, 0 ≤ Z p) →
    (∀ θ, Integrable (fun sample => Z (θ, sample)) μ) →
    (∀ θ, (fun sample => Zproj (θ, sample)) =ᵐ[μ] μ[(fun sample => Z (θ, sample)) | G θ]) →
    0 ≤ d → 0 < ε →
    (∀ᵐ sample ∂μ, ρ {θ | Zproj (θ, sample) < 0} = 0) ∧
    μ {sample | ENNReal.ofReal (d + ε) < ∫⁻ θ, ENNReal.ofReal (Zproj (θ, sample)) ∂ρ} ≤
      (∫⁻ sample, ∫⁻ θ, ENNReal.ofReal (Z (θ, sample) - d) ∂ρ ∂μ) / ENNReal.ofReal ε

def IsSmoothRamp (b w : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ Monotone g ∧
  (∀ x ≤ w, g x = 0) ∧ (∀ x, w + 4 * b ≤ x → g x = 1) ∧
  ∀ x, 0 ≤ deriv g x ∧ deriv g x ≤ 1 / (2 * b)

def SmoothRampStatement : Prop :=
  ∀ b w : ℝ, 0 < b → ∃ g, IsSmoothRamp b w g

def MedianRampStepStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X energy : Ω → ℝ) (b w cap η : ℝ) (g : ℝ → ℝ),
    AEMeasurable X μ → AEMeasurable energy μ →
    (∀ᵐ sample ∂μ, 0 ≤ energy sample ∧ energy sample ≤ cap) → 0 < b → 0 ≤ η →
    IsSmoothRamp b w g → 1 / 2 ≤ μ.real {sample | X sample ≤ w} →
    μ.real {sample | b ^ 2 < energy sample} ≤ η →
    Var[(fun sample => g (X sample)); μ] ≤ (∫ sample, deriv g (X sample) ^ 2 * energy sample ∂μ) →
    μ.real {sample | w + 4 * b < X sample} ≤ μ.real {sample | w < X sample} / 2 + cap * η / (2 * b ^ 2)

def MedianRampStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X energy : Ω → ℝ) (N : ℕ) (b b' width η D ell : ℝ),
    2 ≤ N → 0 ≤ b → 0 ≤ b' → (N : ℝ) ^ (-b') ≤ width →
    0 ≤ η → η ≤ 1 → 0 < D → 1 ≤ ell →
    AEMeasurable X μ → AEMeasurable energy μ →
    (∀ᵐ sample ∂μ, |X sample| ≤ 1) → (∫ sample, X sample ∂μ) = 0 →
    (∀ᵐ sample ∂μ, 0 ≤ energy sample ∧ energy sample ≤ (N : ℝ) ^ b) →
    μ.real {sample | width ^ 2 < energy sample} ≤ η →
    (∀ (w : ℝ) (g : ℝ → ℝ), IsSmoothRamp width w g →
      (Var[(fun sample => g (X sample)); μ] ≤ (∫ sample, deriv g (X sample) ^ 2 * energy sample ∂μ)) ∧
      (Var[(fun sample => 1 - g (-X sample)); μ] ≤
        (∫ sample, deriv g (-X sample) ^ 2 * energy sample ∂μ))) →
    μ.real {sample | 8 * (D / Real.log 2 + 1) * ell * width + (N : ℝ) ^ (-2 : ℤ) < |X sample|} ≤
      (N : ℝ) ^ (b + 2 * b' + 4) * (η + Real.exp (-D * ell))

def ConditionalExponentialMomentStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : MeasurableSpace Ω) (U : Ω → ℝ) (cutoff rate tilt prefactor cap : ℝ),
    G ≤ m → AEMeasurable U μ → (∀ᵐ sample ∂μ, 0 ≤ U sample ∧ U sample ≤ cap) →
    0 ≤ cutoff → 0 < tilt → tilt < rate → 0 ≤ prefactor →
    (∀ s, cutoff ≤ s →
      ∀ᵐ sample ∂μ, μ[(Set.indicator {x | s < U x} (fun _ => (1 : ℝ))) | G] sample ≤
        prefactor * Real.exp (-rate * s)) →
    ∀ᵐ sample ∂μ, μ[(fun x => Real.exp (tilt * U x)) | G] sample ≤
      Real.exp (tilt * cutoff) +
        prefactor * tilt / (rate - tilt) * Real.exp (-(rate - tilt) * cutoff)

def ConditionalPredictionTailStatement : Prop :=
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G H J : MeasurableSpace Ω) (first second : Ω → ℝ)
    (cap scale tilt prefactor threshold : ℝ),
    G ≤ H → H ≤ J → J ≤ m →
    StronglyMeasurable[J] first → AEMeasurable second μ →
    (∀ᵐ sample ∂μ, |first sample| ≤ cap ∧ |second sample| ≤ cap) →
    μ[second | J] =ᵐ[μ] μ[first | H] →
    0 ≤ scale → 0 < tilt → 0 ≤ prefactor →
    (∀ᵐ sample ∂μ, μ[(fun x => Real.exp (tilt * (scale * (first x - second x) ^ 2))) | G] sample
      ≤ prefactor) →
    let sq := fun sample => (first sample - μ[first | H] sample) ^ 2
    (∀ᵐ sample ∂μ,
      μ[(Set.indicator {x | threshold < scale * sq x} (fun _ => (1 : ℝ))) | G] sample
        ≤ prefactor * Real.exp (-tilt * threshold)) ∧
    (∀ᵐ sample ∂μ,
      μ[(Set.indicator {x | threshold < scale * μ[sq | H] x} (fun _ => (1 : ℝ))) | G] sample
        ≤ prefactor * Real.exp (-tilt * threshold))

end SKPortable
