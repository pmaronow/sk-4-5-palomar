module
public import SX.Short.Interface
public import UStripDyadic

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

def ShortStripProbeStatement : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (D : Trial) (i : ℕ) (U : Finset (ℝ × ℝ))
    (ζ : Measure Level) [IsFiniteMeasure ζ] (χ : Measure T) [IsFiniteMeasure χ]
    (x : T → ℝ) (r A : ℝ) (d j m : ℕ), Measurable x → 0 < r → 16 ≤ A →
    VarianceClockGeometry D → m ≤ d → χ.map x ≤ scheduledRankLaw ζ r A d j →
    let v := bandValue D.s i
    let K := upperSlope A v
    let H := rankWidth r A
    let μ := (freeMeasure D).restrict (cdfBand D i)
    let θ := BandIntervalAxis.coordinate D .scalar
    let l := upperRankShift r A m
    let h := upperShift r A m
    let δ := shortClockGap D ζ x r A m
    let p := rankMark ζ l ∘ x
    let u := rankMark ζ (2*l) ∘ x
    let P := upperGrowth A j*(2:ℝ)^m
    v ≤ 1 → ζ ≤ μ → ζ ≤ ENNReal.ofReal (fineDensity A v) • levelLength →
    (∀ᵐ q ∂ζ, θ q ∉ coarseDiscard U) →
    (∀ t ∉ coarseDiscard U, ∀ a b : ℝ, t ∈ Icc a b →
      (μ.map θ).real (Icc a b) ≤ K*(b-a+H)) →
    (∀ᵐ z ∂χ, h ≤ δ z ∧ δ z ≤ 8*P*l ∧
      (freeMeasure D).real (Icc (p z) (u z)) / δ z ≤ 2*K) ∧
    Integrable (fun z => (δ z)⁻¹) χ ∧
    (∀ y : ℝ, (∫ z in stripAt (θ ∘ p) δ y, (δ z)⁻¹ ∂χ) ≤
      3*K*(5+(m:ℝ)+102*Real.log A+12*Real.log ((j:ℝ)+1)))

def ShortDirectionProbeStatement : Prop :=
  ∀ (r A v : ℝ) (j m : ℕ), 0 < r → 16 ≤ A → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
    let h := upperShift r A m
    let R := upperTotalSpan r A j m
    let W := UpperFlank.width r A
    ∀ a : ℝ, h ≤ fineDensity A v*a →
      0 < a ∧ (W+R)/(v^2*a) ≤ 128*A^56*((j:ℝ)+1)^6*(2:ℝ)^m ∧
      fineDensity A v/(v^2*h*W^2*v*A/r^3) ≤ 4*A^5

end
end SKSharp
