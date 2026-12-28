module
public import SKUpper.Definitions.Local.VI.Stable
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativeFollowup
open scoped Topology ContDiff Classical

namespace SKUpper

def StableMultiplierEndpointFixedCompressionStatement : Prop :=
  ∀ D : Trial, ∀ h : StableOrdinary D,
    letI : IsFiniteMeasure (freeMeasure D) :=
      inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure D.profile.val D.s))
    let J := stableResponse D (stableTimeRange D h)
    varianceMap D = id ∧ freeMeasure D {(1 : Level)} = 0 ∧
    stableScalarSpeed D = scalarSpeed D ∧
    stableScalarSpeed D = D.β^2 * (1 - (1 - D.ρ) / (D.N : ℝ)) ∧
    (∀ v : Lp ℝ 2 (freeMeasure D), (stableCompression D v : Lp ℝ 2 (freeMeasure D))
      =ᵐ[freeMeasure D] endpointInteriorIndicator v) ∧
    (∀ (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1))
        (_h0 : f 0 = 0) (_h1 : f 1 = 0),
      ∃ (φ : endpointFixedLipschitzTests) (δ : ℝ), φ.val = scalarSmoothTransportTest f hf ∧
        0 < δ ∧
        (∀ p : Level, ContDiffOn ℝ 1
          (fun θ => FRSB.Gamma (stableScalarBeta D)
            (scalarTransportMeasure D.profile.val φ.val θ) (scalarLevelTransport φ.val θ p))
          (Ioo (-δ) δ)) ∧
        (∀ᵐ p ∂freeMeasure D, (J (endpointFixedLipschitzLinearEmbedding (freeMeasure D) φ)
            : Lp ℝ 2 (freeMeasure D)) p =
          if p ∈ overlapEndpointSet then 0 else
            deriv (fun θ => FRSB.Gamma (stableScalarBeta D)
              (scalarTransportMeasure D.profile.val φ.val θ) (scalarLevelTransport φ.val θ p)) 0)) ∧
    Dense {v : stableTransportSpace D | ∃ (f : ℝ → ℝ)
      (hf : ContDiffOn ℝ ∞ f (Icc (0 : ℝ) 1)) (φ : endpointFixedLipschitzTests),
        φ.val = scalarSmoothTransportTest f hf ∧
        v = endpointFixedLipschitzLinearEmbedding (freeMeasure D) φ}

def StableMultiplierUpperResponseFormStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ D : Trial, N₀ ≤ D.N → D.β = β → ∀ h : StableOrdinary D,
      let excess := scalarExcess β D.profile.val
      (∀ p : Level, max 0 (stableMultiplier D p - 1) ≤ C * (excess ^ (2/5 : ℝ) + (D.N : ℝ)⁻¹)) ∧
      C * (excess ^ (2/5 : ℝ) + (D.N : ℝ)⁻¹) ≤ D.ρ / 4 ∧
      ∀ v : stableTransportSpace D,
        inner ℝ v (stableResponse D (stableTimeRange D h) v) ≤ (1 + D.ρ / 4) * ‖v‖ ^ 2

end SKUpper
