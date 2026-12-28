module
public import SKUpper.Statements.II.ReceivingRuleProjectionParts
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Definitions.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
namespace SKUpper

abbrev sideRevealField {Ω A : Type*} [MeasurableSpace A] {n : ℕ}
    (τ : Fin n → Level) (ξ : Fin n → Ω → A) (q : Level) : MeasurableSpace Ω :=
  ⨆ i : {i : Fin n // τ i ≤ q}, MeasurableSpace.comap (ξ i.val) inferInstance

def ReceivingRuleEarlierRevealPreservesLawStatement : Prop :=
  ∀ (Ω A V : Type) [m : MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration Level m),
    UsualProjectionFiltration P F →
    ∀ (n : ℕ) (τ : Fin n → Level) (ξ : Fin n → Ω → A) (X : Ω → V),
      (∀ i, Measurable (ξ i)) → Measurable X →
    let R := sideRevealField τ ξ
    (∀ (q : Level) (u : V → ℝ) (v : Ω → ℝ), Measurable u → Measurable[R q] v →
      (∀ y, |u y| ≤ 1) → (∀ x, |v x| ≤ 1) →
      P[(fun x => u (X x) * v x) | F q] =ᵐ[P]
        (fun x => P[(u ∘ X) | F q] x * P[v | F q] x)) →
    ∀ (q : Level) (u : V → ℝ), Measurable u → (∃ C : ℝ, ∀ y, |u y| ≤ C) →
      P[(u ∘ X) | augmentedPast P (fun r => F r ⊔ R r) q] =ᵐ[P] P[(u ∘ X) | F q]

def ReceivingRuleUnusedSideStatement : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : MeasurableSpace Ω), H ≤ m → ∀ (n : ℕ) (c left right : Ω → Fin n → ℝ),
    Measurable[H] c → Measurable[H] right → Measurable left →
    (∀ x j, |c x j| ≤ 1 ∧ |left x j| ≤ 1 ∧ |right x j| ≤ 1) →
    (∀ j, P[(fun x => left x j) | H] =ᵐ[P] (fun x => c x j)) →
    let r := fun x => ∑ j, (left x j * right x j - (c x j)^2)
    let L := fun x => ∑ j, c x j * (right x j - c x j)
    P[r | H] =ᵐ[P] L ∧ lpNorm L 2 P ≤ lpNorm r 2 P

def ReceivingRuleEarlierRevealStatement : Prop :=
  ReceivingRuleEarlierRevealPreservesLawStatement ∧ ReceivingRuleUnusedSideStatement

def ReceivingRuleTinyBandMassStatement : Prop :=
  ∀ (D : Trial) (C : ℝ), 0 ≤ C → ∀ η : ℕ → Measure Level,
    (∀ i, η i ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D i)) →
    ∀ J : Finset ℕ, (∀ i ∈ J, bandValue D.s i < (D.N : ℝ)⁻¹) →
      (∑ i ∈ J, (η i).real univ) ≤ 4 * C / (D.N : ℝ)

def ReceivingRuleLastNormStatement : Prop :=
  ∀ (β Cdom : ℝ), 1 < β → 0 < Cdom → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial), D.β = β → MomentTrial D →
    ∀ (i : ℕ) (η : Measure Level),
      η ≤ ENNReal.ofReal Cdom • (freeMeasure D).restrict (cdfBand D i) →
    ∀ (pair : Bool),
      let j := fun q => if pair then physicalThermalSquare D q else longitudinal D q
      let M := clockMass D.N D.β D.ρ
      Integrable (fun q => Real.sqrt (j q)) η ∧
      (∫ q, Real.sqrt (j q) ∂η) ≤ C * logSize D.N ^ C / Real.sqrt M ∧
      ∀ (test a ε A grouped outside : Level → ℝ),
        Measurable test → Measurable a → Measurable ε →
        (∀ᵐ q ∂η, 0 ≤ a q ∧ 0 ≤ ε q ∧
          |test q| ≤ (a q * Real.sqrt (j q) + ε q) * A q * grouped q * outside q) →
        ∀ (a₀ B B₁ B₂ : ℝ), 0 ≤ a₀ → 0 ≤ B → 0 ≤ B₁ → 0 ≤ B₂ →
          (∀ᵐ q ∂η, a q ≤ a₀ ∧ 0 ≤ A q ∧ A q ≤ B ∧
            0 ≤ grouped q ∧ grouped q ≤ B₁ ∧ 0 ≤ outside q ∧ outside q ≤ B₂) →
          Integrable ε η →
          Integrable test η ∧ |∫ q, test q ∂η| ≤
            B * B₁ * B₂ * (a₀ * (C * logSize D.N ^ C / Real.sqrt M) + ∫ q, ε q ∂η)

def ReceivingRuleThermalLastStatement : Prop :=
  ReceivingRuleTinyBandMassStatement ∧ ReceivingRuleLastNormStatement

end SKUpper
