module
public import UClockMismatch
public import UNearMaskReceipts

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def earlyCorrectedMean (D : Trial) (P : Level → ℝ) (q : Level) : ℝ :=
  scalarDisplacement D (varianceMap D q)-P (varianceMap D q)-nearClockMismatch D q

def earlyMeanScale (D : Trial) (short : Bool) (j : ℕ) : ℝ :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let Z := (2:ℝ)^j
  if short then r^3*A^(-(7/1000:ℝ))+r^3*A^(-(10:ℝ))*Z^2
  else r^3*A^(-(1/100:ℝ))

def earlyMeanLog (D : Trial) (short : Bool) (j : ℕ) (k : ℝ) : ℝ :=
  if short then (1+(j:ℝ))^k else logSize D.N^k

structure EarlyNearMeanRowPrices (D : Trial) (P : Level → ℝ) (η : Measure Level)
    (short : Bool) (j : ℕ) (b C k : ℝ) (linear quadratic cubic : Level → ℝ) : Prop where
  linear_integrable : Integrable linear η
  quadratic_integrable : Integrable quadratic η
  cubic_integrable : Integrable cubic η
  readout : earlyCorrectedMean D P =ᵐ[η] fun q => linear q+quadratic q+cubic q
  quadratic_price : (∫ q, |quadratic q| ∂η) ≤
    C*earlyMeanLog D short j k*(b*integratedVariance D η+earlyMeanScale D short j)
  linear_cubic_price :
    (∫ q, |linear q| ∂η)+(∫ q, |cubic q| ∂η) ≤
      C*earlyMeanLog D short j k*earlyMeanScale D short j

theorem EarlyNearMeanRowPrices.error {D : Trial} {P : Level → ℝ} {η : Measure Level}
    {short : Bool} {j : ℕ} {b C k : ℝ} {linear quadratic cubic : Level → ℝ}
    (h : EarlyNearMeanRowPrices D P η short j b C k linear quadratic cubic) :
    Integrable (earlyCorrectedMean D P) η ∧
    (∫ q, |earlyCorrectedMean D P q| ∂η) ≤
      (2*C)*earlyMeanLog D short j k*(earlyMeanScale D short j+b*integratedVariance D η)
      -C*earlyMeanLog D short j k*b*integratedVariance D η := by
  have hF : Integrable (earlyCorrectedMean D P) η :=
    ((h.linear_integrable.add h.quadratic_integrable).add h.cubic_integrable).congr h.readout.symm
  refine ⟨hF,?_⟩
  have hE := integral_mono_ae hF.abs ((h.linear_integrable.abs.add h.quadratic_integrable.abs).add
      h.cubic_integrable.abs)
    (h.readout.mono fun q hq => by
      change |earlyCorrectedMean D P q| ≤ (|linear q|+|quadratic q|)+|cubic q|
      rw [hq]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _))
  simp only [Pi.add_apply] at hE
  have he₁ := integral_add (h.linear_integrable.abs.add h.quadratic_integrable.abs) h.cubic_integrable.abs
  have he₂ := integral_add h.linear_integrable.abs h.quadratic_integrable.abs
  simp only [Pi.add_apply] at he₁ he₂
  rw [he₁,he₂] at hE
  linarith only [hE,h.quadratic_price,h.linear_cubic_price]

structure EarlyNearMeanInput (D : Trial) (η : Measure Level) (i : ℕ) (far : ℝ)
    (short : Bool) (C k : ℝ) (P : Level → ℝ) : Prop where
  dominated : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior)
  primitive_measurable : Measurable P
  primitive_bounded : BddAbove (range fun p => |P p|)
  primitive_variation : eVariationOn P univ < ⊤
  primitive_price : scalarPrimitiveBV P ≤
    C*(if short then 1 else logSize D.N^k)*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))
  mask_price : ∀ (j : ℕ) (E : Set Level) (b : ℝ), MeasurableSet E → 0 ≤ b →
    b ≤ (9/4)*radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)*(2:ℝ)^j →
    (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
    ∃ θ : Measure Level, θ ≤ η.restrict E ∧
      let A := D.ρ/hardStart D.N
      let Z := (2:ℝ)^j
      D.ρ*integratedVariance D (η.restrict E-θ) ≤
        C*earlyMeanLog D short j k*(pressureBudget D.N*A^(-(1/500:ℝ))*Z^(-(1/9:ℝ))) ∧
      Integrable (earlyCorrectedMean D P) θ ∧
      (∫ q, |earlyCorrectedMean D P q| ∂θ) ≤
        C*earlyMeanLog D short j k*(earlyMeanScale D short j+b*integratedVariance D θ)

end
end SKSharp.UpperFlank
