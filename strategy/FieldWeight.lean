module
public import OldWeight
public import Posterior
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

open MeasureTheory Set SpinGlass SpinGlass.Targets QuantitativePaper
open scoped BigOperators

namespace SKSharp.TwoCopy
noncomputable section

private theorem terminalWeight_oldWeight_ratio {n : ℕ} (β t : ℝ)
    (p : QuantitativePaper.Couplings n × ℝ) (x : Field n) (σ : Config n) :
    terminalWeight (vectorTerminalExponent n β t p x) σ =
      oldWeight (β*Real.sqrt t) p.1 σ /
        ∑ τ : Config n, oldWeight (β*Real.sqrt t) p.1 τ *
          Real.exp (fieldDot x τ-fieldDot x σ) := by
  let b := β*Real.sqrt t
  let E := vectorTerminalExponent n β t p x
  let A (τ : Config n) := Real.exp (SKMeanBias.hamiltonian b p.1 τ)
  let D (τ : Config n) := Real.exp (fieldDot x τ-fieldDot x σ)
  let C := Real.exp (fieldDot x σ+b*p.2)
  have hbare (τ : Config n) : b*energy n p.1 τ = SKMeanBias.hamiltonian b p.1 τ := by
    rw [← energy_parameter]
    simp only [Paper.skHamiltonian, SKMeanBias.hamiltonian, Paper.spinSign, SKMeanBias.spinSign,
      zero_mul, add_zero]
  have he (τ : Config n) : Real.exp (E τ) = C*(A τ*D τ) := by
    dsimp only [E,C,A,D]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [vectorTerminalExponent, mul_add]
    change b*energy n p.1 τ+b*p.2+fieldDot x τ = _
    rw [hbare]
    ring
  have hs : terminalPartition E = C*(∑ τ : Config n, A τ*D τ) := by
    unfold terminalPartition
    simp_rw [he, Finset.mul_sum]
  have hd : (∑ τ : Config n, oldWeight b p.1 τ * D τ) =
      (∑ τ : Config n, A τ*D τ)/SKMeanBias.partitionFunction b p.1 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun τ _ => by
      change A τ / SKMeanBias.partitionFunction b p.1 * D τ = _
      rw [div_mul_eq_mul_div])
  have hCA : C ≠ 0 := Real.exp_ne_zero _
  have hDσ : D σ = 1 := by simp [D]
  change Real.exp (E σ)/terminalPartition E = oldWeight b p.1 σ / ∑ τ, oldWeight b p.1 τ*D τ
  rw [he,hs,hd,hDσ,mul_one,mul_div_mul_left _ _ hCA]
  change A σ / (∑ τ, A τ*D τ) =
    (A σ/SKMeanBias.partitionFunction b p.1) /
      ((∑ τ, A τ*D τ)/SKMeanBias.partitionFunction b p.1)
  rw [div_div_div_cancel_right₀ (partitionFunction_pos b p.1).ne']

private theorem weightedFieldJensen {n : ℕ} (b : ℝ) (g : SKMeanBias.Couplings n)
    (x : Field n) (σ : Config n) :
    ((∑ τ : Config n, oldWeight b g τ * Real.exp (fieldDot x τ-fieldDot x σ))^2)⁻¹ ≤
      ∑ τ : Config n, oldWeight b g τ * Real.exp (2*(fieldDot x σ-fieldDot x τ)) := by
  let w := oldWeight b g
  let d (τ : Config n) := Real.exp (fieldDot x τ-fieldDot x σ)
  have hj := (convexOn_zpow (𝕜 := ℝ) (-2 : ℤ)).map_sum_le
    (t := Finset.univ) (w := w) (p := d)
    (fun τ _ => (oldWeight_pos b g τ).le) (oldWeight_sum b g)
    (fun τ _ => show 0 < d τ from Real.exp_pos _)
  simp only [smul_eq_mul, zpow_neg, zpow_ofNat] at hj
  have he (τ : Config n) : (d τ ^ 2)⁻¹ = Real.exp (2*(fieldDot x σ-fieldDot x τ)) := by
    dsimp only [d]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  simp_rw [he] at hj
  exact hj

private theorem terminalWeight_sq_div_oldWeight_le {n : ℕ} (β t : ℝ)
    (p : QuantitativePaper.Couplings n × ℝ) (x : Field n) (σ : Config n) :
    terminalWeight (vectorTerminalExponent n β t p x) σ ^ 2 /
        oldWeight (β*Real.sqrt t) p.1 σ ≤
      oldWeight (β*Real.sqrt t) p.1 σ *
        ∑ τ : Config n, oldWeight (β*Real.sqrt t) p.1 τ *
          Real.exp (2*(fieldDot x σ-fieldDot x τ)) := by
  let b := β * Real.sqrt t
  let w := oldWeight b p.1 σ
  let d := ∑ τ : Config n, oldWeight b p.1 τ * Real.exp (fieldDot x τ-fieldDot x σ)
  have hw : 0 < w := oldWeight_pos b p.1 σ
  rw [terminalWeight_oldWeight_ratio]
  change (w/d)^2/w ≤ _
  calc
    _ = w * (d^2)⁻¹ := by
      rw [div_pow, div_eq_mul_inv (w^2), div_eq_mul_inv, pow_two w]
      calc
        _ = (w*w⁻¹) * w * (d^2)⁻¹ := by ring
        _ = _ := by simp [hw.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (weightedFieldJensen b p.1 x σ) hw.le

theorem terminalProb_sq_div_oldWeight_le {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (σ : Config n) (ω : VectorDisorderBrownianSample n) :
    terminalProb μ β t ht σ ω ^ 2 / oldWeight (β*Real.sqrt t) ω.1.1 σ ≤
      oldWeight (β*Real.sqrt t) ω.1.1 σ *
        ∑ τ : Config n, oldWeight (β*Real.sqrt t) ω.1.1 τ *
          Real.exp (2*(fieldDot (vectorMeasureState μ β t ht 1 ω) σ -
            fieldDot (vectorMeasureState μ β t ht 1 ω) τ)) := by
  rw [terminalProb_eq]
  exact terminalWeight_sq_div_oldWeight_le β t ω.1 (vectorMeasureState μ β t ht 1 ω) σ

end
end SKSharp.TwoCopy
