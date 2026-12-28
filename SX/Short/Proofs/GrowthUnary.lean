module
public import SX.Short.Statements.GrowthThermal
public import EnergyThermalUpperUnary

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open UpperFlank BudgetScale Heat Heat.Spine Heat.Sites Energy Moving

private lemma two_pow_le_price (m k : ℕ) : (2:ℝ)^k ≤ SKSharp.Sides.price m k := by
  unfold SKSharp.Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (m+1)^2 := Nat.mul_le_mul_left k (Nat.one_le_pow _ _ (Nat.succ_pos m))

private lemma eventually_two_pow_ge (K : ℝ) : ∀ᶠ k : ℕ in atTop, K ≤ (2:ℝ)^k :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop K

public theorem GrowthUnary : SKSharp.GrowthUnaryStatement := by
  unfold SKSharp.GrowthUnaryStatement SKSharp.GrowthNext
  intro p j
  obtain ⟨K, -, hEv⟩ := SKSharp.Energy.actualUpperUnaryThermal (X := p.T) p.hβ p.B
  filter_upwards [eventually_two_pow_ge K] with k hk
  filter_upwards [hEv] with N hN
  intro R hR
  obtain ⟨⟨hS, hRk⟩, -⟩ := hR
  obtain ⟨-, hDN, -, hDρ, -, -, -, -, -, -, -, hMpos, -, -, -, -, -, -, -⟩ := hS
  obtain ⟨-, -, -, -, hζF, hPin, -, -, hmark⟩ := hRk
  have hAeq : R.A = R.ρ / hardStart N := by
    show R.D.ρ / hardStart R.D.N = R.ρ / hardStart N
    rw [hDρ, hDN]
  have hAmax := R.short
  rw [hDρ, hDN] at hAmax
  have hvR := R.high
  rw [hDρ, hDN] at hvR
  intro a ha
  dsimp only
  obtain ⟨hmeas, hle⟩ := hmark a ha
  have hpin : ∀ᵐ z ∂ R.χ, R.v ≤ cdf R.D (R.mark a z) := by
    refine ae_of_ae_map (μ := R.χ) hmeas.aemeasurable
      (p := fun y : Level => R.v ≤ cdf R.D y) ?_
    filter_upwards [ae_mono hle hPin] with y hy
    exact hy.2.2
  have hmap : R.χ.map (R.mark a) ≤ ENNReal.ofReal 1 • freeMeasure R.D := by
    rw [ENNReal.ofReal_one, one_smul]
    exact hle.trans hζF
  obtain ⟨hJ, hV⟩ := hN R.ρ R.hρ R.half R.O R.node R.ordinary R.μ R.pen hAmax R.v hvR
    hmeas zero_le_one hmap hpin
  have hb : (1:ℝ) * K * (R.ρ / hardStart N)^4 / R.M ≤
      R.price k * (R.ρ / hardStart N)^4 / R.M := by
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (hk.trans (two_pow_le_price R.m k)) (by positivity)
  rw [hAeq]
  exact ⟨SKSharp.Moving.Majorant.enlarge hJ hb, SKSharp.Moving.Majorant.enlarge hV hb⟩

end SKSharp.Short.Proofs
