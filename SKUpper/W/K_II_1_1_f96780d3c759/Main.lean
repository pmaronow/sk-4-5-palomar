module
public import SKUpper.Statements.II.ScalarSpeedComparisonParts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper.W.K_II_1_1_f96780d3c759

lemma logcosh_abs_sub_le (x y : ℝ) :
    |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x - y| := by
  have h := Paper.logCosh_lipschitz.dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h

lemma abs_sub_sqrt_le (s₁ s₂ : ℝ) (hs₁ : 7 / 10 ≤ s₁) (hs₂ : 7 / 10 ≤ s₂) :
    |s₁ - s₂| ≤ 5 / 7 * |s₁ ^ 2 - s₂ ^ 2| := by
  have hsum : 7 / 5 ≤ s₁ + s₂ := by linarith
  have hfac : |s₁ ^ 2 - s₂ ^ 2| = |s₁ - s₂| * (s₁ + s₂) := by
    rw [show s₁ ^ 2 - s₂ ^ 2 = (s₁ - s₂) * (s₁ + s₂) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ s₁ + s₂)]
  have hmul : |s₁ - s₂| * (7 / 5) ≤ |s₁ - s₂| * (s₁ + s₂) :=
    mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  rw [hfac]
  linarith

lemma payoff_pointwise_bound (s₁ s₂ B δ κ : ℝ) (hs₁ : 7 / 10 ≤ s₁) (hs₂ : 7 / 10 ≤ s₂)
    (hδ : |δ| ≤ 1) (hκ : |κ| ≤ 1 / 2) :
    |(Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) - s₁ ^ 2 * κ) -
        (Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ)) - s₂ ^ 2 * κ)| ≤
      |s₁ ^ 2 - s₂ ^ 2| * (5 / 7 * |B| + 3 / 2) := by
  have hQ : 0 ≤ |s₁ ^ 2 - s₂ ^ 2| := abs_nonneg _
  have hL := logcosh_abs_sub_le (s₁ * B + s₁ ^ 2 * δ) (s₂ * B + s₂ ^ 2 * δ)
  have hxy : |(s₁ * B + s₁ ^ 2 * δ) - (s₂ * B + s₂ ^ 2 * δ)| ≤
      |s₁ - s₂| * |B| + |s₁ ^ 2 - s₂ ^ 2| * |δ| := by
    rw [show (s₁ * B + s₁ ^ 2 * δ) - (s₂ * B + s₂ ^ 2 * δ) =
        (s₁ - s₂) * B + (s₁ ^ 2 - s₂ ^ 2) * δ by ring]
    calc |(s₁ - s₂) * B + (s₁ ^ 2 - s₂ ^ 2) * δ|
        ≤ |(s₁ - s₂) * B| + |(s₁ ^ 2 - s₂ ^ 2) * δ| := abs_add_le _ _
      _ = |s₁ - s₂| * |B| + |s₁ ^ 2 - s₂ ^ 2| * |δ| := by rw [abs_mul, abs_mul]
  have hsd := abs_sub_sqrt_le s₁ s₂ hs₁ hs₂
  have h1 : |s₁ - s₂| * |B| ≤ 5 / 7 * |s₁ ^ 2 - s₂ ^ 2| * |B| :=
    mul_le_mul_of_nonneg_right hsd (abs_nonneg _)
  have h2 : |s₁ ^ 2 - s₂ ^ 2| * |δ| ≤ |s₁ ^ 2 - s₂ ^ 2| :=
    mul_le_of_le_one_right hQ hδ
  have h3 : |s₁ ^ 2 - s₂ ^ 2| * |κ| ≤ |s₁ ^ 2 - s₂ ^ 2| * (1 / 2) :=
    mul_le_mul_of_nonneg_left hκ hQ
  have hsplit : |(Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) - s₁ ^ 2 * κ) -
        (Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ)) - s₂ ^ 2 * κ)| ≤
      |Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) - Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ))| +
        |s₁ ^ 2 - s₂ ^ 2| * |κ| := by
    have h := abs_add_le (Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) -
        Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ))) (-((s₁ ^ 2 - s₂ ^ 2) * κ))
    rw [abs_neg, abs_mul] at h
    have eq : (Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) - s₁ ^ 2 * κ) -
        (Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ)) - s₂ ^ 2 * κ) =
        (Real.log (Real.cosh (s₁ * B + s₁ ^ 2 * δ)) -
          Real.log (Real.cosh (s₂ * B + s₂ ^ 2 * δ))) + -((s₁ ^ 2 - s₂ ^ 2) * κ) := by
      ring
    rw [eq]
    exact h
  linarith [hsplit, hL, hxy, h1, h2, h3]

lemma drift_scale {Ω : Type*} (b : ℝ) (μ : Paper.ParisiMeasure) (A : ℝ → Ω → ℝ) (ω : Ω) :
    Paper.parisiControlDrift b μ A ω = b ^ 2 * Paper.parisiControlDrift 1 μ A ω := by
  unfold Paper.parisiControlDrift
  ring

lemma cost_scale {Ω : Type*} (b : ℝ) (μ : Paper.ParisiMeasure) (A : ℝ → Ω → ℝ) (ω : Ω) :
    Paper.parisiControlCost b μ A ω = b ^ 2 * Paper.parisiControlCost 1 μ A ω := by
  unfold Paper.parisiControlCost
  ring

lemma payoff_eq {Ω : Type*} [MeasurableSpace Ω] (b : ℝ) (B : Ω → ℝ) (A : ℝ → Ω → ℝ)
    (μ : Paper.ParisiMeasure) (ω : Ω) :
    Paper.parisiControlPayoff b 0 B A μ ω =
      Real.log (Real.cosh (b * B ω + b ^ 2 * Paper.parisiControlDrift 1 μ A ω)) -
        b ^ 2 * Paper.parisiControlCost 1 μ A ω := by
  unfold Paper.parisiControlPayoff
  rw [drift_scale b μ A ω, cost_scale b μ A ω, zero_add]

public theorem main : SKUpper.ScalarSpeedComparisonSpeedFunctionalChangeStatement := by
  intro β d₁ d₂ hβ hd₁ hd₂ μ A hA
  have hβsq : 1 < β ^ 2 := by nlinarith
  have hd₁pos : 1 / 2 < d₁ := by linarith [hd₁.1]
  have hd₂pos : 1 / 2 < d₂ := by linarith [hd₂.1]
  have hd₁nn : 0 ≤ d₁ := by linarith
  have hd₂nn : 0 ≤ d₂ := by linarith
  have hs₁ : 7 / 10 ≤ Real.sqrt d₁ := by
    nlinarith [Real.sq_sqrt hd₁nn, Real.sqrt_nonneg d₁]
  have hs₂ : 7 / 10 ≤ Real.sqrt d₂ := by
    nlinarith [Real.sq_sqrt hd₂nn, Real.sqrt_nonneg d₂]
  have hsq₁ : Real.sqrt d₁ ^ 2 - Real.sqrt d₂ ^ 2 = d₁ - d₂ := by
    rw [Real.sq_sqrt hd₁nn, Real.sq_sqrt hd₂nn]
  have hQ : |Real.sqrt d₁ ^ 2 - Real.sqrt d₂ ^ 2| = |d₁ - d₂| := by
    rw [hsq₁]
  have hδ : ∀ ω, |Paper.parisiControlDrift 1 μ A ω| ≤ 1 := fun ω => by
    have h := Paper.parisiControlDrift_norm_le (1 : ℝ) μ A hA.bounded ω
    rw [Real.norm_eq_abs, one_pow] at h
    exact h
  have hκ : ∀ ω, |Paper.parisiControlCost 1 μ A ω| ≤ 1 / 2 := fun ω => by
    have h := Paper.parisiControlCost_norm_le (1 : ℝ) μ A hA.bounded ω
    rw [Real.norm_eq_abs, one_pow] at h
    exact h
  have hLaw := Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval (1 : ℝ≥0)
  have hBmem : MemLp (Paper.canonicalBrownian 1) 2 Paper.canonicalBrownianMeasure :=
    hLaw.memLp (memLp_id_gaussianReal 2)
  have hBi : Integrable (Paper.canonicalBrownian 1) Paper.canonicalBrownianMeasure :=
    Paper.integrable_hjb_canonicalBrownian_one
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h1 := variance_eq_sub
      (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2 :
        MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1))
    simp [integral_id_gaussianReal, Pi.pow_apply] at h1
    linarith
  have hsq : ∫ ω, Paper.canonicalBrownian 1 ω ^ 2 ∂Paper.canonicalBrownianMeasure = 1 := by
    have hcomp := hLaw.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) _)
    calc _ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := hcomp
      _ = 1 := hvar
  have hBabs : ∫ ω, |Paper.canonicalBrownian 1 ω| ∂Paper.canonicalBrownianMeasure ≤ 1 := by
    have hpt : ∀ ω, |Paper.canonicalBrownian 1 ω| ≤
        (Paper.canonicalBrownian 1 ω ^ 2 + 1) / 2 := fun ω => by
      nlinarith [sq_abs (Paper.canonicalBrownian 1 ω), abs_nonneg (Paper.canonicalBrownian 1 ω),
        sq_nonneg (|Paper.canonicalBrownian 1 ω| - 1)]
    have hint : Integrable (fun ω => (Paper.canonicalBrownian 1 ω ^ 2 + 1) / 2)
        Paper.canonicalBrownianMeasure :=
      ((hBmem.integrable_sq).add (integrable_const 1)).div_const 2
    calc ∫ ω, |Paper.canonicalBrownian 1 ω| ∂Paper.canonicalBrownianMeasure
        ≤ ∫ ω, (Paper.canonicalBrownian 1 ω ^ 2 + 1) / 2 ∂Paper.canonicalBrownianMeasure :=
          integral_mono hBi.abs hint (fun ω => hpt ω)
      _ = 1 := by
          rw [integral_div, integral_add hBmem.integrable_sq (integrable_const 1), hsq]
          norm_num
  have hpay_int : ∀ b : ℝ, Integrable
      (Paper.parisiControlPayoff b 0 (Paper.canonicalBrownian 1) A μ)
      Paper.canonicalBrownianMeasure :=
    fun b => Paper.integrable_parisiControlPayoff Paper.canonicalBrownianMeasure b 0
      (Paper.canonicalBrownian 1) (Paper.measurable_canonicalBrownian 1) hBi A
      hA.measurable hA.bounded μ
  have hpt : ∀ ω,
      |Paper.parisiControlPayoff (Real.sqrt d₁) 0 (Paper.canonicalBrownian 1) A μ ω -
        Paper.parisiControlPayoff (Real.sqrt d₂) 0 (Paper.canonicalBrownian 1) A μ ω| ≤
      |d₁ - d₂| * (5 / 7 * |Paper.canonicalBrownian 1 ω| + 3 / 2) := by
    intro ω
    rw [payoff_eq, payoff_eq, ← hQ]
    exact payoff_pointwise_bound (Real.sqrt d₁) (Real.sqrt d₂) (Paper.canonicalBrownian 1 ω)
      _ _ hs₁ hs₂ (hδ ω) (hκ ω)
  have hmajInt : Integrable
      (fun ω => |d₁ - d₂| * (5 / 7 * |Paper.canonicalBrownian 1 ω| + 3 / 2))
      Paper.canonicalBrownianMeasure :=
    ((hBi.abs.const_mul (5 / 7)).add (integrable_const _)).const_mul _
  have hmain : ‖∫ ω, (Paper.parisiControlPayoff (Real.sqrt d₁) 0 (Paper.canonicalBrownian 1) A μ ω -
        Paper.parisiControlPayoff (Real.sqrt d₂) 0 (Paper.canonicalBrownian 1) A μ ω)
        ∂Paper.canonicalBrownianMeasure‖ ≤
      ∫ ω, |d₁ - d₂| * (5 / 7 * |Paper.canonicalBrownian 1 ω| + 3 / 2)
        ∂Paper.canonicalBrownianMeasure :=
    norm_integral_le_of_norm_le hmajInt
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpt ω)
  have hint_g : ∫ ω, |d₁ - d₂| * (5 / 7 * |Paper.canonicalBrownian 1 ω| + 3 / 2)
      ∂Paper.canonicalBrownianMeasure =
      |d₁ - d₂| * (5 / 7 * ∫ ω, |Paper.canonicalBrownian 1 ω| ∂Paper.canonicalBrownianMeasure
        + 3 / 2) := by
    rw [integral_const_mul, integral_add (hBi.abs.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]
    simp
  have hK : 0 ≤ |d₁ - d₂| := abs_nonneg _
  have hbnd : |d₁ - d₂| * (5 / 7 * ∫ ω, |Paper.canonicalBrownian 1 ω| ∂Paper.canonicalBrownianMeasure
      + 3 / 2) ≤ 5 / 2 * |d₁ - d₂| := by
    have hm := mul_le_mul_of_nonneg_left hBabs hK
    have key : |d₁ - d₂| * (5 / 7 * ∫ ω, |Paper.canonicalBrownian 1 ω| ∂Paper.canonicalBrownianMeasure
        + 3 / 2) = 5 / 7 * (|d₁ - d₂| * ∫ ω, |Paper.canonicalBrownian 1 ω|
          ∂Paper.canonicalBrownianMeasure) + 3 / 2 * |d₁ - d₂| := by
      ring
    rw [key]
    linarith
  rw [Real.norm_eq_abs, hint_g] at hmain
  unfold Paper.parisiControlObjective
  rw [← integral_sub (hpay_int (Real.sqrt d₁)) (hpay_int (Real.sqrt d₂))]
  linarith [hmain, hbnd]

end SKUpper.W.K_II_1_1_f96780d3c759
