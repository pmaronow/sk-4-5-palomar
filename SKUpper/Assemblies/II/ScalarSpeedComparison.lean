module
public import SKUpper.Statements.II.ScalarSpeedComparison
public import SKUpper.Statements.II.ScalarSpeedComparisonParts

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace SKUpper

theorem scalarSpeedComparison_of_deps :
    ScalarSpeedComparisonSpeedFunctionalChangeStatement → ScalarSpeedComparisonStatement := by
  intro hspeed β hβ
  refine ⟨3 + 2 * β ^ 2, by positivity, ?_⟩
  intro d₁ d₂ hd₁ hd₂ μ ν
  have h₁ : 0 < d₁ := lt_of_lt_of_le (by positivity : 0 < β ^ 2 / 2) hd₁.1
  have h₂ : 0 < d₂ := lt_of_lt_of_le (by positivity : 0 < β ^ 2 / 2) hd₂.1
  have speedPotential {d e : ℝ} (hd : 0 < d) (he : 0 < e)
      (hd' : d ∈ Icc (β ^ 2 / 2) (β ^ 2))
      (he' : e ∈ Icc (β ^ 2 / 2) (β ^ 2)) :
      Paper.parisiPotential (Real.sqrt d) μ (0, 0) -
        Paper.parisiPotential (Real.sqrt e) μ (0, 0) ≤ (5 / 2 : ℝ) * |d - e| := by
    obtain ⟨_, A, hA, hval⟩ :=
      Paper.parisiPotential_control_representation (Real.sqrt d) 0 (Real.sqrt_pos.2 hd).ne' μ
    have hupper :=
      Paper.parisiControlObjective_le_potential (Real.sqrt e) 0 (Real.sqrt_pos.2 he).ne' μ A hA
    have hdiff := le_trans (le_abs_self _) (hspeed β d e hβ hd' he' μ A hA)
    linarith
  have hpot : |Paper.parisiPotential (Real.sqrt d₁) μ (0, 0) -
      Paper.parisiPotential (Real.sqrt d₂) μ (0, 0)| ≤ (5 / 2 : ℝ) * |d₁ - d₂| := by
    rw [abs_le]
    constructor
    · have h := speedPotential h₂ h₁ hd₂ hd₁
      rw [abs_sub_comm d₂ d₁] at h
      linarith
    · exact speedPotential h₁ h₂ hd₁ hd₂
  have hcorr : |∫ t in (0 : ℝ)..1, t * Paper.parisiCDF μ t| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ (1 : ℝ) * |1 - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Paper.parisiCDF_nonneg μ t)]
          have ht'' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht''.1.le, ht''.2⟩
          rw [abs_of_nonneg ht'.1]
          exact (mul_le_mul_of_nonneg_right ht'.2 (Paper.parisiCDF_nonneg μ t)).trans
            (by simpa using Paper.parisiCDF_le_one μ t)
      _ = _ := by norm_num
  have hsame : |Paper.parisiPDEFunctional (Real.sqrt d₁) 0 μ -
      Paper.parisiPDEFunctional (Real.sqrt d₂) 0 μ| ≤ 3 * |d₁ - d₂| := by
    unfold Paper.parisiPDEFunctional Paper.parisiFunctional
    rw [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le]
    have hsplit :
        (Real.log 2 + Paper.parisiPotential (Real.sqrt d₁) μ (0, 0) -
            d₁ / 2 * (∫ t in (0 : ℝ)..1, t * Paper.parisiCDF μ t)) -
          (Real.log 2 + Paper.parisiPotential (Real.sqrt d₂) μ (0, 0) -
            d₂ / 2 * (∫ t in (0 : ℝ)..1, t * Paper.parisiCDF μ t)) =
          (Paper.parisiPotential (Real.sqrt d₁) μ (0, 0) -
            Paper.parisiPotential (Real.sqrt d₂) μ (0, 0)) +
          ((d₂ - d₁) / 2) * (∫ t in (0 : ℝ)..1, t * Paper.parisiCDF μ t) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm d₂ d₁]
    calc
      _ ≤ (5 / 2 : ℝ) * |d₁ - d₂| + (|d₁ - d₂| / 2) * 1 :=
        add_le_add hpot (mul_le_mul_of_nonneg_left hcorr (by positivity))
      _ = _ := by ring
  have hprofile := FRSB.parisiPDEFunctional_measure_sub_le (Real.sqrt d₂) 0 μ ν
  rw [Real.norm_eq_abs, Real.sq_sqrt h₂.le] at hprofile
  have hdist : 0 ≤ Paper.parisiCDFDistance μ ν := by
    unfold Paper.parisiCDFDistance
    exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  calc
    _ ≤ |Paper.parisiPDEFunctional (Real.sqrt d₁) 0 μ -
        Paper.parisiPDEFunctional (Real.sqrt d₂) 0 μ| +
      |Paper.parisiPDEFunctional (Real.sqrt d₂) 0 μ -
        Paper.parisiPDEFunctional (Real.sqrt d₂) 0 ν| := by
          exact abs_sub_le _ _ _
    _ ≤ 3 * |d₁ - d₂| + 2 * d₂ * Paper.parisiCDFDistance μ ν :=
      add_le_add hsame hprofile
    _ ≤ _ := by
      have hd := mul_le_mul_of_nonneg_right hd₂.2 hdist
      nlinarith [mul_nonneg (sq_nonneg β) (abs_nonneg (d₁ - d₂))]

end SKUpper
