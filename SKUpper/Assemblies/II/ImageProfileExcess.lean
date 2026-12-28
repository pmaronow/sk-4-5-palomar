module
public import SKUpper.Statements.II.ImageProfileExcess
public import SKUpper.Statements.II.ScalarSpeedComparison

@[expose] public section
noncomputable section
open Set

namespace SKUpper

theorem imageProfileExcessSpeed_of_deps :
    ScalarSpeedComparisonStatement → ImageProfileExcessSpeedStatement := by
  intro hcomparison β hβ
  obtain ⟨C, hC, h⟩ := hcomparison β hβ
  refine ⟨C * β ^ 2, by positivity, ?_⟩
  intro D hD hN μ
  have hNr : (2 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (D.N : ℝ) := by linarith
  have ht : 0 ≤ D.ρ ∧ D.ρ ≤ 1 := D.timeRange
  have hformula : scalarSpeed D = β ^ 2 * (1 - (1 - D.ρ) / (D.N : ℝ)) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime
    rw [hD]
    field_simp
    ring
  have hratio : 0 ≤ (1 - D.ρ) / (D.N : ℝ) ∧ (1 - D.ρ) / (D.N : ℝ) ≤ 1 / 2 := by
    exact ⟨ div_nonneg (sub_nonneg.mpr ht.2) hNpos.le, (div_le_iff₀ hNpos).2 (by linarith [ht.1])⟩
  have hspeed : scalarSpeed D ∈ Icc (β ^ 2 / 2) (β ^ 2) := by
    rw [hformula]
    exact ⟨by nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hratio.2)],
      by nlinarith [mul_nonneg (sq_nonneg β) hratio.1]⟩
  have hbase : β ^ 2 ∈ Icc (β ^ 2 / 2) (β ^ 2) := ⟨by nlinarith [sq_nonneg β], le_rfl⟩
  have hdist : Paper.parisiCDFDistance μ μ = 0 := by simp [Paper.parisiCDFDistance]
  have hdiff : |scalarSpeed D - β ^ 2| ≤ β ^ 2 / (D.N : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hspeed.2), hformula]
    have heq : -(β ^ 2 * (1 - (1 - D.ρ) / (D.N : ℝ)) - β ^ 2) =
        β ^ 2 * ((1 - D.ρ) / (D.N : ℝ)) := by ring
    rw [heq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg β) ht.1]) hNpos.le
  have hc := h (scalarSpeed D) (β ^ 2) hspeed hbase μ μ
  rw [hdist, add_zero] at hc
  exact hc.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hdiff hC.le)

theorem imageProfileExcess_of_deps :
    ScalarSpeedComparisonStatement → ImageProfileExcessPositionalStatement →
    ImageProfileExcessTrialBudgetStatement → ImageProfileExcessStatement := by
  intro hspeed hposition hbudget
  exact ⟨hposition, imageProfileExcessSpeed_of_deps hspeed, hbudget⟩

end SKUpper
