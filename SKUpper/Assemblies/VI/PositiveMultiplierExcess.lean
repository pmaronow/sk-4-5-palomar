module
public import SKUpper.Statements.VI.PositiveMultiplierExcess
public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
public import QuantitativeFollowup.ScalarReferenceMultiplier
public import QuantitativeFollowup.ScalarMultiplierContinuity

@[expose] public section
noncomputable section

open Set

namespace SKUpper

theorem positiveMultiplierExcess_of_deps :
    PositiveMultiplierExcessSemiconcavityLimitStatement →
    PositiveMultiplierExcessMultiplierInterpolationStatement →
    PositiveMultiplierExcessStatement := by
  intro hlimit hinterpolate β hβ
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hβ₂ : 0 < β ^ 2 := sq_pos_of_pos hβpos
  have hrefSpeed : β ^ 2 ∈ Icc (β ^ 2 / 2) (β ^ 2) := ⟨by linarith, le_rfl⟩
  let ν := FRSB.parisiMinimizer β 0
  obtain ⟨_, _, _, _, _, href⟩ :=
    QuantitativeFollowup.scalar_reference_multiplier β hβ ν (FRSB.isParisiMinimizer_selected β 0)
  obtain ⟨Cs, hCs, hspeed⟩ := QuantitativeFollowup.scalar_multiplier_continuity β hβpos
  obtain ⟨Cl, hCl, hfixed⟩ := hlimit β hβ
  obtain ⟨Ci, hCi, hprim⟩ := hinterpolate β hβ
  refine ⟨max Cs (Cl * Ci), hCs.trans_le (le_max_left _ _), ?_⟩
  intro d μ hd q
  have hdpos : 0 < d := (half_pos hβ₂).trans_le hd.1
  have hq : (q : ℝ) ∈ Icc (0 : ℝ) 1 := q.property
  have hRef : HexagonPaper.scalarVarianceK (β ^ 2) ν q ≤ 1 := by
    rw [HexagonPaper.scalarVarianceK_eq_GammaPrime (β ^ 2) hβ₂,
      Real.sqrt_sq hβpos.le]
    exact href q hq
  have hSpeed :
      HexagonPaper.scalarVarianceK d μ q - HexagonPaper.scalarVarianceK (β ^ 2) μ q ≤
        Cs * |d - β ^ 2| := by
    have hdist : Paper.parisiCDFDistance μ μ = 0 := by simp [Paper.parisiCDFDistance]
    have h := hspeed μ μ d (β ^ 2) hd hrefSpeed q hq
    rw [← HexagonPaper.scalarVarianceK_eq_GammaPrime d hdpos,
      ← HexagonPaper.scalarVarianceK_eq_GammaPrime (β ^ 2) hβ₂,
      hdist, zero_add, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hE : 0 ≤ scalarExcess β μ ^ (2/5 : ℝ) := Real.rpow_nonneg
    (sub_nonneg.mpr ((by rw [Paper.parisiPDEValue_eq_finiteStep β hβpos.ne' 0]; exact Paper.parisiValue_le_parisiPDEFunctional β hβpos.ne' 0 μ))) _
  have hF : HexagonPaper.scalarVarianceK (β ^ 2) μ q -
      HexagonPaper.scalarVarianceK (β ^ 2) ν q ≤ Cl * Ci * scalarExcess β μ ^ (2/5 : ℝ) := by
    calc
      _ ≤ Cl * (max 0 (scalarCDFPrimitive μ ν q) + scalarCDFPrimitiveL2 μ ν) := hfixed μ ν q
      _ ≤ Cl * (Ci * scalarExcess β μ ^ (2/5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hprim μ q) hCl.le
      _ = _ := (mul_assoc _ _ _).symm
  have hnonneg : 0 ≤ max Cs (Cl * Ci) * (scalarExcess β μ ^ (2/5 : ℝ) + |d - β ^ 2|) :=
    mul_nonneg (hCs.le.trans (le_max_left _ _)) (add_nonneg hE (abs_nonneg _))
  apply max_le hnonneg
  calc
    _ ≤ Cl * Ci * scalarExcess β μ ^ (2/5 : ℝ) + Cs * |d - β ^ 2| := by linarith
    _ ≤ max Cs (Cl * Ci) * scalarExcess β μ ^ (2/5 : ℝ) +
        max Cs (Cl * Ci) * |d - β ^ 2| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hE)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    _ = _ := (mul_add _ _ _).symm

end SKUpper
