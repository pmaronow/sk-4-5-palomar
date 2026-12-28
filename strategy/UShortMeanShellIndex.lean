module
public import UShortMeanLists

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem short_mean_test_index (D : Trial) {i j : ℕ} {far Cv : ℝ} (hCv : 0 < Cv)
    (hNear : ScalarNearBandOn D i far Cv) (hStart : hardStart D.N ≤ D.ρ)
    (hv : bandValue D.s i ≤ 1) {E : Set Level}
    (hTest : shortMeanTestAt D i far j E) (hE : E.Nonempty) :
    (j:ℝ) ≤ (2*(Cv+1))*ell D.N := by
  have hℓ := ell_ge_one D.positiveSize
  have hr := radius_pos D.positiveSize
  have hA : 1 ≤ D.ρ/hardStart D.N := (one_le_div (sq_pos_of_pos hr)).mpr hStart
  have hB : 0 < nativeNearHeight D := by unfold nativeNearHeight; positivity
  have hRB : radius D.N ≤ nativeNearHeight D := by
    unfold nativeNearHeight
    exact le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  have hlog₂ : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  rcases hTest with rfl | ⟨rfl,_⟩
  · rcases hE with ⟨q,hq⟩
    have hT : varianceMap D q ∈ testedVariationUnion D (scalarNearBand D i far)
        (nativeNearHeight D*(2:ℝ)^j) := hq
    have h := (curvatureTest_height_bounds hCv (mul_pos hB (by positivity)) hNear hT).1
    have hZ : (2:ℝ)^j ≤ Cv/radius D.N := (le_div_iff₀ hr).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hRB (by positivity)).trans
        (h.trans (mul_le_of_le_one_right hCv.le hv)))
    have hLog := (Real.log_le_log_iff (pow_pos (by norm_num) _) (div_pos hCv hr)).mpr hZ
    rw [Real.log_pow,Real.log_div hCv.ne' hr.ne'] at hLog
    have hLogC := Real.log_le_sub_one_of_pos hCv
    have hLogr : Real.log (radius D.N) = 1-ell D.N := by unfold ell; ring
    rw [hLogr] at hLog
    nlinarith only [hLog,hLogC,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.mpr hlog₂),
      mul_nonneg hCv.le (sub_nonneg.mpr hℓ)]
  · simp only [Nat.cast_zero]
    positivity

end
end SKSharp.UpperFlank
