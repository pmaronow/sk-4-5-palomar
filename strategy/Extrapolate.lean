module
public import GridLimit
public import QuantitativePaper.ZeroTemperatureProfileLaw

@[expose] public section

open MeasureTheory Set SKUpper FourPapersCommon QuantitativePaper
namespace SKSharp
noncomputable section

theorem realize {F : ℝ → ℝ} (hm : Measurable F)
    (h : MonotoneOn F (Icc (0:ℝ) 1)) (hl : 0 ≤ F 0) (hu : F 1 = 1)
    (hr : ∀ x : ℝ, ContinuousWithinAt F (Ici x) x) :
    ∃ μ : Paper.ParisiMeasure, ∀ x ∈ Icc (0:ℝ) 1, Paper.parisiCDF μ x = F x := by
  let γ : ZeroTemperatureProfile 0 := {
    toFun := F
    measurable := hm
    monotoneOn := h.mono Ico_subset_Icc_self
    lower := fun x hx => hl.trans (h (left_mem_Icc.mpr zero_le_one)
      (Ico_subset_Icc_self hx) hx.1)
    rightContinuous := fun x _ => hr x
    intervalIntegrable := MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  }
  have hb (x) (hx : x ∈ Ico (0:ℝ) 1) : γ x ≤ 1 :=
    (h (Ico_subset_Icc_self hx) (right_mem_Icc.mpr zero_le_one) hx.2.le).trans_eq hu
  refine ⟨γ.parisiMeasure le_rfl 1 zero_lt_one hb, ?_⟩
  intro x hx
  obtain he | he := hx.2.eq_or_lt
  · rw [he,hu,Paper.parisiCDF_eq_one_of_one_le _ le_rfl]
  · rw [γ.parisiMeasure_cdf le_rfl 1 zero_lt_one hb x ⟨hx.1,he⟩, div_one]

private theorem ordered {x y u v K : ℝ} (h : x ≤ y)
    (hr : 2*(v-u) ≤ 3*(y-x)) (hs : |K*(x-u)| ≤ 1/2) (ht : |K*(y-v)| ≤ 1/2) :
    2*x-u+K*(x-u)^2 ≤ 2*y-v+K*(y-v)^2 := by
  let k := 1 + K*(x-u) + K*(y-v)
  have h₀ : 0 ≤ k := by unfold k; linarith [(abs_le.mp hs).1,(abs_le.mp ht).1]
  have h₂ : k ≤ 2 := by unfold k; linarith [(abs_le.mp hs).2,(abs_le.mp ht).2]
  have h₁ := mul_le_mul_of_nonneg_left hr h₀
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr h)
  unfold k at h₁ h₃
  linarith only [h₁,h₃]

theorem extrapolate {s K : ℝ} (p m : Profile s)
    (h0 : Paper.parisiCDF p.val 0 = Paper.parisiCDF m.val 0)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, Paper.parisiCDF p.val x ≠ Paper.parisiCDF m.val x →
      2 ≤ K * Paper.parisiCDF m.val x ∧ |K*(Paper.parisiCDF p.val x - Paper.parisiCDF m.val x)| ≤ 1/2)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      2*(Paper.parisiCDF m.val y - Paper.parisiCDF m.val x) ≤
        3*(Paper.parisiCDF p.val y - Paper.parisiCDF p.val x)) :
    Extrapolate p m K := by
  have hs (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      |K*(Paper.parisiCDF p.val x - Paper.parisiCDF m.val x)| ≤ 1/2 := by
    by_cases he : Paper.parisiCDF p.val x = Paper.parisiCDF m.val x
    · simp [he]
    exact (hi x hx he).2
  refine ⟨fun x hx he => ⟨(hi x hx he).1, (le_abs_self _).trans
    ((hs x hx).trans (by norm_num))⟩, ?_⟩
  apply realize
  · have hp := Paper.parisiCDF_measurable p.val
    have hm := Paper.parisiCDF_measurable m.val
    exact ((hp.const_mul _).sub hm).add (((hp.sub hm).pow_const (2:ℕ)).const_mul K)
  · intro x hx y hy hxy
    exact ordered (Paper.parisiCDF_monotone p.val hxy) (hr x hx y hy hxy) (hs x hx) (hs y hy)
  · rw [h0]
    linarith [Paper.parisiCDF_nonneg m.val 0]
  · rw [Paper.parisiCDF_eq_one_of_one_le _ le_rfl,Paper.parisiCDF_eq_one_of_one_le _ le_rfl]
    ring
  · intro x
    have hp := parisiCDF_right_continuous p.val x
    have hm := parisiCDF_right_continuous m.val x
    exact ((hp.const_mul _).sub hm).add (((hp.sub hm).pow 2).const_mul K)

end
end SKSharp
