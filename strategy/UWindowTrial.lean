module
public import UWindowPrices
public import UFineCDF

@[expose] public section

open Set MeasureTheory SKUpper Filter QuantitativeFollowup QuantitativePaper
open scoped Topology

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem scheduledTilt_root {n : ℕ} (hn : 0 < n) : scheduledTilt n = (root n)^80 := by
  unfold scheduledTilt root
  rw [← Real.rpow_mul_natCast (radius_pos hn).le]
  unfold radius
  rw [← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

set_option maxHeartbeats 1100000 in
theorem trial_controls {β : ℝ} (hβ : 1 < β) :
    ∃ top C Cw Q : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 1 ≤ Cw ∧ 1 ≤ Q ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ ∧ Δ ≤ Q*(root n)^40 := by
  obtain ⟨top,C₁,L,hTop,hC₁,hL,hInc⟩ := trialCenterInteriorCDF hβ
  obtain ⟨C₂,H,hC₂,hH,hGrow⟩ := trialCenterCDFEnvelope hβ
  obtain ⟨B,hB,hWidth⟩ := pressureWidth_sq_over_floor hβ
  let C := max L H
  let Cw := max C₁ C₂
  let Q := max 1 (Cw*Real.sqrt (B/β))
  have hC : 1 ≤ C := hL.trans (le_max_left _ _)
  have hCw : 1 ≤ Cw := hC₁.trans (le_max_left _ _)
  have β₀ := zero_lt_one.trans hβ
  refine ⟨top,C,Cw,Q,hTop,hC,hCw,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hWidth] with n hn hnWidth
  intro ρ hρ hρ' O hO hOrd μ hPen
  let D := atProfile O μ
  let Δ := Cw*pressureWidth D
  have hn₀ : 0 < n := by omega
  have hW : 0 ≤ pressureWidth D := by
    have hp : 0 ≤ pressureBudget D.N := pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
    have hd : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize
      D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
    exact Real.rpow_nonneg (add_nonneg (div_nonneg hp hPen.1.le) hd) _
  have hΔ : 0 ≤ Δ := mul_nonneg (zero_le_one.trans hCw) hW
  have hΔ₁ : C₁*pressureWidth D ≤ Δ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hW
  have hΔ₂ : C₂*pressureWidth D ≤ Δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hW
  have hin := hInc n hn ρ hρ hρ' O hO hOrd μ hPen
  have hg := (hGrow n hn ρ hρ hρ' O hO hOrd μ hPen).2.1
  have hEnvelope : ∀ x ∈ Icc (0:ℝ) 1, x ≤ C*(cdf D x+Δ) := by
    intro x hx
    have hh := (hg x hx).2
    exact hh.trans (mul_le_mul (le_max_right _ _) (add_le_add_right hΔ₂ _)
      (add_nonneg (Paper.parisiCDF_nonneg _ _) (mul_nonneg (zero_le_one.trans hC₂) hW))
      (zero_le_one.trans hC))
  have hIncrement : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y+2*Δ ≤ top →
      cdf D y-cdf D x ≤ C*(y-x+Δ) := by
    intro x y hx hxy hy
    have hy' : y+2*(C₁*pressureWidth D) ≤ top := by linarith only [hy,hΔ₁]
    have hs := hin x y hx hxy hy' D.profile.val (by left; rfl)
    exact hs.trans (mul_le_mul (le_max_left _ _) (add_le_add_right hΔ₁ _)
      (add_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (zero_le_one.trans hC₁) hW))
      (zero_le_one.trans hC))
  refine ⟨⟨hTop,hC,hΔ,hEnvelope,hIncrement⟩,?_⟩
  have hWt := hnWidth ρ hρ (hρ'.trans_lt (by norm_num)) O hO hOrd μ hPen
  have hWt' : (pressureWidth D)^2 ≤ B*((root n)^80/β) := by
    have h := (div_le_iff₀ D.floorRange.1).mp hWt
    have hs : D.s = (root n)^80/β := by
      change O.s = _
      rw [hO.2.2.2,scheduledFloor,scheduledTilt_root hn₀]
    rwa [hs] at h
  have hQ' : pressureWidth D ≤ Real.sqrt (B/β)*(root n)^40 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity [root_pos hn₀])
    rw [mul_pow,Real.sq_sqrt (div_nonneg hB.le β₀.le),← pow_mul]
    exact hWt'.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hQ' (zero_le_one.trans hCw)).trans
    ((le_of_eq (by ring : Cw*(Real.sqrt (B/β)*(root n)^40) =
      (Cw*Real.sqrt (B/β))*(root n)^40)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (root_pos hn₀).le _)))

end
end SKSharp.UpperFlank
