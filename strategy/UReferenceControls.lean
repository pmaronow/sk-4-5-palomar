module
public import UWindowTrial
import all UFineCDF
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale
open private scalarPrimitiveForUpper from UFineCDF

set_option maxHeartbeats 1500000 in
theorem trial_controls_with_reference_top {β : ℝ} (hβ : 1 < β) :
    ∃ top C Cw Q E : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 1 ≤ Cw ∧ 1 ≤ Q ∧ 0 < E ∧
      (∀ z ∈ Icc top 1, Paper.parisiCDF (scalarReference β) z = 1) ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ ∧ Δ ≤ Q*(root n)^40 ∧
        scalarReferencePrimitiveEnergy β D.profile.val ≤ E*((root n)^40)^5 := by
  obtain ⟨top,Cw₁,C₁,hTop,hCw₁,hC₁,hRef,hInc⟩ := trialCenterInteriorCDF_with_reference_top hβ
  obtain ⟨_,C₀,Cw₀,Q₀,_,hC₀,hCw₀,hQ₀,hOld⟩ := trial_controls hβ
  obtain ⟨E₁,hE₁,getPrim⟩ := scalarPrimitiveForUpper β hβ
  obtain ⟨E₂,hE₂,getExcess⟩ := trialCenterBothExcesses hβ
  let C := max C₀ C₁
  let Cw := max Cw₀ Cw₁
  let Q := (Cw/Cw₀)*Q₀
  let E := E₁*E₂*Q^5
  have hC : 1 ≤ C := hC₀.trans (le_max_left _ _)
  have hCw : 1 ≤ Cw := hCw₀.trans (le_max_left _ _)
  have hCw₀p := zero_lt_one.trans_le hCw₀
  have hDiv : 1 ≤ Cw/Cw₀ := (one_le_div hCw₀p).2 (le_max_left _ _)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hDiv hQ₀
  have hE : 0 < E := by unfold E; positivity
  refine ⟨top,C,Cw,Q,E,hTop,hC,hCw,hQ,hE,hRef,?_⟩
  filter_upwards [hOld,eventually_ge_atTop 2] with n hOld' hn
  intro ρ hρ ht O hO hOrd μ hPen D Δ
  obtain ⟨F,hWidth⟩ := hOld' ρ hρ ht O hO hOrd μ hPen
  have hW : 0 ≤ pressureWidth D := by
    unfold pressureWidth
    have hρD : 0 < D.ρ := hPen.1
    have hp : 0 ≤ pressureBudget D.N := pow_nonneg (radius_pos D.positiveSize).le _
    have hd := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)
    exact Real.rpow_nonneg (add_nonneg (div_nonneg hp hρD.le) hd) _
  have hD₀ : Cw₀*pressureWidth D ≤ Δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hW
  have hD₁ : Cw₁*pressureWidth D ≤ Δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hW
  have hΔ : 0 ≤ Δ := mul_nonneg (zero_le_one.trans hCw) hW
  have hInc' := hInc n hn ρ hρ ht O hO hOrd μ hPen
  have hControl : CDFControls D top C Δ := by
    refine ⟨hTop,hC,hΔ,?_ ,?_⟩
    · intro x hx
      exact (F.growth x hx).trans (mul_le_mul (le_max_left _ _) (add_le_add_right hD₀ _)
        (add_nonneg (Paper.parisiCDF_nonneg _ _) F.width_nonneg) (zero_le_one.trans hC))
    · intro x y hx hxy hy
      have hy' : y+2*(Cw₁*pressureWidth D) ≤ top := by linarith only [hy,hD₁]
      have h := hInc' x y hx hxy hy' D.profile.val (Or.inl rfl)
      exact h.trans (mul_le_mul (le_max_right _ _) (add_le_add_right hD₁ _)
        (add_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (zero_le_one.trans hCw₁) hW))
        (zero_le_one.trans hC))
  have hDprice : Δ ≤ Q*(root n)^40 := by
    calc
      Δ = (Cw/Cw₀)*(Cw₀*pressureWidth D) := by unfold Δ; field_simp
      _ ≤ (Cw/Cw₀)*(Q₀*(root n)^40) :=
        mul_le_mul_of_nonneg_left hWidth (zero_le_one.trans hDiv)
      _ = _ := by unfold Q; ring
  have hExc := (getExcess n hn ρ hρ ht O hO hOrd μ hPen).1
  have hWprice : pressureWidth D ≤ Q*(root n)^40 :=
    (le_mul_of_one_le_left hW hCw).trans hDprice
  have hEq : (pressureWidth D)^5 = pressureBudget n/ρ+defect D := by
    have he : 0 ≤ pressureBudget D.N/D.ρ+defect D := by
      have hp : 0 ≤ pressureBudget D.N := pow_nonneg (radius_pos D.positiveSize).le _
      have hd := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
        (oldTime D) (oldTimeBound D)
      exact add_nonneg (div_nonneg hp hPen.1.le) hd
    unfold pressureWidth
    rw [← Real.rpow_natCast,← Real.rpow_mul he,show (1/5:ℝ)*(5:ℕ) = 1 by norm_num,
      Real.rpow_one,show D.N = n from hO.1,show D.ρ = ρ from hO.2.2.1]
  have hEP := (getPrim D.profile.val).trans (mul_le_mul_of_nonneg_left hExc hE₁.le)
  rw [← hEq] at hEP
  rw [← mul_assoc] at hEP
  refine ⟨hControl,hDprice,hEP.trans ?_⟩
  change E₁*E₂*(pressureWidth D)^5 ≤ E*((root n)^40)^5
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hWprice 5) (mul_nonneg hE₁.le hE₂.le)).trans_eq ?_
  change E₁*E₂*(Q*(root n)^40)^5 = E₁*E₂*Q^5*((root n)^40)^5
  rw [mul_pow]
  ring

end
end SKSharp.UpperFlank
