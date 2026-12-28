module
public import UEarlyLongRows
public import USummableAssembly

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale

theorem logSize_le_five_ell {n : ℕ} (hn : 0 < n) :
    logSize n ≤ 5*ell n := by
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold logSize ell
  rw [show radius n = (n:ℝ)^(-(1/5:ℝ)) from rfl,Real.log_rpow hn₀]
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)+n)
    (by linarith : 2+(n:ℝ) ≤ 3*n)
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hn₀.ne'] at hlog
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))
  linarith only [hlog,hlog3]

theorem early_time_split_logs {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, logSize n^B ≤ (ell n)^⌈2*B⌉₊ := by
  filter_upwards [eventually_gt_atTop (0:ℕ),ell_tendsto.eventually_ge_atTop 5] with n hn hLarge
  have hℓ := ell_ge_one hn
  have hℓ₀ := zero_le_one.trans hℓ
  have hn' : logSize n ≤ (ell n)^2 :=
    (logSize_le_five_ell hn).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hLarge hℓ₀)
  calc
    _ ≤ ((ell n)^2)^B := Real.rpow_le_rpow (zero_le_one.trans (upperLogSize_ge_one _)) hn' hB
    _ = (ell n)^(2*B) := by
      rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hℓ₀]; norm_num
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hℓ (Nat.le_ceil _)

def EarlyShortHighNearVariance (β far : ℝ) (B : ℕ) : Prop :=
  ∃ L C : ℝ, 1 ≤ L ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ,
    hardStart n ≤ ρ → ρ < scheduledTilt n → L < ρ/hardStart n →
    ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)) → ρ/hardStart n ≤ (ell n)^B →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      ρ*integratedVariance D ((freeMeasure D).restrict (highNearLevels D A far)) ≤
        C*(pressureBudget n*A^(-(1/10000:ℝ)))+ρ*defect D/4

set_option maxHeartbeats 1600000 in
theorem early_high_near_of_regimes {β far B : ℝ} (hB : 0 ≤ B)
    (hLong : EarlyLongHighNearVariance β far B)
    (hShort : EarlyShortHighNearVariance β far ⌈2*B⌉₊) : EarlyHighNearVariance β far := by
  obtain ⟨Cl,hCl,long⟩ := hLong
  obtain ⟨L,Cs,hL,hCs,short⟩ := hShort
  let C := Cl+Cs
  have hC : 0 < C := by unfold C; positivity
  refine ⟨L,C,hL,hC,?_⟩
  filter_upwards [long,short,early_time_split_logs hB,eventually_gt_atTop (0:ℕ)] with n hLong hShort hLog hn
  intro ρ hρ ht hLarge hSpan O hO ho μ hp D A
  have hP : 0 ≤ pressureBudget n*A^(-(1/10000:ℝ)) := by
    have hA : 0 < A := div_pos ((sq_pos_of_pos (radius_pos hn)).trans_le hρ) (sq_pos_of_pos (radius_pos hn))
    exact mul_nonneg (pow_nonneg (radius_pos hn).le _) (Real.rpow_nonneg hA.le _)
  by_cases h : logSize n^B ≤ A
  · have hV := hLong ρ hρ ht h hSpan O hO ho μ hp
    have hd : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg
      D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
    have hρ₀ : 0 ≤ ρ := (sq_nonneg (radius n)).trans hρ
    calc
      _ ≤ Cl*pressureBudget n*A^(-(1/10000:ℝ)) := hV
      _ = Cl*(pressureBudget n*A^(-(1/10000:ℝ))) := by ring
      _ ≤ C*(pressureBudget n*A^(-(1/10000:ℝ))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCs.le) hP
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hShortA : A ≤ (ell n)^⌈2*B⌉₊ := (lt_of_not_ge h).le.trans hLog
    have hV := hShort ρ hρ ht hLarge hSpan hShortA O hO ho μ hp
    exact hV.trans (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCl.le) hP) le_rfl)

end
end SKSharp.UpperFlank
