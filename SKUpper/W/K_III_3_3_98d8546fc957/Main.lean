module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.ActiveRowCorners
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.IntegratedFourth
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.III.PositiveTaylorPriceParts

@[expose] public section
noncomputable section

namespace SKUpper

private lemma logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg (by linarith)
  linarith

private lemma logSize_pos (N : ℕ) : 0 < logSize N := by
  exact lt_of_lt_of_le (by norm_num) (logSize_ge_one N)

private lemma comparisonWidth_rescale (D : Trial) (trial : TrialClass)
    (w c : ℝ) (hc : 0 < c) :
    comparisonWidth D trial w w =
      (w / c * logSize D.N ^ (w - c)) * comparisonWidth D trial c c := by
  have hx : 0 < logSize D.N := logSize_pos D.N
  unfold comparisonWidth
  rw [Real.rpow_sub hx w c]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hx c).ne']

public theorem positiveTaylorPriceActualTrialWitness_of_deps :
    RawPositiveComparisonV2Statement → ActiveRowCornersStatement →
    IntegratedCubeStatement → IntegratedFourthStatement → CommonRootWidthStatement →
    PositiveTaylorPricePositiveFourthMomentStatement →
    PositiveTaylorPriceActualTrialWitnessStatement := by
  intro _ _ _ _ hCommon _
  intro β widthConstant hβ hwidth
  rcases hCommon β hβ with
    ⟨CΔ, Ccmp, Cscale, k, Cbudget, hCΔ, hCcmp, hCscale, hk, hCbudget, N₀, hroot⟩
  let C := max (widthConstant ^ 2 * Cscale) (2 * widthConstant + k)
  have hCpos : 0 < C := by
    dsimp [C]
    have hcoeff : 0 < widthConstant ^ 2 * Cscale :=
      mul_pos (sq_pos_of_pos (lt_of_lt_of_le (by norm_num) hwidth)) hCscale
    exact lt_of_lt_of_le hcoeff (le_max_left _ _)
  refine ⟨C, hCpos, N₀, ?_⟩
  intro D K trial hβD hsource hN hbranch
  rcases hsource with ⟨_, _, hsection⟩
  let Δ := comparisonWidth D trial CΔ CΔ
  let eligible := trial = .ordinary ∧ N₀ ≤ D.N ∧
    D.s = scheduledFloor D.N β ∧ hardStart D.N / 2 ≤ D.ρ
  have hgood : trial ≠ .ordinary ∨ eligible := by
    rcases hbranch with hne | ⟨hs, hρ⟩
    · exact Or.inl hne
    · by_cases ht : trial = .ordinary
      · exact Or.inr ⟨ht, hN, hs, hρ⟩
      · exact Or.inl ht
  have hrootBound : Δ ^ 2 / D.s ≤ Cscale * logSize D.N ^ k := by
    rcases hroot D K hβD trial hsection with ⟨_, _, _, _, hbound⟩
    exact hbound hgood
  have hlog1 : 1 ≤ logSize D.N := logSize_ge_one D.N
  have hlog0 : 0 ≤ logSize D.N := le_trans (by norm_num) hlog1
  have hscale : comparisonWidth D trial widthConstant widthConstant =
      (widthConstant / CΔ * logSize D.N ^ (widthConstant - CΔ)) * Δ := by
    simpa [Δ] using comparisonWidth_rescale D trial widthConstant CΔ (by linarith)
  let f := widthConstant / CΔ * logSize D.N ^ (widthConstant - CΔ)
  have hratio : widthConstant / CΔ ≤ widthConstant := by
    rw [div_le_iff₀ (by linarith : 0 < CΔ)]
    nlinarith [hwidth, hCΔ]
  have hexp : widthConstant - CΔ ≤ widthConstant := by linarith
  have hpowle : logSize D.N ^ (widthConstant - CΔ) ≤
      logSize D.N ^ widthConstant :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hexp
  have hpownonneg : 0 ≤ logSize D.N ^ (widthConstant - CΔ) :=
    Real.rpow_nonneg hlog0 _
  have hpowWnonneg : 0 ≤ logSize D.N ^ widthConstant :=
    Real.rpow_nonneg hlog0 _
  have hfnonneg : 0 ≤ f := by
    dsimp [f]
    exact mul_nonneg (div_nonneg (by linarith [hwidth]) (le_of_lt (by linarith [hCΔ])))
      hpownonneg
  have hfbound : f ≤ widthConstant * logSize D.N ^ widthConstant := by
    dsimp [f]
    exact mul_le_mul hratio hpowle hpownonneg (le_trans (by norm_num) hwidth)
  have huppernonneg : 0 ≤ widthConstant * logSize D.N ^ widthConstant :=
    mul_nonneg (by linarith [hwidth]) hpowWnonneg
  have hfSq : f ^ 2 ≤ widthConstant ^ 2 * logSize D.N ^ (widthConstant + widthConstant) := by
    calc
      f ^ 2 ≤ (widthConstant * logSize D.N ^ widthConstant) ^ 2 := by
        calc
          f ^ 2 = f * f := by rw [pow_two]
          _ ≤ (widthConstant * logSize D.N ^ widthConstant) *
              (widthConstant * logSize D.N ^ widthConstant) :=
            mul_le_mul hfbound hfbound hfnonneg huppernonneg
          _ = (widthConstant * logSize D.N ^ widthConstant) ^ 2 := by rw [pow_two]
      _ = widthConstant ^ 2 * logSize D.N ^ (widthConstant + widthConstant) := by
        rw [mul_pow]
        rw [show (logSize D.N ^ widthConstant) ^ 2 =
          (logSize D.N ^ widthConstant) * (logSize D.N ^ widthConstant) by rw [pow_two]]
        rw [← Real.rpow_add (logSize_pos D.N)]
  have hcoeff : widthConstant ^ 2 * Cscale ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hexpFinal : widthConstant + widthConstant + k ≤ C := by
    dsimp [C]
    have : widthConstant + widthConstant + k = 2 * widthConstant + k := by ring
    rw [this]
    exact le_max_right _ _
  have hpowerFinal : logSize D.N ^ (widthConstant + widthConstant + k) ≤
      logSize D.N ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hexpFinal
  have hmain : widthConstant ^ 2 * Cscale *
      logSize D.N ^ (widthConstant + widthConstant + k) ≤
      C * logSize D.N ^ C := by
    calc
      widthConstant ^ 2 * Cscale *
          logSize D.N ^ (widthConstant + widthConstant + k) ≤
          C * logSize D.N ^ (widthConstant + widthConstant + k) :=
        mul_le_mul_of_nonneg_right hcoeff
          (Real.rpow_nonneg hlog0 (widthConstant + widthConstant + k))
      _ ≤ C * logSize D.N ^ C :=
        mul_le_mul_of_nonneg_left hpowerFinal (le_of_lt hCpos)
  change comparisonWidth D trial widthConstant widthConstant ^ 2 / D.s ≤
    C * logSize D.N ^ C
  rw [hscale]
  calc
    (f * Δ) ^ 2 / D.s = f ^ 2 * (Δ ^ 2 / D.s) := by ring
    _ ≤ f ^ 2 * (Cscale * logSize D.N ^ k) :=
      mul_le_mul_of_nonneg_left hrootBound (sq_nonneg f)
    _ ≤ widthConstant ^ 2 * Cscale *
        logSize D.N ^ (widthConstant + widthConstant + k) := by
      calc
        f ^ 2 * (Cscale * logSize D.N ^ k) ≤
            (widthConstant ^ 2 * logSize D.N ^ (widthConstant + widthConstant)) *
              (Cscale * logSize D.N ^ k) :=
          mul_le_mul_of_nonneg_right hfSq
            (mul_nonneg hCscale.le (Real.rpow_nonneg hlog0 k))
        _ = widthConstant ^ 2 * Cscale *
            logSize D.N ^ (widthConstant + widthConstant + k) := by
          rw [Real.rpow_add (logSize_pos D.N)
            (widthConstant + widthConstant) k]
          ring
    _ ≤ C * logSize D.N ^ C := hmain

end SKUpper
