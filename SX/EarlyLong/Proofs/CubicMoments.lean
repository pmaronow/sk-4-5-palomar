module
public import SX.EarlyLong.Statements.Cubic
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter

open private SKUpper.Route.MarkedHeat.ThirdNative.cube_nonneg
  SKUpper.Route.MarkedHeat.ThirdNative.cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice
open private SKUpper.integrable_momentPower from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

private theorem rate_nonneg_aux (s : SKSharp.EL.Site) {c : ℝ} (hc : 0 < c) :
    0 ≤ SKSharp.EL.rate s c := by
  unfold SKSharp.EL.rate
  exact mul_nonneg hc.le (Real.rpow_nonneg (zero_le_one.trans (SKUpper.logSize_ge_one s.D.N)) _)

private theorem mass_nonneg_aux (s : SKSharp.EL.Site) : 0 ≤ s.M := by
  show (0:ℝ) ≤ (s.D.N : ℝ) * (s.D.β ^ 2 * s.D.ρ)
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) s.time.1.le)

private theorem cubeCoeff_nonneg_aux {R : ℝ} (hR : 1 ≤ R) : 0 ≤ SKSharp.EL.cubeCoeff R := by
  unfold SKSharp.EL.cubeCoeff
  have h1 : 0 ≤ 1 + R := by linarith
  have h2 : 0 ≤ 1 + 4 * R := by linarith
  exact add_nonneg h1 (mul_nonneg (mul_nonneg (by norm_num) h2) h1)

private theorem cubeLog_nonneg_aux (s : SKSharp.EL.Site) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ SKSharp.EL.cubeLog s R := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 1 ≤ s.L := SKUpper.logSize_ge_one s.D.N
  have h1 : 0 ≤ (R + R + 2) / Real.log 2 + 2 := by
    have : 0 ≤ (R + R + 2) / Real.log 2 := div_nonneg (by linarith) hlog2.le
    linarith
  have h2 : 0 ≤ ((R + R + 2) / Real.log 2 + 2) * (6 * (1 + R)) * s.L ^ (R + 1) :=
    mul_nonneg (mul_nonneg h1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
  unfold SKSharp.EL.cubeLog
  exact Real.rpow_nonneg h2 _

private theorem cube_root_sq_aux (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ)) ^ 2 = x ^ (2/3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem fourth_nonneg_aux (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.momentPower D q .overlap 4 :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

public theorem CubicMoments : SKSharp.EL.CubicMomentsStatement := by
  intro β R far hβ hR x s v c d hc hd hS hJ hF
  have hρ : 0 < s.D.ρ := s.time.1
  have hcoef : 0 ≤ SKSharp.EL.cubeCoeff R := cubeCoeff_nonneg_aux hR
  have hlog : 0 ≤ SKSharp.EL.cubeLog s R := cubeLog_nonneg_aux s hR
  have hM : 0 ≤ s.M := mass_nonneg_aux s
  have hrc : 0 ≤ SKSharp.EL.rate s c := rate_nonneg_aux s hc
  have hrd : 0 ≤ SKSharp.EL.rate s d := rate_nonneg_aux s hd
  have ha : 0 ≤ SKSharp.EL.rate s c / s.M := div_nonneg hrc hM
  have hb : 0 ≤ SKSharp.EL.rate s d / s.M := div_nonneg hrd hM
  have hN : (0:ℝ) ≤ (s.D.N : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hCL : 0 ≤ SKSharp.EL.cubeCoeff R * (SKSharp.EL.rate s c / s.M) := mul_nonneg hcoef ha
  have hLa : 0 ≤ SKSharp.EL.cubeLog s R * (SKSharp.EL.rate s c / s.M) := mul_nonneg hlog ha
  have hsum : 0 ≤ (SKSharp.EL.cubeCoeff R + SKSharp.EL.cubeLog s R) * (SKSharp.EL.rate s c / s.M) :=
    mul_nonneg (add_nonneg hcoef hlog) ha

  have hBdef : SKSharp.EL.cubeBudgetAt s R c d =
      (s.D.N : ℝ)⁻¹ + (SKSharp.EL.cubeCoeff R + SKSharp.EL.cubeLog s R) * (SKSharp.EL.rate s c / s.M)
        + SKSharp.EL.rate s d / s.M := rfl
  have hBnn : 0 ≤ SKSharp.EL.cubeBudgetAt s R c d := by
    rw [hBdef]; linarith
  have hinv : (s.D.N : ℝ)⁻¹ ≤ SKSharp.EL.cubeBudgetAt s R c d := by
    rw [hBdef]; linarith
  have hCB : SKSharp.EL.cubeCoeff R * (SKSharp.EL.rate s c / s.M) ≤ SKSharp.EL.cubeBudgetAt s R c d := by
    rw [hBdef]; linarith
  have hdB : SKSharp.EL.rate s d / s.M ≤ SKSharp.EL.cubeBudgetAt s R c d := by
    rw [hBdef]; linarith
  have hPle : (SKSharp.EL.rate s c / s.M) * SKSharp.EL.cubeLog s R ≤ SKSharp.EL.cubeBudgetAt s R c d := by
    rw [hBdef]; linarith
  have hP0 : 0 ≤ (SKSharp.EL.rate s c / s.M) * SKSharp.EL.cubeLog s R := mul_nonneg ha hlog

  have hΔ : (s.D.N : ℝ)⁻¹ ≤ x.Δ := x.cmp.2.1
  have hSize : x.Δ ^ 2 / s.D.s ≤ R * SKUpper.logSize s.D.N ^ R := by
    have h1 : (1:ℝ) ≤ SKUpper.logSize s.D.N ^ R :=
      Real.one_le_rpow (SKUpper.logSize_ge_one s.D.N) (by linarith)
    have h2 : x.Δ ^ 2 / s.D.s ≤ R := x.square
    have h3 : R * 1 ≤ R * SKUpper.logSize s.D.N ^ R :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hBand : ∀ j : ℕ,
      (∫ r in SKUpper.cdfBand s.D j, SKUpper.Route.MarkedHeat.ThirdNative.cube s.D r ∂SKUpper.freeMeasure s.D)
        ≤ SKSharp.EL.rate s c / s.M * (1 + x.Δ / SKUpper.bandValue s.D.s j) := by
    intro j
    have e : SKSharp.EL.rate s c * (1 + x.Δ / SKUpper.bandValue s.D.s j) / s.M
        = SKSharp.EL.rate s c / s.M * (1 + x.Δ / SKUpper.bandValue s.D.s j) :=
      mul_div_right_comm _ _ _
    exact (hJ j).trans_eq e
  have : IsFiniteMeasure (SKUpper.freeMeasure s.D) := ⟨by
    unfold SKUpper.freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hFrac := SKUpper.Route.MarkedHeat.ThirdNative.fractional_creation_moments s.D hρ hΔ ha hRpos hSize hBand
  obtain ⟨hF1, hF2⟩ := hFrac
  have hF1' : (∫ r, SKUpper.Route.MarkedHeat.ThirdNative.cube s.D r ^ (1/3:ℝ) ∂SKUpper.freeMeasure s.D)
      ≤ (SKSharp.EL.rate s c / s.M * SKSharp.EL.cubeLog s R) ^ (1/3:ℝ) := hF1
  have hF2' : (∫ r, SKUpper.Route.MarkedHeat.ThirdNative.cube s.D r ^ (2/3:ℝ) ∂SKUpper.freeMeasure s.D)
      ≤ (SKSharp.EL.rate s c / s.M * SKSharp.EL.cubeLog s R) ^ (2/3:ℝ) := hF2

  have hcont := SKUpper.Route.MarkedHeat.ThirdNative.cube_continuous s.D hρ
  have hint13 : Integrable (fun q => SKUpper.Route.MarkedHeat.ThirdNative.cube s.D q ^ (1/3:ℝ))
      (SKUpper.freeMeasure s.D) :=
    ((hcont.rpow_const fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 1/3))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint23 : Integrable (fun q => SKUpper.Route.MarkedHeat.ThirdNative.cube s.D q ^ (2/3:ℝ))
      (SKUpper.freeMeasure s.D) :=
    ((hcont.rpow_const fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 2/3))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

  have hfirst : SKSharp.EL.Paid (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeRoot s)
      (SKSharp.EL.cubeBudgetAt s R c d ^ (1/3:ℝ)) := by
    unfold SKSharp.EL.Paid
    refine ⟨hint13, ?_⟩
    have habs : (∫ q, |SKSharp.EL.cubeRoot s q| ∂SKUpper.freeMeasure s.D)
        = ∫ q, SKUpper.Route.MarkedHeat.ThirdNative.cube s.D q ^ (1/3:ℝ) ∂SKUpper.freeMeasure s.D :=
      integral_congr_ae (Filter.Eventually.of_forall fun q =>
        abs_of_nonneg (Real.rpow_nonneg (SKUpper.Route.MarkedHeat.ThirdNative.cube_nonneg s.D q) _))
    rw [habs]
    exact hF1'.trans (Real.rpow_le_rpow hP0 hPle (by norm_num))

  have hint2 : Integrable (fun q => SKSharp.EL.cubeRoot s q ^ 2) (SKUpper.freeMeasure s.D) :=
    hint23.congr (Filter.Eventually.of_forall fun q =>
      (cube_root_sq_aux _ (SKUpper.Route.MarkedHeat.ThirdNative.cube_nonneg s.D q)).symm)
  have hsecond : SKSharp.EL.Paid (SKUpper.freeMeasure s.D) (fun z => SKSharp.EL.cubeRoot s z ^ 2)
      (SKSharp.EL.cubeBudgetAt s R c d ^ (2/3:ℝ)) := by
    unfold SKSharp.EL.Paid
    refine ⟨hint2, ?_⟩
    show (∫ q, |SKSharp.EL.cubeRoot s q ^ 2| ∂SKUpper.freeMeasure s.D) ≤ _
    have habs : (∫ q, |SKSharp.EL.cubeRoot s q ^ 2| ∂SKUpper.freeMeasure s.D)
        = ∫ q, SKUpper.Route.MarkedHeat.ThirdNative.cube s.D q ^ (2/3:ℝ) ∂SKUpper.freeMeasure s.D :=
      integral_congr_ae (Filter.Eventually.of_forall fun q => by
        show |SKSharp.EL.cubeRoot s q ^ 2| = SKUpper.Route.MarkedHeat.ThirdNative.cube s.D q ^ (2/3:ℝ)
        rw [abs_of_nonneg (sq_nonneg _)]
        exact cube_root_sq_aux _ (SKUpper.Route.MarkedHeat.ThirdNative.cube_nonneg s.D q))
    rw [habs]
    exact hF2'.trans (Real.rpow_le_rpow hP0 hPle (by norm_num))

  have hthird : SKSharp.EL.Paid (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeSingle s v)
      (SKSharp.EL.cubeBudgetAt s R c d) := by
    obtain ⟨hSi, hSb⟩ := hS
    exact ⟨hSi, hSb.trans hCB⟩

  have hfourth : SKSharp.EL.Paid (SKUpper.freeMeasure s.D) (SKSharp.EL.cubeFourth s)
      (SKSharp.EL.cubeBudgetAt s R c d) := by
    unfold SKSharp.EL.Paid
    refine ⟨SKUpper.integrable_momentPower s.D .overlap 4, ?_⟩
    show (∫ q, |SKSharp.EL.cubeFourth s q| ∂SKUpper.freeMeasure s.D) ≤ _
    have habs : (∫ q, |SKSharp.EL.cubeFourth s q| ∂SKUpper.freeMeasure s.D)
        = ∫ q, SKSharp.EL.cubeFourth s q ∂SKUpper.freeMeasure s.D :=
      integral_congr_ae (Filter.Eventually.of_forall fun q =>
        abs_of_nonneg (fourth_nonneg_aux s.D q))
    rw [habs]
    exact hF.trans hdB
  exact ⟨hBnn, hinv, hfirst, hsecond, hthird, hfourth⟩

end SKSharp.EarlyLong.Proofs
