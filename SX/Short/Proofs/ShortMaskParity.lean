module
public import SX.Short.Statements.Mask
public import SKUpper.Assemblies.VI.HardPhysicalTraceV3
public import UEarlyDyadicTests
public import UShortMeanLists
public import UNativeNearCut

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem hardStart_nonneg_p (N : ℕ) : 0 ≤ hardStart N := by
  unfold hardStart
  positivity

private theorem hardStart_pos_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 < hardStart x.D.N := by
  rcases (hardStart_nonneg_p x.D.N).lt_or_eq with h | h
  · exact h
  · have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
    rw [← h, div_zero] at hA
    norm_num at hA

private theorem rho_pos_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.D.ρ := by
  have hpos := hardStart_pos_p x
  have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have h := (one_le_div hpos).1 hA
  linarith

private theorem baseLoss_nonneg_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ x.baseLoss := by
  have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have hP : 0 ≤ pressureBudget x.D.N := by
    unfold pressureBudget
    positivity
  have hA' : 0 ≤ x.D.ρ / hardStart x.D.N := by linarith
  show 0 ≤ pressureBudget x.D.N * (x.D.ρ / hardStart x.D.N) ^ (-(1/2000:ℝ))
  exact mul_nonneg hP (Real.rpow_nonneg hA' _)

private theorem hpv_eq_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) (μ : Measure Level) :
    x.pv μ = x.D.ρ * ∫ q, (∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D) ∂μ := rfl

private theorem integrand_nonneg_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) (q : Level) :
    0 ≤ ∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D :=
  integral_nonneg fun _ => sq_nonneg _

private theorem pv_nonneg_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) (μ : Measure Level) :
    0 ≤ x.pv μ := by
  rw [hpv_eq_p]
  exact mul_nonneg (rho_pos_p x).le (integral_nonneg fun q => integrand_nonneg_p x q)

private theorem loss_eq_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) (T : ℝ) (j : ℕ) :
    x.loss T j = x.rankLoss T j +
      x.pv ((x.η₀.restrict x.removed).restrict
        (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far j)) +
      (if j = 0 then
        x.pv ((x.η₀.restrict x.removed).restrict
          (varianceMap x.D ⁻¹' earlyHeightTest x.D x.i s.K.far))
       else 0) := rfl

private theorem rank_sum_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) {T : ℝ} (hT : 0 ≤ T)
    (I : Finset ℕ) :
    ∑ j ∈ I, x.rankLoss T j ≤ 2 * (T * x.baseLoss) := by
  have hTB : 0 ≤ T * x.baseLoss := mul_nonneg hT (baseLoss_nonneg_p x)
  have hEq : ∀ j ∈ I, x.rankLoss T j = (T * x.baseLoss) * (1 / ((j:ℝ) + 1) ^ 2) := by
    intro j _
    unfold ShortCase.rankLoss
    ring
  rw [Finset.sum_congr rfl hEq, ← Finset.mul_sum]
  calc (T * x.baseLoss) * ∑ j ∈ I, 1 / ((j:ℝ) + 1) ^ 2
      ≤ (T * x.baseLoss) * 2 := mul_le_mul_of_nonneg_left (finite_inverse_square_sum I) hTB
    _ = 2 * (T * x.baseLoss) := by ring

private theorem curv_sum_p {s : ShortScope} {n : ℕ} (x : ShortCase s n)
    (hint : Integrable (fun q : Level => ∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D)
      (x.η₀.restrict x.removed)) (I : Finset ℕ) :
    ∑ j ∈ I, x.pv ((x.η₀.restrict x.removed).restrict
        (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far j)) ≤
      2 * x.pv (x.η₀.restrict x.removed) := by
  have hρ := rho_pos_p x
  have hb : 0 < nativeNearHeight x.D := by
    unfold nativeNearHeight
    exact mul_pos (radius_pos x.D.positiveSize)
      (Real.rpow_pos_of_pos (div_pos hρ (hardStart_pos_p x)) _)
  have hD := dyadic_test_tail_sum s.cv hb x.near hint (integrand_nonneg_p x) I
  dsimp only at hD
  calc ∑ j ∈ I, x.pv ((x.η₀.restrict x.removed).restrict
        (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far j))
      = x.D.ρ * ∑ j ∈ I, ∫ q, (∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D)
          ∂((x.η₀.restrict x.removed).restrict
            (varianceMap x.D ⁻¹' earlyCurvatureTest x.D x.i s.K.far j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => rfl
    _ ≤ x.D.ρ * (2 * ∫ q, (∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D)
          ∂(x.η₀.restrict x.removed)) :=
        mul_le_mul_of_nonneg_left hD hρ.le
    _ = 2 * x.pv (x.η₀.restrict x.removed) := by
        rw [hpv_eq_p]
        ring

private theorem height_sum_p {s : ShortScope} {n : ℕ} (x : ShortCase s n) (I : Finset ℕ)
    (hint : Integrable (fun q : Level => ∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D)
      (x.η₀.restrict x.removed)) :
    ∑ j ∈ I, (if j = 0 then
        x.pv ((x.η₀.restrict x.removed).restrict
          (varianceMap x.D ⁻¹' earlyHeightTest x.D x.i s.K.far))
      else 0) ≤ x.pv (x.η₀.restrict x.removed) := by
  have hρ := rho_pos_p x
  have hmono : x.pv ((x.η₀.restrict x.removed).restrict
      (varianceMap x.D ⁻¹' earlyHeightTest x.D x.i s.K.far)) ≤
      x.pv (x.η₀.restrict x.removed) := by
    rw [hpv_eq_p, hpv_eq_p]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun q => integrand_nonneg_p x q) hint) hρ.le
  have hnn := pv_nonneg_p x (x.η₀.restrict x.removed)
  simp only [Finset.sum_ite_eq']
  split_ifs <;> linarith

public theorem ShortMaskParity : SKSharp.ShortMaskParityStatement := by
  intro s n x T J hT _ hpv I
  have hηF : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hint : Integrable (fun q : Level => ∫ z, centeredSelf x.D q z ^ 2 ∂physicalLaw x.D)
      (x.η₀.restrict x.removed) :=
    (physicalTraceDecompositionV3 x.D (rho_pos_p x)).varianceIntegrable.mono_measure
      ((Measure.restrict_le_self (μ := x.η₀) (s := x.removed)).trans hηF)
  have hR := rank_sum_p x hT I
  have hC := curv_sum_p x hint I
  have hH := height_sum_p x I hint
  have key : 2 * (T * x.baseLoss) + 3 * ((4 * T + J) * x.baseLoss)
      = (14 * T + 3 * J) * x.baseLoss := by ring
  simp only [loss_eq_p, Finset.sum_add_distrib]
  linarith [hR, hC, hH, hpv, key]

end SKSharp.Short.Proofs
