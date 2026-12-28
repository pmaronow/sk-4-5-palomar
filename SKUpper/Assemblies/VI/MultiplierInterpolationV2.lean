module

public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
public import SKUpper.Statements.I.ScalarReferenceComparison
public import SKUpper.Assemblies.VI.ScalarPrimitiveOneSided
import Paper.ParisiCDFIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SKUpper

private theorem scalarPrimitive_unit_bound (μ ν : Paper.ParisiMeasure)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : |scalarCDFPrimitive μ ν q| ≤ 1 := by
  unfold scalarCDFPrimitive
  apply (intervalIntegral.abs_integral_le_integral_abs hq.2).trans
  calc
    _ ≤ ∫ t in q..(1 : ℝ), (1 : ℝ) :=
      intervalIntegral.integral_mono_on hq.2
        ((Paper.parisiCDF_intervalIntegrable μ q 1).sub
          (Paper.parisiCDF_intervalIntegrable ν q 1)).abs
        intervalIntegrable_const (fun t _ =>
          abs_le.mpr ⟨by linarith [Paper.parisiCDF_nonneg μ t, Paper.parisiCDF_le_one ν t],
            by linarith [Paper.parisiCDF_nonneg ν t, Paper.parisiCDF_le_one μ t]⟩)
    _ = 1 - q := by simp
    _ ≤ 1 := sub_le_self _ hq.1

theorem positiveMultiplierExcessMultiplierInterpolation_of_deps :
    PositiveMultiplierExcessReferencePrimitiveStatement →
    ScalarReferenceComparisonReferenceSupportStatement →
    PositiveMultiplierExcessMultiplierInterpolationStatement := by
  intro primitive support β hβ
  let ν := FRSB.parisiMinimizer β 0
  obtain ⟨A, hA, hprimitive⟩ := primitive β hβ
  obtain ⟨top, _, c, C, htop, _, hc, hcC, _, _, htail, _, _, hLip⟩ := support β hβ
  let R := top/4
  let B := Real.sqrt (8*A)
  let H := Real.sqrt A
  let K := 1+C+B+H+2/R^2
  have hR : 0 < R := by dsimp [R]; linarith [htop.1]
  have hR1 : R ≤ 1 := by dsimp [R]; linarith [htop.2]
  have hC := hc.trans_le hcC
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hK : 0 < K := by dsimp [K]; positivity
  have hKsmall : C+B+H ≤ K := by dsimp only [K]; linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg R)]
  have hKlarge : 2/R^2 ≤ K := by dsimp only [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro μ q
  let P := scalarCDFPrimitive μ ν
  let I := ∫ t in (0 : ℝ)..1, P t^2
  let E := scalarExcess β μ
  let r := E ^ (1/5 : ℝ)
  have hP := continuous_scalarPrimitive μ ν
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ => sq_nonneg _)
  have hIE : I ≤ A*E := hprimitive μ
  have hE : 0 ≤ E := by
    unfold E scalarExcess
    rw [← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 μ)
  have hTail : top ≤ (q : ℝ) → P q ≤ 0 := by
    intro hq
    unfold P scalarCDFPrimitive
    calc
      _ ≤ ∫ _t in (q : ℝ)..(1 : ℝ), (0 : ℝ) :=
        intervalIntegral.integral_mono_on q.property.2
          ((Paper.parisiCDF_intervalIntegrable μ q 1).sub
            (Paper.parisiCDF_intervalIntegrable ν q 1))
          intervalIntegrable_const (fun t ht => by
            rw [(htail t ⟨hq.trans ht.1, ht.2⟩).1]
            exact sub_nonpos.mpr (Paper.parisiCDF_le_one μ t))
      _ = 0 := by simp
  change max 0 (P q) + Real.sqrt I ≤ K * E ^ (2/5 : ℝ)
  rcases eq_or_lt_of_le hE with hzero | hpos
  · have hI0 : I = 0 := by rw [← hzero, mul_zero] at hIE; exact le_antisymm hIE hI
    have hP0 : P q = 0 := by
      by_contra hne
      have hPos : 0 < I := intervalIntegral.integral_pos zero_lt_one
        (hP.pow 2).continuousOn (fun t _ => sq_nonneg (P t))
        ⟨q, q.property, sq_pos_of_ne_zero hne⟩
      linarith
    rw [← hzero, hP0, hI0, max_self, Real.sqrt_zero, add_zero, Real.zero_rpow (by norm_num), mul_zero]
  have hr : 0 < r := Real.rpow_pos_of_pos hpos _
  have hr5 : r^5 = E := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hE]
    norm_num
  have hr2 : r^2 = E ^ (2/5 : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast hE]
    norm_num
  rw [← hr2]
  by_cases hrR : r ≤ R
  · have hr1 : r ≤ 1 := hrR.trans hR1
    have hE4 : E ≤ r^4 := by
      calc
        _ = r^5 := hr5.symm
        _ = r^4*r := by ring
        _ ≤ r^4 := mul_le_of_le_one_right (by positivity) hr1
    have hQ : Real.sqrt I ≤ H*r^2 := by
      apply (Real.sqrt_le_left (by positivity)).2
      rw [mul_pow, show H^2 = A from Real.sq_sqrt hA.le]
      exact hIE.trans ((mul_le_mul_of_nonneg_left hE4 hA.le).trans_eq (by ring))
    have hp : max 0 (P q) ≤ (C+B)*r^2 := by
      by_cases hq : (q : ℝ) < top
      · have hrr : 4*r ≤ top := by dsimp [R] at hrR; linarith
        let X := max 0 (P q - C*r^2)
        have hX : r*X^2 ≤ 8*I :=
          scalarPrimitive_oneSided_square μ ν C top q r hC.le htop.2.le q.property.1 hq hr hrr hLip
        have hXsq : X^2 ≤ (B*r^2)^2 := by
          apply le_of_mul_le_mul_left _ hr
          calc
            _ ≤ 8*I := hX
            _ ≤ 8*(A*E) := mul_le_mul_of_nonneg_left hIE (by norm_num)
            _ = _ := by rw [← hr5, mul_pow, show B^2 = 8*A from Real.sq_sqrt (by positivity)]; ring
        have hl := (sq_le_sq₀ (le_max_left 0 _) (show 0 ≤ B*r^2 by positivity)).1 hXsq
        apply max_le (by positivity)
        have hl' := (le_max_right 0 (P q - C*r^2)).trans hl
        calc
          _ ≤ C*r^2 + B*r^2 := by linarith
          _ = _ := by ring
      · exact (le_of_eq (max_eq_left (hTail (not_lt.mp hq)))).trans (by positivity)
    calc
      _ ≤ (C+B)*r^2 + H*r^2 := add_le_add hp hQ
      _ = (C+B+H)*r^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKsmall (sq_nonneg r)
  · have hp : max 0 (P q) ≤ 1 :=
      max_le zero_le_one ((le_abs_self _).trans (scalarPrimitive_unit_bound μ ν q q.property))
    have hi : I ≤ 1 := by
      calc
        _ ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
          have hFi : IntervalIntegrable (fun t : ℝ => P t^2) volume 0 1 :=
            (hP.pow 2).intervalIntegrable 0 1
          refine intervalIntegral.integral_mono_on zero_le_one hFi intervalIntegrable_const ?_
          intro t ht
          rw [← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _) (scalarPrimitive_unit_bound μ ν t ht) 2
        _ = 1 := by simp
    have hQ : Real.sqrt I ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by simpa using hi)
    have hRR : R^2 ≤ r^2 := pow_le_pow_left₀ hR.le (le_of_not_ge hrR) _
    have hUnit : 2 ≤ K*r^2 :=
      ((div_le_iff₀ (sq_pos_of_pos hR)).1 hKlarge).trans (mul_le_mul_of_nonneg_left hRR hK.le)
    exact (add_le_add hp hQ).trans (by norm_num at hUnit ⊢; exact hUnit)

end SKUpper
