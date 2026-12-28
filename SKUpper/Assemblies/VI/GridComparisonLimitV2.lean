module

public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
public import SKUpper.Native.Scalar
import Paper.ParisiCDFIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace SKUpper

private theorem primitive_continuous (μ ν : Paper.ParisiMeasure) :
    Continuous (scalarCDFPrimitive μ ν) := by
  have h := (intervalIntegral.continuous_primitive
    (fun a b => (Paper.parisiCDF_intervalIntegrable μ a b).sub
      (Paper.parisiCDF_intervalIntegrable ν a b)) 1).neg
  convert h using 1
  funext q
  exact intervalIntegral.integral_symm
    (f := fun t : ℝ => Paper.parisiCDF μ t - Paper.parisiCDF ν t) (μ := volume) 1 q

private theorem primitive_abs_le_one (μ ν : Paper.ParisiMeasure)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    |scalarCDFPrimitive μ ν q| ≤ 1 := by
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

private theorem primitive_difference_bound (μ ν μ' ν' : Paper.ParisiMeasure)
    (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) :
    |scalarCDFPrimitive μ ν q - scalarCDFPrimitive μ' ν' q| ≤
      Paper.parisiCDFDistance μ μ' + Paper.parisiCDFDistance ν ν' := by
  have hi (a b : ℝ) (ξ ζ : Paper.ParisiMeasure) :
      IntervalIntegrable (fun t => Paper.parisiCDF ξ t - Paper.parisiCDF ζ t) volume a b :=
    (Paper.parisiCDF_intervalIntegrable ξ a b).sub (Paper.parisiCDF_intervalIntegrable ζ a b)
  have hdist (ξ ζ : Paper.ParisiMeasure) :
      (∫ t in q..(1 : ℝ), |Paper.parisiCDF ξ t - Paper.parisiCDF ζ t|)
        ≤ Paper.parisiCDFDistance ξ ζ :=
    intervalIntegral.integral_mono_interval hq.1 hq.2 le_rfl
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hi 0 1 ξ ζ).abs
  unfold scalarCDFPrimitive
  rw [← intervalIntegral.integral_sub (hi q 1 μ ν) (hi q 1 μ' ν')]
  apply (intervalIntegral.abs_integral_le_integral_abs hq.2).trans
  calc
    _ ≤ ∫ t in q..(1 : ℝ),
      |Paper.parisiCDF μ t - Paper.parisiCDF μ' t| +
        |Paper.parisiCDF ν t - Paper.parisiCDF ν' t| := by
      apply intervalIntegral.integral_mono_on hq.2 ((hi q 1 μ ν).sub (hi q 1 μ' ν')).abs
        ((hi q 1 μ μ').abs.add (hi q 1 ν ν').abs)
      intro t _
      rw [show Paper.parisiCDF μ t - Paper.parisiCDF ν t -
          (Paper.parisiCDF μ' t - Paper.parisiCDF ν' t) =
          (Paper.parisiCDF μ t - Paper.parisiCDF μ' t) -
            (Paper.parisiCDF ν t - Paper.parisiCDF ν' t) by ring]
      simpa only [← sub_eq_add_neg, abs_neg] using
        abs_add_le (Paper.parisiCDF μ t - Paper.parisiCDF μ' t)
          (-(Paper.parisiCDF ν t - Paper.parisiCDF ν' t))
    _ ≤ Paper.parisiCDFDistance μ μ' + Paper.parisiCDFDistance ν ν' := by
      rw [intervalIntegral.integral_add (hi q 1 μ μ').abs (hi q 1 ν ν').abs]
      exact (add_le_add (hdist μ μ') (hdist ν ν') : (_ : ℝ) ≤ _)

private theorem primitive_square_integral_difference (μ ν μ' ν' : Paper.ParisiMeasure) :
    |(∫ q in (0 : ℝ)..1, scalarCDFPrimitive μ ν q ^ 2) -
      (∫ q in (0 : ℝ)..1, scalarCDFPrimitive μ' ν' q ^ 2)| ≤
        2 * (Paper.parisiCDFDistance μ μ' + Paper.parisiCDFDistance ν ν') := by
  let d := Paper.parisiCDFDistance μ μ' + Paper.parisiCDFDistance ν ν'
  have hd : 0 ≤ d := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (Paper.parisiCDFDistance_nonneg _ _)
  have hI (ξ ζ : Paper.ParisiMeasure) :
      IntervalIntegrable (fun q => scalarCDFPrimitive ξ ζ q ^ 2) volume 0 1 :=
    ((primitive_continuous ξ ζ).pow 2).intervalIntegrable _ _
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  rw [← intervalIntegral.integral_sub (hI μ ν) (hI μ' ν')]
  apply (intervalIntegral.abs_integral_le_integral_abs h01).trans
  calc
    _ ≤ ∫ _q in (0 : ℝ)..1, 2*d := by
      apply intervalIntegral.integral_mono_on h01 ((hI μ ν).sub (hI μ' ν')).abs
        intervalIntegrable_const
      intro q hq
      rw [sq_sub_sq, abs_mul]
      have hp := primitive_abs_le_one μ ν q hq
      have hq' := primitive_abs_le_one μ' ν' q hq
      have hsum := (abs_add_le (scalarCDFPrimitive μ ν q) (scalarCDFPrimitive μ' ν' q)).trans
        (add_le_add hp hq')
      calc
        _ ≤ (1 + 1) * d :=
          mul_le_mul hsum (primitive_difference_bound μ ν μ' ν' q hq)
            (abs_nonneg _) (by norm_num)
        _ = 2 * d := by ring
    _ = _ := by simp [d]

theorem positiveMultiplierExcessSemiconcavityLimit_of_deps :
    PositiveMultiplierExcessGridComparisonStatement → ScalarContNativeStatement →
      PositiveMultiplierExcessSemiconcavityLimitStatement := by
  intro hgrid hcont β hβ
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hβ₂ : 0 < β ^ 2 := sq_pos_of_pos hβpos
  have hspeed : β ^ 2 ∈ Icc (β^2/2) (β^2) := ⟨by linarith, le_rfl⟩
  obtain ⟨C, hC, hgrid⟩ := hgrid β hβ
  obtain ⟨B, hB, hcont⟩ := hcont β hβpos
  let K := 2 * β ^ 4 + C
  have hK : 0 < K := by dsimp [K]; positivity
  have hKC : C ≤ K := le_add_of_nonneg_left (by positivity)
  have hKA : 2 * β ^ 4 ≤ K := le_add_of_nonneg_right hC.le
  refine ⟨K, hK, ?_⟩
  intro μ ν q
  let μn := Paper.parisiGridMeasure μ
  let νn := Paper.parisiGridMeasure ν
  let d : ℕ → ℝ := fun n => Paper.parisiCDFDistance μ (μn n) + Paper.parisiCDFDistance ν (νn n)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, add_zero] using
      (Paper.tendsto_parisiCDFDistance_grid μ).add (Paper.tendsto_parisiCDFDistance_grid ν)
  have hp : Tendsto (fun n => scalarCDFPrimitive (μn n) (νn n) q) atTop
      (𝓝 (scalarCDFPrimitive μ ν q)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
    rw [Real.dist_eq, abs_sub_comm]
    exact primitive_difference_bound μ ν (μn n) (νn n) q q.property
  have hI : Tendsto (fun n => ∫ r in (0 : ℝ)..1, scalarCDFPrimitive (μn n) (νn n) r ^ 2) atTop
      (𝓝 (∫ r in (0 : ℝ)..1, scalarCDFPrimitive μ ν r ^ 2)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => 2 * d n) (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [Real.dist_eq, abs_sub_comm]
      exact primitive_square_integral_difference μ ν (μn n) (νn n)
    · simpa only [mul_zero] using hd.const_mul (2 : ℝ)
  have hL2 : Tendsto (fun n => scalarCDFPrimitiveL2 (μn n) (νn n)) atTop
      (𝓝 (scalarCDFPrimitiveL2 μ ν)) :=
    (Real.continuous_sqrt.tendsto _).comp hI
  have hm (ξ : Paper.ParisiMeasure) :
      Tendsto (fun n => HexagonPaper.scalarVarianceK (β^2) (Paper.parisiGridMeasure ξ n) q)
        atTop (𝓝 (HexagonPaper.scalarVarianceK (β^2) ξ q)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => B * Paper.parisiCDFDistance ξ (Paper.parisiGridMeasure ξ n))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · have hn := hcont ξ (Paper.parisiGridMeasure ξ n) (β^2) (β^2) hspeed hspeed q q.property
      rw [← HexagonPaper.scalarVarianceK_eq_GammaPrime (β^2) hβ₂ ξ,
        ← HexagonPaper.scalarVarianceK_eq_GammaPrime (β^2) hβ₂ (Paper.parisiGridMeasure ξ n),
        Real.norm_eq_abs, sub_self, abs_zero, add_zero] at hn
      rw [Real.dist_eq, abs_sub_comm]
      exact hn
    · simpa only [mul_zero] using (Paper.tendsto_parisiCDFDistance_grid ξ).const_mul B
  have hg := (hm μ).sub (hm ν)
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have ht := ((hzero.max hp).add hL2).const_mul K
  apply le_of_tendsto_of_tendsto' hg ht
  intro n
  obtain ⟨A, hA, hdiff⟩ := hgrid μ ν n q
  let P := scalarCDFPrimitive (μn n) (νn n) q
  let Q := scalarCDFPrimitiveL2 (μn n) (νn n)
  have hAp : A * P ≤ K * max 0 P :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 P) hA.1).trans
      (mul_le_mul_of_nonneg_right (hA.2.trans hKA) (le_max_left 0 P))
  have hCQ : C * Q ≤ K * Q := mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg _)
  have hlin := (le_abs_self _).trans hdiff
  change _ ≤ K * (max 0 P + Q)
  linarith only [hlin, hAp, hCQ, mul_add K (max 0 P) Q]

end SKUpper
