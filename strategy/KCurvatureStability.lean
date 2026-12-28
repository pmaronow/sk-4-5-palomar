module
public import KMomentStability
public import Core

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup
open SKUpper HexagonPaper

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 1200000

theorem curvatureHessianCube_bound (d : ℝ) (μ : Paper.ParisiMeasure)
    (q : ℝ) : |actualScalarCurvatureB d μ q| ≤ 1 := by
  rw [actualScalarCurvatureB,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun ω => ?_)).trans_eq ?_
  · rw [norm_pow,C_eq_hessian]
    exact pow_le_one₀ (norm_nonneg _) (norm_parisiHessian_le_one_all _ _ _)
  · simp

theorem equilibrium_curvature_parts {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    actualScalarCurvatureA (β^2) (parisiMinimizer β 0) q =
      quotientNumerator β (parisiMinimizer β 0) q ∧
    actualScalarCurvatureB (β^2) (parisiMinimizer β 0) q =
      quotientDenominator β (parisiMinimizer β 0) q := by
  constructor
  · simp only [actualScalarCurvatureA,Real.sqrt_sq hβ.le,quotientNumerator,
      quotientNumeratorPolynomial,moment_X_pow,D,Nat.reduceAdd]
  · simp only [actualScalarCurvatureB,Real.sqrt_sq hβ.le,quotientDenominator,
      quotientDenominatorPolynomial,moment_X_pow,C,Nat.reduceAdd]

private theorem equilibrium_curvature_cancel {β : ℝ} (hβ : 0 < β) (J : Core β)
    {q : ℝ} (hq : q ∈ Ico (0:ℝ) J.q) :
    actualScalarCurvatureA (β^2) (parisiMinimizer β 0) q -
      2*equilibrium β q*actualScalarCurvatureB (β^2) (parisiMinimizer β 0) q = 0 := by
  let μ := parisiMinimizer β 0
  obtain ⟨hA,hB⟩ := equilibrium_curvature_parts hβ q
  have hD : 0 < quotientDenominator β μ q :=
    quotientDenominator_pos β hβ.ne' μ q ⟨hq.1,hq.2.le.trans J.top.2.le⟩
  have hq' := parisiCDF_eq_momentQuotient_on_support_interval β hβ.ne' μ
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support q hq
  change equilibrium β q = quotientNumerator β μ q/(2*quotientDenominator β μ q) at hq'
  have he := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hD.ne')).mp hq'
  rw [hA,hB]
  linarith only [he]

theorem equilibrium_curvature_zero {β : ℝ} (hβ : 0 < β) (J : Core β)
    {q : ℝ} (hq : q ∈ Ico (0:ℝ) J.q) : curvature (β^2) (parisiMinimizer β 0) q = 0 := by
  rw [curvature,actualScalarCurvatureSource]
  change (β^2)^2*(actualScalarCurvatureA (β^2) (parisiMinimizer β 0) q -
    2*equilibrium β q*actualScalarCurvatureB (β^2) (parisiMinimizer β 0) q) = 0
  rw [equilibrium_curvature_cancel hβ J hq,mul_zero]

theorem curvature_stability_near_support {β : ℝ} (hβ : 0 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ q ∈ Ico (0:ℝ) J.q,
        |curvature d μ q| ≤ K*(Paper.parisiCDFDistance μ (parisiMinimizer β 0)+
          |d-β^2|+|Paper.parisiCDF μ q-equilibrium β q|) := by
  obtain ⟨K,hK,h⟩ := curvatureMoments_window_stability β hβ
  refine ⟨β^4*(3*K+2),by positivity,?_⟩
  intro d hd μ q hq
  let ν := parisiMinimizer β 0
  let A := actualScalarCurvatureA d μ q
  let A0 := actualScalarCurvatureA (β^2) ν q
  let B := actualScalarCurvatureB d μ q
  let B0 := actualScalarCurvatureB (β^2) ν q
  let a := Paper.parisiCDF μ q
  let a0 := equilibrium β q
  let Δ := Paper.parisiCDFDistance μ ν+|d-β^2|
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,hq.2.le.trans J.top.2.le⟩
  obtain ⟨ha,hb⟩ := h d hd μ ν q hq'
  have hB : |B0| ≤ 1 := curvatureHessianCube_bound (β^2) ν q
  have ha0 : 0 ≤ a := Paper.parisiCDF_nonneg _ _
  have ha1 : |a| ≤ 1 := (abs_of_nonneg ha0).symm ▸ Paper.parisiCDF_le_one μ q
  have hprod : |a*B-a0*B0| ≤ |B-B0|+|a-a0| := by
    have hex : a*B-a0*B0 = a*(B-B0)+(a-a0)*B0 := by ring
    rw [hex]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1)
      (mul_le_of_le_one_right (abs_nonneg _) hB)
  have hcan : A0-2*a0*B0 = 0 := equilibrium_curvature_cancel hβ J hq
  have hm : |A-2*a*B| ≤ 3*K*Δ+2*|a-a0| := by
    rw [show A-2*a*B = (A-A0)-2*(a*B-a0*B0) by linarith only [hcan]]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have ha' : |A-A0| ≤ K*Δ := ha
    have hb' : |B-B0| ≤ K*Δ := hb
    linarith only [ha',hb',hprod]
  have hrefl : 3*K*Δ+2*|a-a0| ≤ (3*K+2)*(Δ+|a-a0|) := by
    nlinarith only [mul_nonneg hK.le (abs_nonneg (a-a0)),hΔ]
  have hpow : d^2 ≤ β^4 := by
    rw [show β^4=(β^2)^2 by ring]
    exact pow_le_pow_left₀ (le_trans (by positivity) hd.1) hd.2 2
  change |d^2*(A-2*a*B)| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg d)]
  exact (mul_le_mul hpow (hm.trans hrefl) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem multiplier_time_window (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Paper.ParisiMeasure, ∀ q ∈ Icc (0:ℝ) 1,
      ∀ t ∈ Icc (0:ℝ) 1, |GammaPrime β μ t-GammaPrime β μ q| ≤ K*|t-q| := by
  obtain ⟨K,hK,h⟩ := momentLip hβ (MvPolynomial.X 1 ^ 2)
  refine ⟨1+β^2*K,by positivity,fun μ q hq t ht => ?_⟩
  have hd : β^2 ∈ Icc (β^2/2) (β^2) := ⟨by nlinarith [sq_nonneg β],le_rfl⟩
  have hM := h (β^2) hd μ q hq t ht
  rw [Real.sqrt_sq hβ.le,moment_X_pow,moment_X_pow] at hM
  unfold GammaPrime
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg β)]
  change β^2*|(∫ ω, jetProcess β μ (1+1) t ω ^ 2 ∂Paper.canonicalBrownianMeasure)-
    (∫ ω, jetProcess β μ (1+1) q ω ^ 2 ∂Paper.canonicalBrownianMeasure)| ≤ _
  have hh := mul_le_mul_of_nonneg_left hM (sq_nonneg β)
  linarith only [hh,abs_nonneg (t-q)]

theorem multiplier_stability_near_support {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ q ∈ Icc (0:ℝ) 1,
        scalarVarianceK d μ q ≤ 1+K*(Paper.parisiCDFDistance μ (parisiMinimizer β 0)+|d-β^2|) ∧
        |scalarVarianceK d μ q-1| ≤ K*(Paper.parisiCDFDistance μ (parisiMinimizer β 0)+
          |d-β^2|+max 0 (q-J.q)) := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨T,hT,ht⟩ := multiplier_time_window β hb
  obtain ⟨K,hK,hk⟩ := scalar_multiplier_continuity β hb
  let ν := parisiMinimizer β 0
  obtain ⟨_,_,_,_,_,href⟩ := scalar_reference_multiplier β hβ ν (isParisiMinimizer_selected β 0)
  have hunit := GammaPrime_eq_one_on_support_interval β hb.ne' ν
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support
  refine ⟨K+T,by positivity,fun d hd μ q hq => ?_⟩
  have hd0 : 0 < d := (by positivity : 0 < β^2/2).trans_le hd.1
  let Δ := Paper.parisiCDFDistance μ ν+|d-β^2|
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hgap := hk μ ν d (β^2) hd ⟨by nlinarith [sq_nonneg β],le_rfl⟩ q hq
  rw [Real.norm_eq_abs,Real.sqrt_sq hb.le,← scalarVarianceK_eq_GammaPrime d hd0 μ q] at hgap
  have hgap' : |scalarVarianceK d μ q-GammaPrime β ν q| ≤ K*Δ := hgap
  constructor
  · have h := ((le_abs_self _).trans hgap')
    linarith only [h,href q hq,mul_nonneg hT.le hΔ]
  · let w := min q J.q
    have hw : w ∈ Icc (0:ℝ) J.q := ⟨le_min hq.1 J.top.1.le,min_le_right _ _⟩
    have hdisten : |q-w| = max 0 (q-J.q) := by
      by_cases hqJ : q ≤ J.q
      · simp [w,min_eq_left hqJ,max_eq_left (sub_nonpos.mpr hqJ)]
      · rw [show w=J.q from min_eq_right (le_of_not_ge hqJ),
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hqJ)),
          max_eq_right (sub_nonneg.mpr (le_of_not_ge hqJ))]
    have hwref : GammaPrime β ν w = 1 := hunit w hw
    have htime := ht ν w ⟨hw.1,hw.2.trans J.top.2.le⟩ q hq
    rw [hwref,hdisten] at htime
    have he := (abs_sub_le (scalarVarianceK d μ q) (GammaPrime β ν q) 1).trans
      (add_le_add hgap' htime)
    change _ ≤ (K+T)*(Δ+max 0 (q-J.q))
    have hcross := mul_nonneg hK.le (le_max_left 0 (q-J.q))
    exact he.trans (by nlinarith only [mul_nonneg hT.le hΔ,hcross])

theorem weight_positive_of_close (β : ℝ) (hβ : 0 < β) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ d ∈ Icc (β^2/2) (β^2),
      ∀ μ : Paper.ParisiMeasure,
        Paper.parisiCDFDistance μ (parisiMinimizer β 0)+|d-β^2| ≤ ε →
        ∀ q ∈ Icc (0:ℝ) 1, c ≤ weight d μ q := by
  obtain ⟨K,hK,h⟩ := curvatureMoments_window_stability β hβ
  let ν := parisiMinimizer β 0
  obtain ⟨q0,_,hm,hmin⟩ := currentScalarXi_positive_minimum β hβ.ne' ν
  let m := quotientDenominator β ν q0
  refine ⟨m/(2*K),β^4*m/4,by positivity,by positivity,?_⟩
  intro d hd μ hclose q hq
  have heq : actualScalarCurvatureB (β^2) ν q = quotientDenominator β ν q :=
    (equilibrium_curvature_parts hβ q).2
  have hdiff := (h d hd μ ν q hq).2
  have hδ := mul_le_mul_of_nonneg_left hclose hK.le
  have hproduct : K*(m/(2*K)) = m/2 := by field_simp
  rw [hproduct] at hδ
  rw [heq] at hdiff
  have hb : m/2 ≤ actualScalarCurvatureB d μ q := by
    linarith only [(abs_le.mp hdiff).1,hδ,hmin q hq]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ β^2/2) hd.1 2
  unfold weight
  change β^4*m/4 ≤ 2*d^2*actualScalarCurvatureB d μ q
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    hb (by positivity : 0 ≤ m/2) (by positivity : 0 ≤ 2*d^2)
  convert hmul using 1
  ring

end
end SKSharp.Scalar
