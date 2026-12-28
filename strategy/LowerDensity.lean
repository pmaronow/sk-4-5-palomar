module
public import LowerDensityGaps
public import FRSB.GammaHigher
public import QuantitativeFollowup.ScalarRootGrowth

@[expose] public section

open Set MeasureTheory ProbabilityTheory FRSB QuantitativeFollowup
open scoped Topology
namespace SKSharp.LowerDensity
noncomputable section

private theorem support_GammaSecond_zero {β : ℝ} (hβ : β ≠ 0) (J : Core β) {s : ℝ}
    (hs : s ∈ Ico 0 J.q) : GammaSecond β (parisiMinimizer β 0) s = 0 := by
  let μ := parisiMinimizer β 0
  have hc := parisiCDF_eq_momentQuotient_on_support_interval β hβ μ
    (isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support s hs
  have hD : 0 < quotientDenominator β μ s :=
    quotientDenominator_pos β hβ μ s ⟨hs.1,hs.2.le.trans J.top.2.le⟩
  unfold GammaSecond
  rw [show Paper.parisiCDF μ s = _ from hc]
  unfold momentQuotient
  field_simp
  ring

private theorem density_eq_source_mul {β : ℝ} (hβ : β ≠ 0)
    (J : Core β) {s : ℝ} (hs : s ∈ Ioo 0 J.q) (ht : s ∈ Ioc (0:ℝ) 1) :
    let μ := parisiMinimizer β 0
    density β J.q s * quotientDenominator β μ s =
      ∫ x, bridgeCrossingThirdSource β μ s x
        ∂crossingWeightLaw (bridgeCrossingWeight β μ s ht) := by
  let μ := parisiMinimizer β 0
  have hmin := isParisiMinimizer_selected β 0
  have he := parisiCDF_eq_momentQuotient_on_support_interval β hβ μ hmin
    J.q J.top.1 J.top.2.le J.support s ⟨hs.1.le,hs.2⟩
  change density β J.q s * quotientDenominator β μ s =
    ∫ x, bridgeCrossingThirdSource β μ s x ∂crossingWeightLaw (bridgeCrossingWeight β μ s ht)
  have hG := GammaPrime_eq_one_on_support_interval β hβ μ hmin
    J.q J.top.1 J.top.2.le J.support s (Ioo_subset_Icc_self hs)
  have hD : 0 < quotientDenominator β μ s :=
    quotientDenominator_pos β hβ μ s ⟨ht.1.le,ht.2⟩
  rw [integral_crossingThirdSource_eq_GammaThird β hβ μ s ht,
    crossingWeightMass_bridge_eq_curvatureMoment2 β hβ μ s ht,
    GammaThird_eq_integral,he]
  unfold density
  rw [parisiSmoothDensity_eq_expectation_formula_of_support_interval β hβ μ hmin
    J.q J.top.1 J.top.2.le J.support s (Ioo_subset_Icc_self hs)]
  have hD' : quotientDenominator β μ s = ∫ ω, C β μ s ω ^ 3 ∂Paper.canonicalBrownianMeasure := by
    simp only [quotientDenominator,quotientDenominatorPolynomial,moment_X_pow]
  have hM : β^2 * curvatureMoment2 β μ s = 1 := hG
  have hden : 2*β^6*curvatureMoment2 β μ s = 2*β^4 := by
    calc
      _ = 2*β^4*(β^2*curvatureMoment2 β μ s) := by ring
      _ = _ := by rw [hM,mul_one]
  rw [hden,← hD']
  change β^2 * (∫ ω, A β μ s ω ^ 2 - _ + _ ∂Paper.canonicalBrownianMeasure) /
       (2 * quotientDenominator β μ s) * quotientDenominator β μ s =
    β^6 * (∫ ω, A β μ s ω ^ 2 - _ + _ ∂Paper.canonicalBrownianMeasure) / (2*β^4)
  field_simp
  ring_nf
  apply integral_congr_ae
  exact .of_forall fun ω => by ring

private theorem quotientDenominator_le_one {β : ℝ} (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : quotientDenominator β μ s ≤ 1 := by
  rw [quotientDenominator,quotientDenominatorPolynomial,moment_X_pow,←
    show (∫ _ : FRSB.BrownianSample, (1:ℝ) ∂Paper.canonicalBrownianMeasure) = 1 by simp]
  apply integral_mono_ae (integrable_jetProcess_pow β hβ μ 1 3 hs) (integrable_const _)
  exact .of_forall fun ω => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_C_le_one β μ s ω) 3
    have hp := le_abs_self (C β μ s ω ^ 3)
    rw [abs_pow,← Real.norm_eq_abs] at hp
    exact hp.trans (h.trans_eq (one_pow _))

private theorem mass_pos_on_support {β : ℝ} (hb : 0 < β) (J : Core β) :
    ∀ s ∈ Ioo 0 J.q, 0 < equilibrium β s := by
  obtain ⟨k,T,hk,hT,hbound⟩ := scalar_minimizer_cdf_linear_lower β hb _
    (isParisiMinimizer_selected β 0) J.q J.top J.support
  intro s hs
  let u := min s T
  have hu : 0 < u := lt_min hs.1 hT.1
  have hed : 0 < equilibrium β u := pos_of_mul_pos_right
    ((mul_pos hk hu).trans_le (hbound u ⟨hu.le,min_le_right _ _⟩)) hb.le
  exact hed.trans_le (Paper.parisiCDF_monotone _ (min_le_left _ _))

private theorem upper_support_lower {β : ℝ} (hβ : β ≠ 0) (J : Core β) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Ico J.a J.q, κ ≤ density β J.q s := by
  let μ := parisiMinimizer β 0
  obtain ⟨c,hc,hφ⟩ := phi_gap hβ J
  let d := 2*((β^2)⁻¹)^2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨A,hA,hAmin⟩ := bridge_mass_lower (c := 1/2) hβ μ J.start J.top.2.le le_rfl
  obtain ⟨B,hB,hBmin⟩ := bridge_mass_lower (c := 5/2) hβ μ J.start J.top.2.le (by norm_num)
  refine ⟨c*d*(A*B)/4,by positivity,?_⟩
  intro s hs
  have ht : s ∈ Ioc (0:ℝ) 1 := ⟨J.start.trans_le hs.1,hs.2.le.trans J.top.2.le⟩
  let w := bridgeCrossingWeight β μ s ht
  let P := crossingWeightLaw w
  let Φ := fun x => actualCrossingPhi β μ (Paper.parisiCDF μ s) (s,x)
  let K := bridgeCrossingK β μ s ht
  let H := fun x => backwardH β μ (Paper.parisiCDF μ s) (s,x)
  let Ψ := bridgeCrossingPsi β μ s ht
  have : IsProbabilityMeasure P := crossingWeightLaw_isProbability w
    (bridgeCrossingWeight_integrable β hβ μ s ht) (fun x _ => bridgeCrossingWeight_pos β hβ μ s ht x)
  have hm : 0 < Paper.parisiCDF μ s := J.mass.trans_le (Paper.parisiCDF_monotone μ hs.1)
  have hΦ : MonotoneOn Φ (Ici 0) :=
    (actualCrossingPhi_strictMonoOn β hβ μ s ⟨ht.1.le,ht.2⟩ hm).monotoneOn
  have hK : MonotoneOn K (Ici 0) := (bridgeCrossingK_strictMonoOn β hβ μ s ht).monotoneOn
  have hΦ' : c ≤ Φ 2 - Φ 1 := hφ s (Ico_subset_Icc_self hs)
  have hK' : d ≤ K 2 - K 1 := bridgeK_gap hβ μ s ht
  have hgaps (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (2:ℝ) 3) :
      c ≤ Φ y - Φ x ∧ d ≤ K y - K x := by
    have hgap (f : ℝ → ℝ) (hf : MonotoneOn f (Ici 0)) : f 2-f 1 ≤ f y-f x := by
      exact sub_le_sub (hf (show (2:ℝ) ∈ Ici 0 by norm_num)
        ((show (0:ℝ) ≤ 2 by norm_num).trans hy.1) hy.1)
        (hf hx.1 zero_le_one hx.2)
    exact ⟨hΦ'.trans (hgap Φ hΦ),hK'.trans (hgap K hK)⟩
  have hc1 : (c*d)*(P.real (Icc 0 1)*P.real (Icc 2 3))/2 ≤ crossingCovariance P Φ K :=
    covarianceLower P Φ K (integrable_bridgeCrossingPhi β hβ μ s ht)
      (integrable_bridgeCrossingK β hβ μ s ht) (integrable_bridgeCrossingPhi_mul_K β hβ μ s ht)
      (crossingWeightLaw_halfLine w) hΦ hK measurableSet_Icc measurableSet_Icc hc.le hd.le hgaps
  have hleft : A ≤ P.real (Icc 0 1) := by
    convert hAmin s (Ico_subset_Icc_self hs) ht using 2
    all_goals norm_num
  have hright : B ≤ P.real (Icc 2 3) := by
    convert hBmin s (Ico_subset_Icc_self hs) ht using 2
    all_goals norm_num
  have hc2 : (c*d)*(A*B)/2 ≤ crossingCovariance P Φ K :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hleft hright hB.le (hA.le.trans hleft)) (mul_nonneg hc.le hd.le)) (by norm_num)).trans hc1
  have hHP : 0 ≤ crossingCovariance P H Ψ :=
    crossingCovariance_nonneg P H Ψ (integrable_bridgeCrossingH β hβ μ s ht)
      (integrable_bridgeCrossingPsi β hβ μ s ht) (integrable_bridgeCrossingH_mul_Psi β hβ μ s ht)
      (crossingWeightLaw_halfLine w) (actualCrossingH_monotoneOn β hβ μ s ⟨ht.1.le,ht.2⟩)
      (bridgeCrossingPsi_strictMonoOn β hβ μ s ht hm).monotoneOn
  have hzero : (∫ x, Φ x ∂P) = 0 := by
    exact (integral_crossingPhi_eq_GammaSecond β hβ μ s ht).trans
      (by rw [support_GammaSecond_zero hβ J ⟨ht.1.le,hs.2⟩,zero_div])
  have hψ : (∫ x, Ψ x ∂P) = 0 := by
    have h := bridge_crossing_centering β hβ μ s ht
    change (∫ x, Ψ x ∂P) = -(∫ x, Φ x ∂P) at h
    rwa [hzero,neg_zero] at h
  have hsrc := bridge_crossing_third_source_expectation β hβ μ s ht
  have hadd := integral_add ((integrable_bridgeCrossingPhi_mul_K β hβ μ s ht).div_const 2)
    (integrable_bridgeCrossingH_mul_Psi β hβ μ s ht)
  rw [hadd,integral_div] at hsrc
  unfold crossingCovariance at hc2 hHP
  rw [hzero,zero_mul,sub_zero] at hc2
  rw [hψ,mul_zero,sub_zero] at hHP
  have hl : c*d*(A*B)/4 ≤ ∫ x, bridgeCrossingThirdSource β μ s x ∂P := by
    rw [hsrc]
    linarith only [hc2,hHP]
  have hs' : s ∈ Ioo (0:ℝ) J.q := ⟨ht.1,hs.2⟩
  have hden := quotientDenominator_pos β hβ μ s ⟨ht.1.le,ht.2⟩
  rw [← density_eq_source_mul hβ J hs' ht] at hl
  have hpos : 0 ≤ density β J.q s := le_of_lt (pos_of_mul_pos_left
    ((show 0 < c*d*(A*B)/4 by positivity).trans_le hl) hden.le)
  exact hl.trans (mul_le_of_le_one_right hpos (quotientDenominator_le_one hβ μ ⟨ht.1.le,ht.2⟩))

theorem uniform_lower {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ Icc 0 J.q, k ≤ density β J.q s := by
  let μ := parisiMinimizer β 0
  have hb := zero_lt_one.trans hβ
  have hmin := isParisiMinimizer_selected β 0
  have hcont : ContinuousOn (density β J.q) (Icc 0 J.q) :=
    (parisiSmoothDensity_regular_of_support_interval β hb.ne' μ hmin J.q J.top.1
      J.top.2.le J.support).1.continuousOn
  obtain ⟨k₁,hk₁,h₁⟩ := upper_support_lower hb.ne' J
  have hq : J.a < J.q := J.width.trans J.interior
  have hclosed : IsClosed {s | s ∈ Icc 0 J.q ∧ k₁ ≤ density β J.q s} :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (t := Ici k₁) isClosed_Ici
  have h₁' : Icc J.a J.q ⊆ {s | s ∈ Icc 0 J.q ∧ k₁ ≤ density β J.q s} := by
    rw [← closure_Ico hq.ne]
    exact closure_minimal (fun s hs => ⟨⟨J.start.le.trans hs.1,hs.2.le⟩,h₁ s hs⟩) hclosed
  have hp (s : ℝ) (hs : s ∈ Icc 0 J.a) : 0 < density β J.q s := by
    rcases hs.1.eq_or_lt with h|h
    · subst s
      exact scalar_minimizer_root_density_pos β hb μ hmin J.q J.top J.support
    have hs' : s ∈ Ioo (0:ℝ) J.q := ⟨h,hs.2.trans_lt hq⟩
    have ht : s ∈ Ioc (0:ℝ) 1 := ⟨h,hs'.2.le.trans J.top.2.le⟩
    have hthird := GammaThird_pos_of_GammaSecond_zero β hb.ne' μ s ht
      (mass_pos_on_support hb J s hs') (support_GammaSecond_zero hb.ne' J ⟨h.le,hs'.2⟩)
    have he : density β J.q s * quotientDenominator β μ s =
        ∫ x, bridgeCrossingThirdSource β μ s x ∂crossingWeightLaw (bridgeCrossingWeight β μ s ht) :=
      density_eq_source_mul hb.ne' J hs' ht
    rw [integral_crossingThirdSource_eq_GammaThird β hb.ne' μ s ht,
      crossingWeightMass_bridge_eq_curvatureMoment2 β hb.ne' μ s ht] at he
    apply pos_of_mul_pos_left _ (quotientDenominator_pos β hb.ne' μ s ⟨ht.1.le,ht.2⟩).le
    rw [he]
    exact div_pos hthird (mul_pos (by positivity) (curvatureMoment2_pos β hb.ne' μ ⟨ht.1.le,ht.2⟩))
  obtain ⟨k₀,hk₀,h₀⟩ := isCompact_Icc.exists_forall_le'
    (hcont.mono (Icc_subset_Icc le_rfl hq.le)) hp
  refine ⟨min k₀ k₁,lt_min hk₀ hk₁,?_⟩
  intro s hs
  rcases le_total s J.a with h|h
  · exact (min_le_left _ _).trans (h₀ s ⟨hs.1,h⟩)
  · exact (min_le_right _ _).trans (h₁' ⟨h,hs.2⟩).2

end
end SKSharp.LowerDensity
