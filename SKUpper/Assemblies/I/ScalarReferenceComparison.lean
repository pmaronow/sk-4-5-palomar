module
public import SKUpper.Statements.I.ScalarReferenceComparison
import QuantitativeFollowup.ScalarReferenceMultiplier
import QuantitativeFollowup.ScalarRootDensityMeasure
import QuantitativeFollowup.ScalarDensity
import FRSB.TerminalOverlap
import FRSB.GammaPrime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace SKUpper

theorem scalarReferenceComparisonReferenceSupport :
    ScalarReferenceComparisonReferenceSupportStatement := by
  intro β hβ
  let μ := scalarReference β
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hmin : FRSB.IsParisiMinimizer β 0 μ := FRSB.isParisiMinimizer_selected β 0
  obtain ⟨q, hq, hs, hk, ht, _⟩ :=
    QuantitativeFollowup.scalar_reference_multiplier β hβ μ hmin
  obtain ⟨L, hL, hinc⟩ :=
    QuantitativeFollowup.scalar_cdf_increment_bound β hβ₀.ne' μ hmin q hq hs
  obtain ⟨k, r₀, r, hk₀, hr₀, hr₁, _, hgrow, _⟩ :=
    QuantitativeFollowup.scalar_root_density_measure_lower β hβ
  have hzero : Paper.parisiCDF μ 0 = 0 := by
    rw [FRSB.parisiCDF_eq_momentQuotient_on_support_interval β hβ₀.ne' μ
      hmin q hq.1 hq.2.le hs 0 ⟨le_rfl, hq.1⟩, FRSB.momentQuotient_initial_zero]
  have hr : 0 < min r₀ (q / 2) := lt_min hr₀ (half_pos hq.1)
  refine ⟨q, min r₀ (q / 2), k / β, max (k / β) L, hq,
    ⟨hr, (min_le_left _ _).trans hr₁.le⟩, div_pos hk₀ hβ₀, le_max_left _ _, hs,
    ?_, ?_, FRSB.parisiMeasure_no_atom_zero_of_support_interval β hβ₀.ne' μ
      hmin q hq.1 hq.2.le hs, ?_, ?_⟩
  · intro p hp
    have hps : p ∈ FRSB.parisiSupport μ := by rw [hs]; exact hp
    obtain ⟨x, hx, rfl⟩ := hps
    exact ⟨FRSB.Gamma_eq_overlap_of_support β hβ₀.ne' μ hmin x hx, hk x hp⟩
  · intro p hp
    refine ⟨FRSB.parisiCDF_eq_one_above_support μ ?_ hp.1, ht p hp⟩
    intro x hx
    rw [hs] at hx
    exact hx.2
  · intro p hp
    have hg := hgrow p ⟨hp.1, hp.2.trans (min_le_left _ _)⟩
    have hpq : p < q := (hp.2.trans (min_le_right _ _)).trans_lt (half_lt_self hq.1)
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_le_iff₀ hβ₀]
      simpa only [mul_comm] using hg
    · have hle : Paper.parisiCDF μ p ≤ L * p := by
        rcases eq_or_lt_of_le hp.1 with h | h
        · rw [← h, hzero, mul_zero]
        · simpa only [hzero, sub_zero] using hinc 0 p le_rfl h hpq
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.1)
  · intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with h | h
    · subst y
      simp
    · exact (hinc x y hx h hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy))

theorem scalarReferenceGrowth_of_deps :
    ScalarReferenceComparisonReferenceSupportStatement → ScalarReferenceGrowthStatement := by
  intro h β hβ
  obtain ⟨q, r, c, C, hq, hr, hc, hcC, _, _, _, hzero, hroot, hinc⟩ := h β hβ
  have hzeroCDF : Paper.parisiCDF (scalarReference β) 0 = 0 := by
    have hset : {x : Level | (x : ℝ) ≤ 0} = {0} := by
      ext x
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · intro hx
        exact Subtype.ext (le_antisymm hx x.property.1)
      · rintro rfl
        exact le_rfl
    unfold Paper.parisiCDF
    rw [hset, hzero, ENNReal.toReal_zero]
  refine ⟨c * r, max 1 (max C q⁻¹), mul_pos hc hr.1, le_max_left _ _, ?_⟩
  intro p hp
  constructor
  · by_cases hpr : p ≤ r
    · have hcr : c * r ≤ c := mul_le_of_le_one_right hc.le hr.2
      exact (mul_le_mul_of_nonneg_right hcr hp.1).trans (hroot p ⟨hp.1, hpr⟩).1
    · have hcr : c * r * p ≤ c * r :=
        mul_le_of_le_one_right (mul_nonneg hc.le hr.1.le) hp.2
      exact hcr.trans ((hroot r ⟨hr.1.le, le_rfl⟩).1.trans
        (Paper.parisiCDF_monotone _ (le_of_not_ge hpr)))
  · by_cases hpq : p < q
    · have hle := hinc 0 p le_rfl hp.1 hpq
      rw [hzeroCDF, sub_zero, sub_zero] at hle
      exact hle.trans
        (mul_le_mul_of_nonneg_right
          ((le_max_left C q⁻¹).trans (le_max_right 1 _)) hp.1)
    · have hle : 1 ≤ q⁻¹ * p := by
        rw [← div_eq_inv_mul, le_div_iff₀ hq.1, one_mul]
        exact le_of_not_gt hpq
      exact (Paper.parisiCDF_le_one _ _).trans (hle.trans
        (mul_le_mul_of_nonneg_right
          ((le_max_right C q⁻¹).trans (le_max_right 1 _)) hp.1))

theorem scalarExcess_nonneg (β : ℝ) (μ : Paper.ParisiMeasure) :
    0 ≤ scalarExcess β μ := by
  rw [scalarExcess, ← FRSB.parisiMinimizer_value]
  exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 μ)

theorem scalarReferenceComparisonPhysicalRootWidth_of_deps :
    ScalarReferenceComparisonRootInterpolationStatement →
      ScalarReferenceComparisonPhysicalRootWidthStatement := by
  intro h β hβ
  obtain ⟨C, hC, hroot⟩ := h β hβ
  refine ⟨2 * C, by positivity, ?_⟩
  intro μ
  have hΩ : 0 ≤ rootWidthTerm β μ := le_min zero_le_one (Real.rpow_nonneg (scalarExcess_nonneg β μ) _)
  constructor
  · intro r hr
    let q := QuantitativeFollowup.parisiQuantile μ r
    have hqrange : q ∈ Icc (0 : ℝ) 1 := QuantitativeFollowup.parisiQuantile_mem μ r
    have hΩr := add_nonneg hr.1.le hΩ
    change q ≤ 2 * C * (r + rootWidthTerm β μ)
    have hbound : q ≤ C * (r + rootWidthTerm β μ) := by
      by_contra! hq
      let p := (q + C * (r + rootWidthTerm β μ)) / 2
      have hp : p ∈ Icc (0 : ℝ) 1 := by
        constructor <;> dsimp only [p]
        · exact div_nonneg (add_nonneg hqrange.1 (mul_nonneg hC.le hΩr)) (by norm_num)
        · linarith [hqrange.2]
      have hpq : p < q := by dsimp only [p]; linarith
      have hpr : Paper.parisiCDF μ p < r := by
        apply lt_of_not_ge
        rw [← QuantitativeFollowup.quantileLevel_eq ⟨hr.1.le, hr.2.le⟩]
        exact fun hp' => not_le_of_gt hpq
          ((QuantitativeFollowup.parisiQuantile_le_iff μ r p hp).mpr hp')
      have hple := (hroot μ p hp).2.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left hpr.le _) hC.le)
      dsimp only [p] at hple
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hΩr)
  · intro v hv η _ hband
    have hcarry : ∀ᵐ p : Level ∂η, (p : ℝ) ≤ 2 * C * (v + rootWidthTerm β μ) := by
      filter_upwards [hband] with p hp
      have h₁ := (hroot μ p p.property).2
      have h₂ : C * (Paper.parisiCDF μ p + rootWidthTerm β μ) ≤
          2 * C * (v + rootWidthTerm β μ) := by
        calc
          _ ≤ C * ((2 * v) + rootWidthTerm β μ) :=
            mul_le_mul_of_nonneg_left (add_le_add_left hp.2 _) hC.le
          _ ≤ 2 * C * (v + rootWidthTerm β μ) := by nlinarith [mul_nonneg hC.le hΩ]
      exact h₁.trans h₂
    have hsupp := η.support_subset_of_isClosed
      (isClosed_Iic.preimage (continuous_subtype_val : Continuous (Subtype.val : Level → ℝ))) hcarry
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    change dist (x : ℝ) (y : ℝ) ≤ _
    rw [Real.dist_eq, abs_le]
    have hxbound : (x : ℝ) ≤ 2 * C * (v + rootWidthTerm β μ) := hsupp hx
    have hybound : (y : ℝ) ≤ 2 * C * (v + rootWidthTerm β μ) := hsupp hy
    exact ⟨by linarith [x.property.1], by linarith [y.property.1]⟩

theorem scalarReferenceShiftFourthMoment_of_deps :
    ScalarReferenceControlTaylorStatement → ScalarReferenceWeightedLeftSumLimitStatement →
      ScalarReferenceWeightedLeftSumFourthStatement → ScalarReferenceShiftFourthMomentStatement := by
  intro hControl hLimit hFourth β hβ μ
  let P := Paper.canonicalBrownianMeasure
  let Z := scalarReferenceControlShift β μ
  have hb : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  let S := scalarReferenceWeightedLeftSum β hb μ
  let clock := scalarReferenceWeightedClock β μ
  obtain ⟨hSZ, hClock⟩ := hLimit β hβ hb μ
  obtain ⟨n, hn, hAE⟩ := hSZ.exists_seq_tendsto_ae
  have hf (i : ℕ) : Integrable (fun ω => (S (n i) ω)^4) P :=
    (hFourth β hβ hb μ (n i)).1
  have hZ : Integrable (fun ω => (Z ω)^4) P := by
    have hM := aestronglyMeasurable_of_tendsto_ae atTop
      (fun i => (hf i).aestronglyMeasurable) (hAE.mono fun ω hw => hw.pow 4)
    apply (integrable_const (1 : ℝ)).mono' hM
    exact .of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Even.pow_abs (show Even 4 by decide)] using
        pow_le_one₀ (n := 4) (abs_nonneg _) ((hControl β hβ μ).2.1 ω)
  refine ⟨hZ, ?_⟩
  have hZnonneg : 0 ≤ᵐ[P] (fun ω => (Z ω)^4) := .of_forall fun _ => by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hZ hZnonneg]
  let f (i : ℕ) := fun ω => ENNReal.ofReal ((S (n i) ω)^4)
  let B (i : ℕ) := ENNReal.ofReal (6 * β ^ 4 * (clock (n i))^2)
  have hB : Tendsto B atTop
      (𝓝 (ENNReal.ofReal (6 * β ^ 4 * scalarReferencePrimitiveEnergy β μ ^ 2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hClock.comp hn.tendsto_atTop).pow 2).const_mul _)
  have hmeas (i : ℕ) : AEMeasurable (f i) P :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf i).aemeasurable
  have hbound (i : ℕ) : (∫⁻ ω, f i ω ∂P) ≤ B i := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hf i) (.of_forall fun _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (hFourth β hβ hb μ (n i)).2
  calc
    _ = ∫⁻ ω, liminf (fun i => f i ω) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with ω hw
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw.pow 4)).liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ ω, f i ω ∂P) atTop := lintegral_liminf_le' hmeas
    _ ≤ liminf B atTop := liminf_le_liminf (.of_forall hbound)
    _ = _ := hB.liminf_eq

theorem scalarReferenceMultiplierLower : ScalarReferenceMultiplierLowerStatement := by
  intro β hβ
  have hb : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, le_rfl, zero_le_one⟩ (FRSB.continuousOn_GammaPrime β hb (scalarReference β))
  exact ⟨FRSB.GammaPrime β (scalarReference β) p, FRSB.GammaPrime_pos β hb _ hp, hmin⟩

theorem scalarReferenceComparison_of_deps :
    ScalarReferenceComparisonReferenceSupportStatement →
      ScalarReferenceComparisonPrimitiveCoercivityStatement →
      ScalarReferenceComparisonRootInterpolationStatement →
      ScalarReferenceComparisonPhysicalRootWidthStatement →
      ScalarReferenceComparisonReferenceRootWidthStatement →
      ScalarReferenceComparisonStatement := by
  intro hSupport hPrimitive hRoot hWidth hSmoothing
  refine ⟨hSupport, ?_⟩
  intro β hβ
  obtain ⟨Cp, hp, hP⟩ := hPrimitive β hβ
  obtain ⟨Cr, hr, hR⟩ := hRoot β hβ
  obtain ⟨Cw, hw, hW⟩ := hWidth β hβ
  obtain ⟨Cs, hs, hS⟩ := hSmoothing β hβ
  let C := Cp + Cr + Cw + Cs
  have hpC : Cp ≤ C := by dsimp [C]; linarith
  have hrC : Cr ≤ C := by dsimp [C]; linarith
  have hwC : Cw ≤ C := by dsimp [C]; linarith
  have hsC : Cs ≤ C := by dsimp [C]; linarith
  refine ⟨C, hp.trans_le hpC, ?_⟩
  intro μ
  have hE := scalarExcess_nonneg β μ
  have hΩ : 0 ≤ rootWidthTerm β μ := le_min zero_le_one (Real.rpow_nonneg hE _)
  refine ⟨(hP μ).trans (mul_le_mul_of_nonneg_right hpC hE), ?_, ?_,
    (hS μ).trans (mul_le_mul_of_nonneg_right hsC (Real.rpow_nonneg hE _)), ?_⟩
  · intro p hp
    obtain ⟨hl, hu⟩ := hR μ p hp
    exact ⟨hl.trans (mul_le_mul_of_nonneg_right hrC (add_nonneg hp.1 hΩ)),
      hu.trans (mul_le_mul_of_nonneg_right hrC (add_nonneg (Paper.parisiCDF_nonneg _ _) hΩ))⟩
  · intro r hr
    exact ((hW μ).1 r hr).trans (mul_le_mul_of_nonneg_right hwC (add_nonneg hr.1.le hΩ))
  · intro v hv η hη hband
    exact ((hW μ).2 v hv η hη hband).trans
      (mul_le_mul_of_nonneg_right hwC (add_nonneg hv.le hΩ))

end SKUpper
