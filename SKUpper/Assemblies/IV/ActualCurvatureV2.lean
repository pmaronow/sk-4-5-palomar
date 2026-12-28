module
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import SKUpper.Assemblies.IV.ActualCurvatureNativeMomentV2
public import SKUpper.Statements.IV.ActualCurvatureV2
public import FRSB.FullSupport

public section

open Set

namespace SKUpper

theorem actualCurvatureLowerRootV2_of_deps :
    ActualCurvatureNativeThirdMomentLowerV2Statement →
    ActualCurvatureRightCurvatureTraceStatement →
    ActualCurvatureMomentBoundsStatement →
    ActualCurvatureLowerRootCurvatureV2Statement := by
  intro native trace moments β hβ
  obtain ⟨q, hq, hSupport⟩ := FRSB.selected_minimizer_full_support β hβ
  obtain ⟨L, hL, lower⟩ := native β hβ
  obtain ⟨_, _, upper⟩ := moments β hβ
  have hβ0 : 0 < β := by linarith
  have hβ4 : 0 < β^4 := by positivity
  refine ⟨q, hq, hSupport, β^4/4 * L, 2*β^4, by positivity, by positivity, ?_⟩
  intro d hd μ p hp
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) < 1 := by
    have := hp.trans (min_le_left ..)
    linarith [hq.2]
  have hA := lower d hd μ p ⟨hp0, hp.trans (min_le_right ..)⟩
  have hB := (upper d hd μ p p.property).2.2.2
  have ha := Paper.parisiCDF_nonneg μ p
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ β^2/2).trans hd.1
  have hdLow : β^4/4 ≤ d^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ β^2/2) hd0).mpr hd.1
    nlinarith
  have hdHigh : d^2 ≤ β^4 := by
    have h := (sq_le_sq₀ hd0 (sq_nonneg β)).mpr hd.2
    nlinarith
  have hPositivePart : (β^4/4 * L) * (p : ℝ) ≤ d^2 * actualScalarCurvatureA d μ p := by
    calc
      _ = (β^4/4) * (L * (p : ℝ)) := by ring
      _ ≤ d^2 * (L * (p : ℝ)) := mul_le_mul_of_nonneg_right hdLow (mul_nonneg hL.le hp0)
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (sq_nonneg d)
  have hNegativePart : d^2 * (2 * Paper.parisiCDF μ p * actualScalarCurvatureB d μ p) ≤
      (2*β^4) * Paper.parisiCDF μ p := by
    have hTwoCDF : 0 ≤ 2 * Paper.parisiCDF μ p := by positivity
    calc
      _ ≤ d^2 * (2 * Paper.parisiCDF μ p * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hTwoCDF) (sq_nonneg d)
      _ = d^2 * (2 * Paper.parisiCDF μ p) := by ring
      _ ≤ β^4 * (2 * Paper.parisiCDF μ p) := mul_le_mul_of_nonneg_right hdHigh hTwoCDF
      _ = _ := by ring
  rw [(trace β hβ d hd μ).1 p hp1 |>.2, actualScalarCurvatureSource, mul_sub]
  exact sub_le_sub hPositivePart hNegativePart

theorem actualCurvatureLowerRoot_of_v2 :
    ActualCurvatureLowerRootCurvatureV2Statement → ActualCurvatureLowerRootCurvatureStatement := by
  intro revised β hβ
  obtain ⟨q, hq, hSupport, c, C, hc, hC, estimate⟩ := revised β hβ
  have hβ0 : 0 < β := by linarith
  let r := min (q/2) (1 / (64 * β ^ 2))
  have hr : r ∈ Ioo (0:ℝ) q := by
    refine ⟨lt_min (by linarith [hq.1]) (by positivity), ?_⟩
    exact lt_of_le_of_lt (min_le_left ..) (by linarith [hq.1])
  exact ⟨q, hq, hSupport, r, hr, c, C, 1, hc, hC, by norm_num,
    fun d hd μ _ p hp => estimate d hd μ p hp⟩

theorem actualCurvatureLowerRootNativeV2 :
    ActualCurvatureRightCurvatureTraceStatement → ActualCurvatureMomentBoundsStatement →
    ActualCurvatureLowerRootCurvatureV2Statement :=
  actualCurvatureLowerRootV2_of_deps actualCurvatureThirdMomentLowerV2

theorem actualCurvatureLowerRootNative_of_deps :
    ActualCurvatureRightCurvatureTraceStatement → ActualCurvatureMomentBoundsStatement →
    ActualCurvatureLowerRootCurvatureStatement :=
  fun trace moments => actualCurvatureLowerRoot_of_v2 (actualCurvatureLowerRootNativeV2 trace moments)

theorem actualCurvatureV2_of_deps :
    ActualCurvatureRightCurvatureTraceStatement → ActualCurvatureMomentBoundsStatement →
    ActualCurvatureNearCurvatureVariationStatement → ActualCurvatureV2Statement :=
  fun trace moments variation =>
    ⟨actualCurvatureActualSpeedJets, actualCurvatureCurvatureInterval, trace,
      actualCurvatureLowerRootNativeV2 trace moments, variation⟩

theorem actualCurvature_of_v2 :
    ActualCurvatureV2Statement → ActualCurvatureStatement :=
  fun ⟨jets, interval, trace, root, variation⟩ =>
    ⟨jets, interval, trace, actualCurvatureLowerRoot_of_v2 root, variation⟩

end SKUpper
