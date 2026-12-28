module
public import SKUpper.Statements.I.TwoTiltComparison
public import QuantitativeFollowup.FoundationScalarTrialConstants
public import QuantitativePaper.GroundQuantitativePassage
public import QuantitativePaper.UniformEnergyVarianceLower
public import QuantitativePaper.VectorInterpolationMinimumEndpoints
public import QuantitativePaper.ShortVarianceMeanUniform
import QuantitativePaper.CompletedEnergyLaplaceLimit
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper
namespace SKUpper

private theorem completedEnergy_convex (N : ℕ) (hN : 0 < N) (β : ℝ) (hβ : 0 < β) :
    ConvexOn ℝ univ (completedEnergyLaplace N β) := by
  have hmoment := (QuantitativeFollowup.convexOn_normalizedEnergyMoment N β hβ).smul
    (show 0 ≤ (N : ℝ)⁻¹ by positivity)
  have haffine := (convexOn_id (convex_univ : Convex ℝ (univ : Set ℝ))).smul
    (show 0 ≤ (4 * (N : ℝ))⁻¹ by positivity)
  convert hmoment.add haffine using 1
  funext tilt
  rw [completedEnergyLaplace_eq_normalized N hN β tilt]
  simp only [Pi.add_apply, id_eq, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem completedEnergy_zero_le (N : ℕ) (hN : 0 < N) (β tilt : ℝ) (htilt : 0 < tilt) :
    completedEnergyLaplace N β 0 ≤ completedEnergyLaplace N β tilt := by
  have hX : Integrable (fun g => tilt * energyFreeEnergy N β g) (couplingLaw N) :=
    (memLp_two_energyFreeEnergy N β).integrable (by norm_num) |>.const_mul tilt
  have hexp := integrable_exp_energyFreeEnergy N β tilt
  have hJensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    (isClosed_univ : IsClosed (univ : Set ℝ)) (ae_of_all _ fun _ => mem_univ _) hX hexp
  have hlog := (Real.le_log_iff_exp_le (mgf_pos hexp)).2 hJensen
  rw [integral_const_mul] at hlog
  have huncompleted :
      (∫ g, energyFreeEnergy N β g ∂couplingLaw N) ≤ normalizedEnergyMoment N β tilt := by
    rw [normalizedEnergyMoment_of_ne N β htilt.ne', le_div_iff₀ htilt]
    simpa only [mgf, mul_comm] using hlog
  rw [completedEnergyLaplace_eq_normalized N hN β 0, completedEnergyLaplace_eq_normalized N hN β tilt,
    normalizedEnergyMoment_zero, zero_div, add_zero]
  exact (div_le_div_of_nonneg_right huncompleted (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

private theorem scalar_clipping (β : ℝ) (hβ : 1 < β) :
    ∃ tilt₀ C : ℝ, ScalarClipping β tilt₀ C := by
  obtain ⟨C, tilt₀, hC, htilt₀, htilt₀β, htrial⟩ :=
    QuantitativeFollowup.foundation_scalar_trial_constants β hβ
  refine ⟨tilt₀, C, zero_lt_one.trans_le hC, htilt₀.1, htilt₀β, ?_⟩
  intro tilt htilt
  obtain ⟨_, _, hlo, hmid, hhi⟩ := htrial _ (FRSB.isParisiMinimizer_selected β 0) tilt htilt
  have hu := hmid.trans hhi
  change 0 ≤ scalarEnergyValue β tilt - scalarEnergyValue β 0 at hlo
  change scalarEnergyValue β tilt - scalarEnergyValue β 0 ≤ C * tilt^5 at hu
  simpa only [scalarEnergyValue, zero_div] using
    And.intro (sub_nonneg.mp hlo) (sub_le_iff_le_add'.mp hu)

private theorem energyError_eq_fieldGap (N : ℕ) (hN : 0 < N) (β tilt : ℝ)
    (hβ : β ≠ 0) (hs : tilt / β ∈ Ioo (0 : ℝ) 1) :
    energyComparisonError N β tilt =
      (fieldMinimum N β 1 (tilt / β) - fieldMinimum N β 0 (tilt / β)) / β := by
  rw [energyComparisonError_eq_fractional_gap N β tilt hβ]
  unfold fieldMinimum
  rw [sub_self, sub_zero, vectorInterpolationMinimum_endpoint_gap N hN β _ hβ hs.2.le hs.1.ne']

theorem twoTiltComparison_of_deps : TwoTiltComparisonStatement := by
  intro β hβ
  have hβpos : 0 < β := zero_lt_one.trans hβ
  obtain ⟨tilt₀, C, hclip⟩ := scalar_clipping β hβ
  refine ⟨tilt₀, C, hclip, ?_⟩
  intro N hN tilt htilt
  dsimp
  have hNpos : 0 < N := by omega
  have hdoubleTilt : 2 * tilt ∈ Icc (0 : ℝ) (2 * tilt₀) :=
    ⟨by linarith [htilt.1], by linarith [htilt.2]⟩
  have hsingleTilt : tilt ∈ Icc (0 : ℝ) (2 * tilt₀) :=
    ⟨htilt.1.le, by linarith [htilt.2, hclip.2.1]⟩
  have hs₂ : 2 * tilt / β ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (mul_pos (by norm_num) htilt.1) hβpos, (div_lt_one hβpos).2 ?_⟩
    linarith [htilt.2, hclip.2.2.1]
  have hs₁ : tilt / β ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos htilt.1 hβpos, (div_lt_one hβpos).2 (by linarith [htilt.2, hclip.2.2.1])⟩
  have hE₁ := energyComparisonError_nonneg N hNpos β hβpos tilt hs₁
  have hE₂ := energyComparisonError_nonneg N hNpos β hβpos (2 * tilt) hs₂
  have hB := energyMeanDeficit_nonneg N hNpos β hβpos
  have hClip₁ : scalarEnergyValue β 0 ≤ scalarEnergyValue β tilt ∧
      scalarEnergyValue β tilt ≤ scalarEnergyValue β 0 + C * tilt^5 := by
    simpa only [scalarEnergyValue, zero_div] using hclip.2.2.2 tilt hsingleTilt
  have hClip₂ : scalarEnergyValue β (2 * tilt) ≤ scalarEnergyValue β 0 + C * (2 * tilt)^5 := by
    simpa only [scalarEnergyValue, zero_div] using (hclip.2.2.2 (2 * tilt) hdoubleTilt).2
  have hmean := completedEnergy_zero_le N hNpos β tilt htilt.1
  have hmid := (completedEnergy_convex N hNpos β hβpos).2
    (mem_univ (0 : ℝ)) (mem_univ (2 * tilt)) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  rw [show (1/2 : ℝ) * (2 * tilt) = tilt by ring] at hmid
  have hbias : energyMeanDeficit N β = SKMeanBias.finiteBias N β / β := by
    rw [energyMeanDeficit_eq_pressure_gap, SKMeanBias.finiteBias,
      SKMeanBias.parisiLimit_eq_variational β hβpos, SKMeanBias.pressure_eq_original]
  have hzero : energyMeanDeficit N β =
      scalarEnergyValue β 0 - completedEnergyLaplace N β 0 := by
    simp [energyMeanDeficit, completedEnergyLaplace]
  rw [← energyError_eq_fieldGap N hNpos β tilt hβpos.ne' hs₁, ← hbias]
  refine ⟨⟨hE₁, ?_⟩, ⟨hB, ?_⟩⟩
  · rw [hzero, energyComparisonError]
    linarith [hClip₁.2]
  · rw [hzero, energyComparisonError]
    rw [energyComparisonError] at hE₂
    rw [show C * (2 * tilt)^5 = 32 * C * tilt^5 by ring] at hClip₂
    linarith [hClip₁.1]

end SKUpper
