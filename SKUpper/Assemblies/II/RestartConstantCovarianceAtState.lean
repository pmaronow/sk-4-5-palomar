module
public import SKUpper.Assemblies.II.RestartConstantCandidateFuture
public import SKUpper.Assemblies.II.RestartPhysicalEventProjection
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import FourPapersCommon.LocalExponentialScoreIntegral
public import FourPapersCommon.ConditionalPullback
public import QuantitativePaper.VectorCoordinateSmooth
public import QuantitativePaper.VectorTailScoreBounds
public import QuantitativePaper.VectorJointResponseSquareInterval
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SKUpper
namespace W.K_II_13_1_constantV2_19f1171b5101

def pinRestartMean (D : Trial) (d : Configuration D.N → ℝ)
    (u : Level × VectorState D.N) : ℝ :=
  ∫ σ, d σ ∂pinRestartSpin D u.2.1 u.1 u.2.2

set_option maxHeartbeats 150000 in
theorem measurable_pinRestartMean (D : Trial) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (d : Configuration D.N → ℝ) :
    Measurable (pinRestartMean D d) := by
  have hk : Measurable (fun u : (Couplings D.N × ℝ) × Level × Field D.N =>
      pinRestartSpin D u.1 u.2.1 u.2.2) := (hMarked.2 D hn hρ).2.2.1
  have h := hk.comp (show Measurable (fun u : Level × VectorState D.N => (u.2.1,u.1,u.2.2)) from
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  let K : Kernel (Level × VectorState D.N) (Configuration D.N) :=
    ⟨fun u => pinRestartSpin D u.2.1 u.1 u.2.2, h⟩
  exact ((measurable_of_finite d).stronglyMeasurable.integral_kernel (κ := K)).measurable

theorem norm_pinRestartMean_le (D : Trial) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (d : Configuration D.N → ℝ) (C : ℝ)
    (hd : ∀ σ, ‖d σ‖ ≤ C) (u : Level × VectorState D.N) :
    ‖pinRestartMean D d u‖ ≤ C := by
  let K := pinRestartSpin D u.2.1 u.1 u.2.2
  have : IsProbabilityMeasure K := ((hMarked.2 D hn hρ).2.2.2.1 _ _ _).2
  simpa only [pinRestartMean, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := K) (.of_forall hd)

def pinEventCovariance (D : Trial) (s : Configuration D.N → Bool) (i : Fin D.N)
    (u : Level × VectorState D.N) : ℝ :=
  let d (σ : Configuration D.N) : ℝ := if s σ then 1 else 0
  let v (σ : Configuration D.N) := Paper.spinSign (σ i) / Real.sqrt D.N
  pinRestartMean D (d * v) u - pinRestartMean D d u * pinRestartMean D v u

theorem measurable_pinEventCovariance (D : Trial) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (s : Configuration D.N → Bool) (i : Fin D.N) :
    Measurable (pinEventCovariance D s i) :=
  (measurable_pinRestartMean D hMarked hn hρ _).sub
    ((measurable_pinRestartMean D hMarked hn hρ _).mul (measurable_pinRestartMean D hMarked hn hρ _))

theorem continuous_pinEventCovariance_field (D : Trial) (hρ : 0 < D.ρ)
    (s : Configuration D.N → Bool) (i : Fin D.N) (q : Level) (g : Couplings D.N × ℝ) :
    Continuous (fun x => pinEventCovariance D s i (q,g,x)) :=
  (continuous_fixedRestartSpinMean D hρ g q _).sub
    ((continuous_fixedRestartSpinMean D hρ g q _).mul (continuous_fixedRestartSpinMean D hρ g q _))

theorem norm_pinEventCovariance_le (D : Trial) (hMarked : MarkedLimitShiftedStartingStateStatement)
    (hn : 2 ≤ D.N) (hρ : 0 < D.ρ) (s : Configuration D.N → Bool) (i : Fin D.N)
    (u : Level × VectorState D.N) :
    ‖pinEventCovariance D s i u‖ ≤ 2 := by
  let d (σ : Configuration D.N) : ℝ := if s σ then 1 else 0
  let v (σ : Configuration D.N) := Paper.spinSign (σ i) / Real.sqrt D.N
  have hd (σ : Configuration D.N) : ‖d σ‖ ≤ 1 := by unfold d; split <;> norm_num
  have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by
    have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast (show 1 ≤ D.N from le_trans (by decide) hn)
    have h := Real.sqrt_le_sqrt hN
    rw [Real.sqrt_one] at h
    change ‖Paper.spinSign (σ i) / Real.sqrt D.N‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, Paper.abs_spinSign, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_one_of_le₀ h (Real.sqrt_nonneg _)
  have hdv (σ : Configuration D.N) : ‖(d*v) σ‖ ≤ 1 := by
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hd σ) (norm_nonneg _)).trans (by simpa using hv σ)
  have hb₁ := norm_pinRestartMean_le D hMarked hn hρ (d*v) 1 hdv u
  have hb₂ := norm_pinRestartMean_le D hMarked hn hρ d 1 hd u
  have hb₃ := norm_pinRestartMean_le D hMarked hn hρ v 1 hv u
  change ‖pinRestartMean D (d*v) u - pinRestartMean D d u * pinRestartMean D v u‖ ≤ 2
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul]
    have hmul : ‖pinRestartMean D d u‖ * ‖pinRestartMean D v u‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hb₂ (norm_nonneg _)).trans (by simpa using hb₃)
    simpa only [one_add_one_eq_two] using add_le_add hb₁ hmul)

end W.K_II_13_1_constantV2_19f1171b5101
end SKUpper
