module
public import SKUpper.MarkedAdapters.FiniteProfileCovarianceAtCutV4
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set QuantitativePaper
open scoped NNReal Classical

namespace SKUpper.Marked.ClockRetained

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private clockRow_clock_derivative from SKUpper.MarkedAdapters.ClockVarianceCovariance

def clockCutChargeV5 (D : Trial) (color : Fin 2) (r : Level) (σ τ : SourceSpin D) : ℝ :=
  -(incidentVariance D) * extendedMean D r * sourceProbeFeature D color σ * sourceProbeFeature D color τ

theorem finiteClockCovarianceAtCut_heatV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (i : ℕ)
    (q : ℕ → Level) (hq : Antitone q) (j l : ℕ) (hzero : q (j+l) = 0)
    (σ τ : SourceSpin D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt
      (fun x => finiteGaussianCovarianceAtCutV4 (M.row (compensatingOnlyRow D ζ color x) i) q j l σ τ)
      (clockCutChargeV5 D color (q j) σ τ) (Icc 0 1) u := by
  let R := fun x => compensatingOnlyRow D ζ color x
  let B := ∑ e : Edge ((D.N-1)+2), (twoProbeRow D ζ).bondVar e *
    (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) *
      (Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2)))
  let w := fun h : Fin ((D.N-1)+2) => Paper.spinSign (σ h) * Paper.spinSign (τ h)
  have hd := HasDerivWithinAt.fun_sum (u:=Finset.univ) fun h _ =>
    (clockRow_clock_derivative D ζ color h (q j) hu).mul_const (w h)
  have he : (∑ h : Fin ((D.N-1)+2),
      (if h = probeSite D color then -incidentVariance D * extendedMean D (q j) else 0) * w h) =
      clockCutChargeV5 D color (q j) σ τ := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,w,sourceProbeFeature,
      clockCutChargeV5]
    ring
  rw [he] at hd
  refine hd.const_add B |>.congr_of_mem (fun x _ => ?_) hu
  have hr := admissible_rounded _ (PartialVarianceDirection.clock.admissible D K tag domain ζ color x) M i
  exact finiteGaussianCovarianceAtCut_eqV4 _ hr q hq j l hzero σ τ

theorem abs_clockCutCharge_round_subV5 (D : Trial) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (i : ℕ) (q : Level) (σ τ : SourceSpin D)
    {L : ℝ≥0} (hL : LipschitzWith L (extendedMean D)) :
    |clockCutChargeV5 D color (M.round i q) σ τ - clockCutChargeV5 D color q σ τ| ≤
      |incidentVariance D| * (L : ℝ) * |(M.round i q : ℝ) - (q : ℝ)| := by
  have hF (σ : SourceSpin D) : |sourceProbeFeature D color σ| = 1 := by
    unfold sourceProbeFeature
    cases σ (probeSite D color) <;> norm_num [Paper.spinSign]
  have hDist : |extendedMean D (M.round i q) - extendedMean D q| ≤
      (L : ℝ) * |(M.round i q : ℝ) - (q : ℝ)| := by
    simpa only [Real.dist_eq,Subtype.dist_eq] using hL.dist_le_mul (M.round i q) q
  unfold clockCutChargeV5
  rw [show -incidentVariance D * extendedMean D (M.round i q) * sourceProbeFeature D color σ *
      sourceProbeFeature D color τ -
      -incidentVariance D * extendedMean D q * sourceProbeFeature D color σ * sourceProbeFeature D color τ =
    (-incidentVariance D) * (extendedMean D (M.round i q)-extendedMean D q) *
      sourceProbeFeature D color σ * sourceProbeFeature D color τ by ring,
    abs_mul,abs_mul,abs_mul,abs_neg,hF,hF,mul_one,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left hDist (abs_nonneg _)

end SKUpper.Marked.ClockRetained
