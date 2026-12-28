module
public import SKUpper.MarkedAdapters.NumeratorCovariance
public import SKUpper.Marked.PotentialComparisonStep
public import FourPapersCommon.FiniteStateCovarianceSchedule

@[expose] public section
noncomputable section
open Set
open scoped NNReal BigOperators Classical

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon

theorem sourceAxis_clock_affineV3 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (i : Fin ((D.N - 1) + 2)) (q : Level) :
    (twoProbeRow D (sourceAxis ζ color x)).clock i q =
      (1-x) * (twoProbeRow D (sourceAxis ζ color 0)).clock i q +
        x * (twoProbeRow D (sourceAxis ζ color 1)).clock i q := by
  have h₀ := NumeratorCovariance.axis_clock_sub D ζ color (left_mem_Icc.mpr zero_le_one) i q
  have h₁ := NumeratorCovariance.axis_clock_sub D ζ color (right_mem_Icc.mpr zero_le_one) i q
  have ht := NumeratorCovariance.axis_clock_sub D ζ color hx i q
  by_cases hi : i = probeSite D color
  · subst i
    simp only [ite_true] at h₀ h₁ ht
    linear_combination ht - (1-x) * h₀ - x * h₁
  · simp only [hi,ite_false] at h₀ h₁ ht
    linear_combination ht - (1-x) * h₀ - x * h₁

theorem sourceAxis_bondVar_affineV3 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (e : Edge ((D.N-1)+2)) :
    (twoProbeRow D (sourceAxis ζ color x)).bondVar e =
      (1-x) * (twoProbeRow D (sourceAxis ζ color 0)).bondVar e +
        x * (twoProbeRow D (sourceAxis ζ color 1)).bondVar e := by
  have h₀ := NumeratorCovariance.axis_bondVar_sub D ζ color (left_mem_Icc.mpr zero_le_one) e
  have h₁ := NumeratorCovariance.axis_bondVar_sub D ζ color (right_mem_Icc.mpr zero_le_one) e
  have ht := NumeratorCovariance.axis_bondVar_sub D ζ color hx e
  by_cases he : e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color
  · simp only [ite_eq_left he] at h₀ h₁ ht
    linear_combination ht - (1-x) * h₀ - x * h₁
  · simp only [ite_eq_right he] at h₀ h₁ ht
    linear_combination ht - (1-x) * h₀ - x * h₁

private theorem spectralCovariance_smulV3 {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (c : ℝ) (A : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (σ τ : S) :
    finiteStateSpectralCovariance (c • A) σ τ = c^2 * finiteStateSpectralCovariance A σ τ := by
  unfold finiteStateSpectralCovariance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem sourceAxis_finiteGaussianStep_eq_splitV3 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hRows : ∀ p : SourceParameters, AdmissibleRow (twoProbeRow D p))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {a b : Level} (hab : a ≤ b) (mass : ℝ)
    (F : FiniteStateField (Configuration ((D.N-1)+2)) → ℝ) {C : ℝ≥0} (hF : LipschitzWith C F)
    (y : FiniteStateField (Configuration ((D.N-1)+2))) :
    let A₀ := rowGaussianInput (twoProbeRow D (sourceAxis ζ color 0)) a b
    let A₁ := rowGaussianInput (twoProbeRow D (sourceAxis ζ color 1)) a b
    finiteStateGaussianStep mass (rowGaussianInput (twoProbeRow D (sourceAxis ζ color x)) a b) F y =
      finiteStateGaussianStep mass (Real.sqrt (1-x) • A₀)
        (finiteStateGaussianStep mass (Real.sqrt x • A₁) F) y := by
  intro A₀ A₁
  symm
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ F hF y
  intro σ τ
  have hClock (t : ℝ) (i : Fin ((D.N-1)+2)) : Monotone ((twoProbeRow D (sourceAxis ζ color t)).clock i) :=
    ((hRows _).2.2.2 i).2.1
  have hScale (t : ℝ) (ht : 0 ≤ t) (A : QuantitativePaper.Field ((D.N-1)+2) →L[ℝ]
      FiniteStateField (Configuration ((D.N-1)+2))) :
      finiteStateSpectralCovariance (Real.sqrt t • A) σ τ = t * finiteStateSpectralCovariance A σ τ := by
    have hs := spectralCovariance_smulV3 (Real.sqrt t) A σ τ
    simpa only [Real.sq_sqrt ht] using hs
  calc
    _ = (1-x) * finiteStateSpectralCovariance A₀ σ τ +
        x * finiteStateSpectralCovariance A₁ σ τ := by
      simp only [A₀,A₁, rowGaussianInput_covariance _ (hClock _) hab]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [sourceAxis_clock_affineV3 D ζ color hx i b,sourceAxis_clock_affineV3 D ζ color hx i a]
      ring
    _ = _ := (congrArg₂ (· + ·) (hScale (1-x) (sub_nonneg.mpr hx.2) A₀) (hScale x hx.1 A₁)).symm

theorem sum_mesh_rowGaussianInput_norm_sq_leV3 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (d : ℕ) :
    (∑ j ∈ Finset.range d, ‖rowGaussianInput R (q (j+1)) (q j)‖^2) ≤
      ‖rowGaussianEnergy m‖^2 * (∑ i, (R.clock i (q 0) - R.clock i (q d))) := by
  calc
    _ ≤ ∑ j ∈ Finset.range d, ‖rowGaussianEnergy m‖^2 *
        (∑ i, (R.clock i (q j) - R.clock i (q (j+1)))) := by
      apply Finset.sum_le_sum
      intro j _
      exact rowGaussianInput_norm_sq_le R (fun i => (hR.2.2.2 i).2.1) (hq (Nat.le_succ j))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_range_sub' (fun j => R.clock i (q j)) d

end SKUpper.Marked
