module
public import UOrderedReplace

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP mcq mfix P_prob)

set_option backward.isDefEq.respectTransparency true in
theorem clippedCovarianceAt_tail_bound (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) (p q : Level) :
    |clippedCovarianceAt D H p q| ≤ H^2/2+2*clipTailAt D H p := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := P_prob D
  let B := centeredSelf D p
  let C := pairClipAt D H q
  let t (z : Sample D) := if H/2 < |B z| then B z^2 else 0
  have hBi : Measurable B := mcq D p
  have hCi : Measurable C := mfix (pairClipAt_joint D hρ H) q
  have ht : Measurable t := Measurable.ite (measurableSet_lt measurable_const hBi.abs)
    (hBi.pow_const 2) measurable_const
  have hAbs : ∀ z, |B z| ≤ 1 := actualCenteredSelf_abs_le D p
  have hTail : Integrable t P := intP D ht 1 fun z => by
    unfold t
    split_ifs
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hAbs z)
    · simp
  have hBC : Integrable (fun z => B z*C z) P := intP D (hBi.mul hCi) H fun z => by
    rw [abs_mul]
    exact (mul_le_mul (hAbs z) (pairClipAt_abs_le D hH q z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [clippedCovarianceAt_eq_pairClip D hρ hH]
  change |∫ z,B z*C z ∂P| ≤ H^2/2+2*(∫ z,t z ∂P)
  calc
    _ ≤ ∫ z, |B z*C z| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, H^2/2+2*t z ∂P := by
      apply integral_mono hBC.abs ((integrable_const _).add (hTail.const_mul 2))
      intro z
      change |B z*C z| ≤ H^2/2+2*t z
      rw [abs_mul]
      have hp : |B z| * |C z| ≤ |B z| * H := mul_le_mul_of_nonneg_left (pairClipAt_abs_le D hH q z) (abs_nonneg _)
      refine hp.trans ?_
      by_cases hz : H/2 < |B z|
      · unfold t
        rw [ite_eq_left hz,← sq_abs (B z)]
        have hh := mul_le_mul_of_nonneg_left (show H ≤ 2 * |B z| by linarith only [hz]) (abs_nonneg (B z))
        linarith only [hh,sq_nonneg H]
      · unfold t
        rw [ite_eq_right hz,mul_zero,add_zero]
        exact (mul_le_mul_of_nonneg_right (le_of_not_gt hz) hH).trans_eq (by ring)
    _ = _ := by rw [integral_add (integrable_const _) (hTail.const_mul 2),integral_const,probReal_univ,one_smul,integral_const_mul]

theorem shortCovarianceDifference_abs_le (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {w : Level → ℝ} (z : Level×Level) (hW : |w z.1| ≤ 2*D.ρ ∧ |w z.2| ≤ 2*D.ρ) :
    |shortCovarianceDifference D H w z| ≤ 2*D.ρ*H^2+4*D.ρ*(clipTailAt D H z.1+clipTailAt D H z.2) := by
  unfold shortCovarianceDifference shortOrderedCovariance
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h₀ : 0 ≤ 2*D.ρ := by positivity
  have hp := mul_le_mul hW.1 (clippedCovarianceAt_tail_bound D hρ hH z.1 z.2) (abs_nonneg _) h₀
  have hq := mul_le_mul hW.2 (clippedCovarianceAt_tail_bound D hρ hH z.2 z.2) (abs_nonneg _) h₀
  linarith only [hp,hq]

private theorem weightedDifference_integrable {X : Type*} [MeasurableSpace X]
    {π : Measure X} [IsFiniteMeasure π] (f g u w : X → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hw : Measurable w)
    {A B : ℝ} (hA : 0 ≤ A) (hB : ∀ z, |f z| ≤ B ∧ |g z| ≤ B)
    (hW : ∀ᵐ z ∂π, |u z| ≤ A ∧ |w z| ≤ A) :
    Integrable (fun z => u z*f z-w z*g z) π := by
  refine Integrable.of_bound ((hu.mul hf).sub (hw.mul hg)).aestronglyMeasurable (2*A*B)
    (hW.mono fun z hz => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hp := mul_le_mul hz.1 (hB z).1 (abs_nonneg _) hA
  have hq := mul_le_mul hz.2 (hB z).2 (abs_nonneg _) hA
  linarith only [hp,hq]

set_option maxHeartbeats 800000 in
theorem shortCovarianceDifference_integrable (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {π : Measure (Level×Level)} [IsFiniteMeasure π] {w : Level → ℝ} (hw : Measurable w)
    (hW : ∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ ∧ |w z.2| ≤ 2*D.ρ) :
    Integrable (shortCovarianceDifference D H w) π := by
  let f : Level×Level → ℝ := fun z => clippedCovarianceAt D H z.1 z.2
  let diag : Level×Level → Level×Level := fun z => (z.2,z.2)
  let g := f ∘ diag
  have hCov : Measurable f := clippedCovarianceAt_measurable D hρ H
  have hMap : Measurable diag := measurable_snd.prodMk measurable_snd
  change Integrable (fun z : Level×Level => w z.2*g z-w z.1*f z) π
  exact weightedDifference_integrable g f (w ∘ Prod.snd) (w ∘ Prod.fst) (hCov.comp hMap) hCov
    (hw.comp measurable_snd) (hw.comp measurable_fst) (by positivity)
    (fun z => ⟨clippedCovarianceAt_abs_le D hH z.2 z.2,clippedCovarianceAt_abs_le D hH z.1 z.2⟩)
    (hW.mono fun _ h => h.symm)

end
end SKSharp.UpperFlank
