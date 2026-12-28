module
public import UBandRemoval
public import UShortClip

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP intQ mcq mV V_abs)

set_option backward.isDefEq.respectTransparency true in
theorem clipped_variance_sandwich (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    clippedPhysicalVarianceAt D (H^2) q ≤ varianceIntegrand D q ∧
      varianceIntegrand D q ≤ clippedPhysicalVarianceAt D (H^2) q+clipTailAt D H q := by
  let P := physicalLaw D
  let B := centeredSelf D q
  let f (z : Sample D) := B z^2
  let g (z : Sample D) := min (f z) (H^2)
  let t (z : Sample D) := if H/2 < |B z| then f z else 0
  have hf (z : Sample D) : 0 ≤ f z ∧ f z ≤ 1 := by
    refine ⟨sq_nonneg _,?_⟩
    unfold f
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z)
  have hB : Measurable B := mcq D q
  have hfM : Measurable f := hB.pow_const 2
  have hfI : Integrable f P := intP D hfM 1 fun z => (abs_of_nonneg (hf z).1).trans_le (hf z).2
  have hgI : Integrable g P := intP D (hfM.min measurable_const) 1 fun z => by
    change |min (f z) (H^2)| ≤ 1
    rw [abs_of_nonneg (le_min (hf z).1 (sq_nonneg H))]
    exact (min_le_left _ _).trans (hf z).2
  have htI : Integrable t P := intP D (Measurable.ite (measurableSet_lt measurable_const hB.abs) hfM measurable_const)
    1 fun z => by
      unfold t
      split_ifs
      · exact (abs_of_nonneg (hf z).1).trans_le (hf z).2
      · norm_num
  change (∫ z,g z ∂P) ≤ (∫ z,f z ∂P) ∧ (∫ z,f z ∂P) ≤ (∫ z,g z ∂P)+∫ z,t z ∂P
  refine ⟨integral_mono hgI hfI (fun z => min_le_left _ _),?_⟩
  rw [← integral_add hgI htI]
  apply integral_mono hfI (hgI.add htI)
  intro z
  change f z ≤ min (f z) (H^2)+t z
  by_cases hz : H/2 < |B z|
  · unfold t
    rw [ite_eq_left hz]
    exact le_add_of_nonneg_left (le_min (hf z).1 (sq_nonneg H))
  · have hAbs := (le_of_not_gt hz).trans (by linarith only [hH] : H/2 ≤ H)
    have hSquared : f z ≤ H^2 := by
      unfold f
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    unfold t
    rw [ite_eq_right hz,add_zero,min_eq_left hSquared]

theorem recover_base_variance (D : Trial) (hρ : 0 < D.ρ) {H E T X : ℝ} (hH : 0 ≤ H)
    (ν ζ : Measure Level) [IsFiniteMeasure ν] [IsFiniteMeasure ζ] {S : Set Level} (hS : MeasurableSet S)
    (hClipped : (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ν) ≤
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂ζ)+E)
    (hTail : (∫ q, clipTailAt D H q ∂ν) ≤ T)
    (hMask : D.ρ*integratedVariance D (ζ.restrict Sᶜ) ≤ X) :
    D.ρ*integratedVariance D ν ≤ D.ρ*integratedVariance D (ζ.restrict S)+D.ρ*(E+T)+X := by
  let F := clippedPhysicalVarianceAt D (H^2)
  let V := varianceIntegrand D
  let t := clipTailAt D H
  have hIν : Integrable V ν := intQ (mV D) 1 (V_abs D)
  have hIζ : Integrable V ζ := intQ (mV D) 1 (V_abs D)
  have hClip (μ : Measure Level) [IsFiniteMeasure μ] : Integrable F μ := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D _).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D (sq_nonneg H) q
  have hTailI : Integrable t ν := clipTailAt_integrable D H ν
  have hSand := integral_mono hIν ((hClip ν).add hTailI) (fun q => (clipped_variance_sandwich D hH q).2)
  change (∫ q,V q ∂ν) ≤ ∫ q,F q+t q ∂ν at hSand
  rw [integral_add (hClip ν) hTailI] at hSand
  have hLower := integral_mono (hClip ζ) hIζ (fun q => (clipped_variance_sandwich D hH q).1)
  have h := (hSand.trans (add_le_add hClipped hTail)).trans
    (add_le_add_left (add_le_add_left hLower E) T)
  have hSplit := integral_add_compl hS hIζ
  have h' : D.ρ*integratedVariance D ν ≤ D.ρ*(integratedVariance D ζ+E+T) := mul_le_mul_of_nonneg_left h hρ.le
  change integratedVariance D (ζ.restrict S)+integratedVariance D (ζ.restrict Sᶜ)=integratedVariance D ζ at hSplit
  rw [← hSplit] at h'
  linarith only [h',hMask]

end
end SKSharp.UpperFlank
