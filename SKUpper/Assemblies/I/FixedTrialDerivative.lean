module
public import SKUpper.Statements.I.FixedTrialDerivative
public import QuantitativePaper.VectorInterpolationMonotonicity

@[expose] public section
noncomputable section

open Set

namespace SKUpper

theorem fixedTrialDerivative_of_deps : FixedTrialDerivativeStatement := by
  intro D
  have hs : D.s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, by linarith [D.floorRange.2]⟩
  have reverse_closed (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 1 - r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
  have hnative := QuantitativePaper.interpolation_envelope D.N D.positiveSize D.β
    D.positiveBeta D.s D.floorRange
  have hcont := (hnative.1 D.profile.val D.profile.property).1.continuousOn
  have hmono := QuantitativePaper.vectorMeasureFunctional_interpolation_antitone D.positiveSize
    D.profile.val D.β D.s hs D.profile.property D.positiveBeta.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hcont.comp (continuous_const.sub continuous_id).continuousOn reverse_closed
  · intro x hx y hy hxy
    exact hmono (reverse_closed y hy) (reverse_closed x hx) (sub_le_sub_left hxy 1)
  · intro ht
    have htime : 1 - D.ρ ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    have hderiv := QuantitativePaper.hasDerivAt_vectorMeasureFunctional_interpolation
      D.positiveSize D.profile.val D.β D.s hs D.profile.property D.positiveBeta.ne'
      (1 - D.ρ) htime
    have hreverse : HasDerivAt (fun r : ℝ => 1 - r) (-1) D.ρ := by
      simpa using (hasDerivAt_id' D.ρ).const_sub (1 : ℝ)
    simpa [Function.comp_def, fieldFunctional, defect, oldTime, neg_div] using
      hderiv.comp D.ρ hreverse

end SKUpper
