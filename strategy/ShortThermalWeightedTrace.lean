module
public import ShortThermalRetainedPhysicalSections

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem retainedTrace_signed (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level) (U : Option Level)
    {H : Sample D → ℝ} (hH : Measurable H) {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    signedArm ((freeMeasure D).restrict (Ioi p)) (retainedTrace D p H U) =
      ∫ z, H z*((1/(D.N:ℝ))^2 * Matrix.trace (spinHessian D p z.1 *
        Matrix.of (armCovariance D p (retainedClip p U) z))) ∂physicalLaw D := by
  let ν := (freeMeasure D).restrict (Ioi p)
  let μ := physicalLaw D
  let X (V : Option Level) (z : Sample D) := H z*armTraceRead D p (retainedClip p U) (retainedClip p V) z
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsProbabilityMeasure μ := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hM : Measurable (fun z : Level × Sample D => X (some z.1) z.2) :=
    (hH.comp measurable_snd).mul (armTrace_measurable_of D p
      (U := fun _ => U) (V := fun z : Level × Sample D => some z.1)
      (fun i j => (retainedArm_section_measurable D p U i j).comp measurable_snd) (retainedArm_fresh_measurable D p))
  have hB : ∀ᵐ z ∂ν.prod μ, ‖X (some z.1) z.2‖ ≤ C*16 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hM.norm measurable_const)).2
    filter_upwards with u
    filter_upwards [hHb,armTrace_bound_ae D hN ht p U (some u)] with z hz hTz
    dsimp only [X]
    rw [norm_mul]
    exact mul_le_mul hz hTz (norm_nonneg _) hC
  have hInt : Integrable (Function.uncurry (X ∘ some)) (ν.prod μ) :=
    Integrable.of_bound hM.aestronglyMeasurable _ hB
  change signedArm ν (fun V => ∫ z, X V z ∂μ) = _
  rw [signedArm_integral ν μ X (retainedTrace_integrable D hN ht p U none hH hC hHb) hInt]
  have h₀ (z : Sample D) : signedArm ν (fun V => X V z) = H z*
      (armTraceRead D p (retainedClip p U) none z -
        ∫ u in Ioi p, armTraceRead D p (retainedClip p U) (some u) z ∂freeMeasure D) := by
    unfold X signedArm
    rw [integral_const_mul,← mul_sub,show retainedClip p none = none from rfl]
    apply congrArg (fun m : ℝ => H z * (armTraceRead D p (retainedClip p U) none z - m))
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [retainedClip_eq p (some u) (by intro v hv; exact (Option.some.inj hv : u=v) ▸ hu.le)]
  apply integral_congr_ae
  filter_upwards [armTraceRead_signedSecond D hN ht p (retainedClip p U)] with z hz
  rw [h₀,hz]

end
end SKSharp.Thermal
