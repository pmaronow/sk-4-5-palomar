module
public import SKUpper.Statements.III.PhysicalSourceEndpointV3
public import SKUpper.Marked.Continuation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon
open scoped BigOperators
namespace SKUpper
open QuantitativePaper QuantitativeFollowup

set_option maxHeartbeats 700000

private theorem sourcePhysicalEnergy_eq (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
    (σ : Configuration D.N) :
    rowEnergy (physicalRow D) g x σ =
      vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hcoef : Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) =
      D.β * Real.sqrt (oldTime D) / Real.sqrt (D.N : ℝ) := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq D.positiveBeta.le]
  change (∑ i, x i * Paper.spinSign (σ i)) + (∑ e : Edge D.N,
    (Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) * g e + 0) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) = _
  simp only [hcoef, add_zero, vectorTerminalExponent, energy, Paper.skHamiltonian, zero_mul,
    fieldDot]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

theorem physicalSourceGibbs_eq_native (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    rowGibbs (physicalRow D) g x = terminalLaw
      (vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x)) := by
  apply Measure.ext_of_singleton
  intro σ
  rw [rowGibbs, withDensity_apply _ (measurableSet_singleton σ), terminalLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ)]
  simp only [Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    terminalPMF, PMF.ofFintype_apply, terminalWeight, terminalPartition, sourcePhysicalEnergy_eq]

theorem physicalSourceForkArm_eq_native_of_edge
    (h : PhysicalSourceNativeEdgeV3Statement) (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (hD : sourceTestDomain D K tag) (q : Level)
    (z : Couplings D.N × (Fin D.N → ℝ)) :
    physicalSourceForkArm D q z = physicalNativeForkArm D q z := by
  let Y := physicalNativeEdgeField D z.1 q 1 z.2
  let μ := vectorWienerMeasure D.N
  let θ := terminalSpinKernel
    (fun p : VectorState D.N => vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))
  let next := cavityVectorEndpointAdvance (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let entry : VectorState D.N := ((z.1, 0), WithLp.toLp 2 z.2)
  have hnext : Measurable next := measurable_cavityVectorEndpointAdvance
    D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hm : Measurable (fun W => next (entry, W)) := hnext.comp measurable_prodMk_left
  have hY : Measurable Y := by
    change Measurable (WithLp.ofLp ∘ Prod.snd ∘ (fun W => next (entry, W)))
    exact (WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp (measurable_snd.comp hm)
  have hG : Measurable (rowGibbs (physicalRow D) z.1) := by
    have he : (⇑(rowGibbsKernel (physicalRow D))) ∘ Prod.mk z.1 =
        rowGibbs (physicalRow D) z.1 := funext fun x =>
      rowGibbsKernel_apply (physicalRow D) (z.1, x)
    rw [← he]
    exact (rowGibbsKernel (physicalRow D)).measurable.comp measurable_prodMk_left
  ext s hs
  rw [physicalSourceForkArm, h D K tag hD z.1 q 1 z.2 q.property.2,
    Measure.bind_apply hs hG.aemeasurable]
  change (∫⁻ x, rowGibbs (physicalRow D) z.1 x s ∂μ.map Y) = _
  have hGs : Measurable (fun x => rowGibbs (physicalRow D) z.1 x s) :=
    (Measure.measurable_coe hs).comp hG
  rw [lintegral_map hGs hY, physicalNativeForkArm, Kernel.comap_apply]
  change _ = (θ ∘ₖ independentNoiseKernel μ next) entry s
  rw [Kernel.comp_apply' _ _ _ hs, independentNoiseKernel_apply _ _ hnext,
    lintegral_map (θ.measurable_coe hs) hm]
  apply lintegral_congr
  intro W
  rw [physicalSourceGibbs_eq_native]
  rfl

end SKUpper
