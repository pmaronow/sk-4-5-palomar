module
public import LowerReplicaMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped BigOperators

namespace SKSharp
noncomputable section

set_option maxHeartbeats 1100000

theorem centered_replicaMoment_measurable (D : Trial) (hρ : 0 < D.ρ) (p : ℕ) :
    Measurable (fun q : Level => ∫ z, centeredOverlap D q z^p ∂replicaLaw D q) := by
  let J := physicalLaw D
  let Ω := Configuration D.N
  let K := terminalKernel D
  let F (q : Level) (σ τ : Ω) := (overlap D.N σ τ-expectedSelfOverlap D q)^p
  let G (q : Level) (z : Sample D) :=
    ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D q z σ*jointSpinWeight D q z τ*F q σ τ
  have hJ : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hjoint := jointSpinVersion_of_shiftedRestart shiftedRestartSpinContinuity_of_deps D hρ
  have hG : Measurable (Function.uncurry G) := by
    have hg : Measurable (fun z : Level × Sample D => expectedSelfOverlap D z.1) :=
      (continuous_vectorMeanOverlap _ _ _ _ _).measurable.comp measurable_fst
    have hF (σ τ : Ω) : Measurable (fun z : Level × Sample D => F z.1 σ τ) :=
      (measurable_const.sub hg).pow_const p
    change Measurable (fun z : Level × Sample D =>
      ∑ σ : Ω, ∑ τ : Ω, jointSpinWeight D z.1 z.2 σ*jointSpinWeight D z.1 z.2 τ*F z.1 σ τ)
    exact Finset.measurable_sum _ (fun σ _ => Finset.measurable_sum _ (fun τ _ =>
      ((hjoint.1 σ).mul (hjoint.1 τ)).mul (hF σ τ)))
  have he (q : Level) :
      (∫ z, centeredOverlap D q z^p ∂replicaLaw D q) = ∫ z, G q z ∂J := by
    have hK : IsMarkovKernel (K q) := vectorConditionalTerminalSpinKernel_markov
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hP : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    have hI : Integrable (fun z => centeredOverlap D q z^p) (replicaLaw D q) :=
      Integrable.of_bound ((centeredOverlap_measurable D q).pow_const p).aestronglyMeasurable
        (2^p) (.of_forall fun z => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (centeredOverlap_bound D q z) _)
    change (∫ z : ForkSample D, centeredOverlap D q z^p ∂(J ⊗ₘ (K q ×ₖ K q))) = _
    have hI' : Integrable (fun z : ForkSample D => centeredOverlap D q z^p) (J ⊗ₘ (K q ×ₖ K q)) := hI
    rw [Measure.integral_compProd (μ:=J) (κ:=K q ×ₖ K q) hI']
    apply integral_congr_ae
    have hw : ∀ᵐ z ∂J, ∀ σ : Ω, jointSpinWeight D q z σ = (K q z).real {σ} :=
      ae_all_iff.mpr (hjoint.2 q)
    filter_upwards [hw] with z hz
    change (∫ y : Ω × Ω, F q y.1 y.2 ∂((K q ×ₖ K q) z)) = G q z
    rw [Kernel.prod_apply,integral_fintype Integrable.of_finite,Fintype.sum_prod_type]
    unfold G
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Set.singleton_prod_singleton,measureReal_prod_prod,hz,hz,smul_eq_mul]
  simp_rw [he]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν:=J)).measurable

theorem centered_replicaMoment_integrable (D : Trial) (hρ : 0 < D.ρ) (p : ℕ) :
    Integrable (fun q : Level => ∫ z, centeredOverlap D q z^p ∂replicaLaw D q) (freeMeasure D) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  refine Integrable.of_bound (centered_replicaMoment_measurable D hρ p).aestronglyMeasurable (2^p)
    (.of_forall fun q => ?_)
  have hP : IsProbabilityMeasure (replicaLaw D q) := vectorConditionalReplicaLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  refine (norm_integral_le_integral_norm (μ := replicaLaw D q)
    (fun z : ForkSample D => centeredOverlap D q z^p)).trans ?_
  have h := integral_mono_of_nonneg (μ := replicaLaw D q)
    (f := fun z : ForkSample D => ‖centeredOverlap D q z^p‖)
    (.of_forall fun _ => norm_nonneg _) (integrable_const ((2:ℝ)^p))
    (.of_forall fun z => by
      change ‖centeredOverlap D q z^p‖ ≤ (2:ℝ)^p
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (centeredOverlap_bound D q z) _)
  simpa only [integral_const,probReal_univ,one_smul] using h

end
end SKSharp
