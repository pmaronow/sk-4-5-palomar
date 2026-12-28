module
public import ShortThermalNativeArm

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial) (ht : 0 < D.ρ)

abbrev dualSpin (D : Trial) := Configuration D.N × Configuration D.N

def nativeArm (q : Level) : Option Level → Kernel (AnisotropicObservationState D.N) (dualSpin D)
  | none => (nativeTerminal D ht q).map (fun σ => (σ,σ))
  | some u => (nativeTerminal D ht u ×ₖ nativeTerminal D ht u) ∘ₖ nativeAdvance D ht q u

theorem nativeArm_markov (q : Level) (U : Option Level) : IsMarkovKernel (nativeArm D ht q U) := by
  cases U
  · exact Kernel.IsMarkovKernel.map _ (measurable_id.prodMk measurable_id)
  · change IsMarkovKernel ((_ ×ₖ _) ∘ₖ nativeAdvance D ht q _)
    infer_instance

theorem nativeArm_marginals (q : Level) (U : Option Level)
    (hq : ∀ u ∈ U, q ≤ u) :
    (nativeArm D ht q U).fst = nativeTerminal D ht q ∧
      (nativeArm D ht q U).snd = nativeTerminal D ht q := by
  cases U with
  | none =>
    simp only [nativeArm, Kernel.fst_eq, Kernel.snd_eq]
    let d : Configuration D.N → dualSpin D := fun σ => (σ,σ)
    have hd : Measurable d := measurable_id.prodMk measurable_id
    refine ⟨?_,?_⟩
    · exact (Kernel.map_comp_right (nativeTerminal D ht q) hd measurable_fst).symm.trans (Kernel.map_id _)
    · exact (Kernel.map_comp_right (nativeTerminal D ht q) hd measurable_snd).symm.trans (Kernel.map_id _)
  | some u =>
    simp only [nativeArm, Kernel.fst_comp, Kernel.snd_comp, Kernel.fst_prod, Kernel.snd_prod]
    have hqu := hq u rfl
    have he : nativeTerminal D ht u ∘ₖ nativeAdvance D ht q u = nativeTerminal D ht q := by
      unfold nativeTerminal nativeAdvance anisotropicObservationTerminalSpinKernel
      rw [Kernel.comp_assoc, anisotropicObservationTransition_semigroup _ _ q u 1 hqu u.property.2]
    exact ⟨he,he⟩

theorem nativeTerminal_coord (q : Level) (i : Fin D.N) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      (∫ σ, Paper.spinSign (σ i) ∂nativeTerminal D ht q (trialState D ht q z)) =
        meanComponent D q i (standardSKMarkedCompression z) := by
  filter_upwards [nativeTerminalRead_ae D ht q i] with z hz
  exact hz.trans ((congrArg (vectorSpinReadAt D q i) (trialCompletedState_path D ht q z.1)).trans
    (vectorSpinReadAt_path D q i (standardSKMarkedCompression z)))

set_option backward.isDefEq.respectTransparency false in
theorem oldTerminalProduct_read (q : Level) (i j : Fin D.N)
    (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂nativeTerminal D ht q (trialState D ht q z)) =
      meanComponent D q i (standardSKMarkedCompression z) * meanComponent D q j (standardSKMarkedCompression z) +
        armCovariance D q none (standardSKMarkedCompression z) i j := by
  have h := completed_endpoint_spin (n := D.N) D.profile.val D.β (oldTime D) D.positiveBeta.ne'
    (show oldTime D < 1 by unfold oldTime; linarith) q
  change nativeTerminal D ht q = _ at h
  rw [h, Kernel.comap_apply, trialCompletedState_path]
  let Ψ := standardSKMarkedCompression z
  let S := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (vectorTrialObservation D q Ψ.1)
  change (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂S) = _
  rw [integral_fintype Integrable.of_finite]
  change (∑ σ, S.real {σ} • (Paper.spinSign (σ i)*Paper.spinSign (σ j))) = _
  simp only [smul_eq_mul, mul_comm (S.real _)]
  unfold armCovariance spinCovariance
  change _ = (meanComponent D q i Ψ) * (meanComponent D q j Ψ) +
    ((∑ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j)*S.real {σ}) -
      meanComponent D q i Ψ*meanComponent D q j Ψ - 0)
  ring

set_option maxHeartbeats 750000 in
theorem nativeArm_product (hN : 2 ≤ D.N) (q : Level) (U : Option Level)
    (hq : ∀ u ∈ U, q ≤ u) (i j : Fin D.N) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      (∫ σ, Paper.spinSign (σ.1 i)*Paper.spinSign (σ.2 j)
        ∂nativeArm D ht q U (trialState D ht q z)) =
      meanComponent D q i (standardSKMarkedCompression z) * meanComponent D q j (standardSKMarkedCompression z) +
        armCovariance D q U (standardSKMarkedCompression z) i j := by
  cases U with
  | none =>
    filter_upwards with z
    have hm : Measurable (fun σ : Configuration D.N => (σ,σ)) := measurable_id.prodMk measurable_id
    rw [nativeArm, Kernel.map_apply _ hm, integral_map hm.aemeasurable
      (measurable_of_finite (fun σ : dualSpin D => Paper.spinSign (σ.1 i)*Paper.spinSign (σ.2 j))).aestronglyMeasurable]
    exact oldTerminalProduct_read D ht q i j z
  | some u =>
    filter_upwards [freshTerminalProduct_read D ht hN (hq u rfl) i j] with z hz
    rw [nativeArm, Kernel.integral_comp Integrable.of_finite]
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans hz
    rw [Kernel.prod_apply]
    exact integral_prod_mul (fun σ : Configuration D.N => Paper.spinSign (σ i))
      (fun σ : Configuration D.N => Paper.spinSign (σ j))

theorem nativeArm_coordinate_marginals (q : Level) (U : Option Level)
    (hq : ∀ u ∈ U, q ≤ u) (i : Fin D.N) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      (∫ σ, Paper.spinSign (σ.1 i) ∂nativeArm D ht q U (trialState D ht q z)) =
        meanComponent D q i (standardSKMarkedCompression z) ∧
      (∫ σ, Paper.spinSign (σ.2 i) ∂nativeArm D ht q U (trialState D ht q z)) =
        meanComponent D q i (standardSKMarkedCompression z) := by
  have hm := measurable_of_finite (fun σ : Configuration D.N => Paper.spinSign (σ i))
  have h := nativeArm_marginals D ht q U hq
  filter_upwards [nativeTerminal_coord D ht q i] with z hz
  refine ⟨?_,?_⟩
  · rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable, ← Kernel.fst_apply, h.1]
    exact hz
  · rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, ← Kernel.snd_apply, h.2]
    exact hz

end
end SKSharp.Thermal
