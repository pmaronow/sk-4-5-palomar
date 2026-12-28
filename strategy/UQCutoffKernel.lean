module
public import EnergySpineVector
public import EnergyForestMarginal
import all SKUpper.Assemblies.II.ArbitraryFiniteSKTail
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

open private standardSKDisorderCompression_surjective from SKUpper.Assemblies.II.ArbitraryFiniteSKTail

private theorem completedState_surj (D : Trial) (hρ : 0 < D.ρ) :
    Function.Surjective (completedState (n := D.N) D.β (oldTime D)) := by
  intro z
  obtain ⟨c,hc⟩ := standardSKDisorderCompression_surjective D.positiveSize z.1
  let a := Real.sqrt ((1-oldTime D)*D.β^2)
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr
    (mul_pos (sub_pos.mpr ht) (sq_pos_of_pos D.positiveBeta))).ne'
  refine ⟨(c,a⁻¹ • z.2),Prod.ext hc ?_⟩
  change a • (a⁻¹ • z.2) = z.2
  rw [smul_smul,mul_inv_cancel₀ ha,one_smul]

private theorem kernel_eq_of_comap {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] {f : A → B} (hf : Measurable f) (hOnto : Function.Surjective f)
    {K L : Kernel B E} (h : K.comap f hf = L.comap f hf) : K = L := by
  ext z S hS
  obtain ⟨y,rfl⟩ := hOnto z
  exact congrArg (fun J : Kernel A E => J y S) h

private theorem compactTree_cutoff_comp {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) {q b : Level} (hqb : q ≤ b)
    (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t) :
    kernel D μ b T t ∘ₖ anisotropicObservationTransition D μ q b = kernel D μ q T t := by
  cases T with
  | leaf A =>
    change anisotropicObservationTerminalSpinKernel D μ b ∘ₖ anisotropicObservationTransition D μ q b =
      anisotropicObservationTerminalSpinKernel D μ q
    unfold anisotropicObservationTerminalSpinKernel
    rw [Kernel.comp_assoc,anisotropicObservationTransition_semigroup _ _ q b 1 hqb b.property.2]
  | fork P =>
    change b ≤ t.1 ∧ _ at h
    rw [kernel,kernel,Kernel.comp_assoc,
      anisotropicObservationTransition_semigroup _ _ q b t.1 hqb h.1]

theorem physical_tree_cutoff_comp {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    {q b : Level} (hqb : q ≤ b) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t) :
    trialTreeKernel D b T t ∘ₖ vectorTrialTransition D q b = trialTreeKernel D q T t := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hqbT : clockOrdered q T t := by
    cases T with
    | leaf => trivial
    | fork P => exact ⟨hqb.trans h.1,h.2⟩
  refine kernel_eq_of_comap (completedState_measurable D.β (oldTime D))
    (completedState_surj D hρ) ?_
  rw [← comap_comp_from_map _ _ _ _
    (completed_transition_map D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht q b hqb)]
  rw [← trialTreeKernel_completed D hρ b T t h,
    compactTree_cutoff_comp _ _ hqb T t h,trialTreeKernel_completed D hρ q T t hqbT]

theorem physical_tree_name_kernel {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    (b : Level) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (x : X) (hx : (shapeLabels T).count x = 1) :
    (trialTreeKernel D b T t).map (fun z => readName T z x) =
      cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) b := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  have hf : Measurable (fun z : Outcome (Configuration D.N) T => readName T z x) := measurable_of_finite _
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  refine kernel_eq_of_comap (completedState_measurable D.β (oldTime D))
    (completedState_surj D hρ) ?_
  have hk := kernel_readName (trialCompleted D hρ) D.profile.val b T t h x hx
  rw [trialTreeKernel_completed D hρ b T t h,← Kernel.comap_map_comm _ (completedState_measurable D.β (oldTime D)) hf,
    completed_endpoint_spin D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht b] at hk
  exact hk

def physical_cutoff_kernel {X : Type} (D : Trial) (q b : Level)
    (T : CompactShape X) (t : clocks T) :
    Kernel (Sample D) (VectorState D.N × Outcome (Configuration D.N) T) :=
  ((vectorTrialTransition D q b) ⊗ₖ
      Kernel.prodMkLeft (VectorState D.N) (trialTreeKernel D b T t)).comap
    (vectorTrialObservation D q ∘ Prod.fst) ((vectorTrialObservation_measurable D q).comp measurable_fst)

theorem physical_cutoff_kernel_markov {X : Type} (D : Trial) (q b : Level)
    (T : CompactShape X) (t : clocks T) : IsMarkovKernel (physical_cutoff_kernel D q b T t) := by
  let _ := trialTreeKernel_markov D b T t
  let _ : IsMarkovKernel (vectorTrialTransition D q b) := FourPapersCommon.isMarkovKernel_independentNoiseKernel _ _
    (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) q b)
  unfold physical_cutoff_kernel
  infer_instance

private theorem physical_cutoff_kernel_apply {X : Type} (D : Trial) (q b : Level)
    (T : CompactShape X) (t : clocks T) (z : Sample D) :
    physical_cutoff_kernel D q b T t z =
      vectorTrialTransition D q b (vectorTrialObservation D q z.1) ⊗ₘ trialTreeKernel D b T t := by
  let _ := trialTreeKernel_markov D b T t
  let _ : IsMarkovKernel (vectorTrialTransition D q b) := FourPapersCommon.isMarkovKernel_independentNoiseKernel _ _
    (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) q b)
  ext A hA
  rw [physical_cutoff_kernel,Kernel.comap_apply,Kernel.compProd_apply hA,Measure.compProd_apply hA]
  rfl

theorem physical_cutoff_spin_marginal {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    {q b : Level} (hqb : q ≤ b) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (z : Sample D) :
    (physical_cutoff_kernel D q b T t z).map Prod.snd =
      trialTreeKernel D q T t (vectorTrialObservation D q z.1) := by
  let _ := trialTreeKernel_markov D b T t
  let _ : IsMarkovKernel (vectorTrialTransition D q b) := FourPapersCommon.isMarkovKernel_independentNoiseKernel _ _
    (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) q b)
  rw [physical_cutoff_kernel_apply,← Measure.snd,Measure.snd_compProd]
  change (trialTreeKernel D b T t ∘ₖ vectorTrialTransition D q b)
    (vectorTrialObservation D q z.1) = _
  rw [physical_tree_cutoff_comp D hρ hqb T t h]

theorem physical_cutoff_named_record {X : Type} (D : Trial) (hρ : 0 < D.ρ)
    (q b : Level) (T : CompactShape X) (t : clocks T) (h : clockOrdered b T t)
    (x : X) (hx : (shapeLabels T).count x = 1) (z : Sample D) :
    (physical_cutoff_kernel D q b T t z).map (Prod.map id (fun s => readName T s x)) =
      momentBranchKernel D q b z := by
  let _ := outcomeSingleton (S := Configuration D.N) T
  let _ := trialTreeKernel_markov D b T t
  let _ : IsMarkovKernel (vectorTrialTransition D q b) := FourPapersCommon.isMarkovKernel_independentNoiseKernel _ _
    (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) q b)
  rw [physical_cutoff_kernel_apply,← Measure.compProd_map (measurable_of_finite _),
    physical_tree_name_kernel D hρ b T t h x hx]
  have hClock : fieldSpeed D.β D.ρ = (1-oldTime D)*D.β^2 := by
    unfold fieldSpeed oldTime
    ring
  unfold momentBranchKernel
  rw [Kernel.comap_apply,hClock]
  change _ = (vectorTrialTransition D q b ⊗ₖ Kernel.prodMkLeft (VectorState D.N)
    (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) b))
    (vectorTrialObservation D q z.1)
  ext A hA
  rw [Kernel.compProd_apply hA,Measure.compProd_apply hA]
  rfl

end
end SKSharp.UpperFlank
