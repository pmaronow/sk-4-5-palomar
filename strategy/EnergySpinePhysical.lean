module
public import EnergySpineFork
public import HeatSpinePhysical

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open scoped Classical
open SKSharp.Heat.CompactShape SKSharp.Thermal

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}

private theorem map_compProd_left {Ω Ω' T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T]
    (P : Measure Ω) [SFinite P] (f : Ω → Ω') (hf : Measurable f)
    (K : Kernel Ω' T) [IsSFiniteKernel K] :
    (P ⊗ₘ K.comap f hf).map (Prod.map f id) = P.map f ⊗ₘ K := by
  have hmap : Measurable (Prod.map f (id : T → T)) := hf.prodMap measurable_id
  ext E hE
  rw [Measure.map_apply hmap hE, Measure.compProd_apply (hE.preimage hmap), Measure.compProd_apply hE]
  rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  exact lintegral_congr (fun _ => rfl)

theorem trialSideSpinLaw_compression (D : Trial) (hρ : 0 < D.ρ) (S : Spine X)
    (K : Kernel (Sample D) (SideOutcome D.N S)) [IsMarkovKernel K]
    (hK : ∀ᵐ z ∂trialNativeLaw D hρ,
      S.sideKernel (trialCompleted D hρ) D.profile.val z.1 = K (standardSKMarkedCompression z)) :
    (S.sideSpinLaw (trialCompleted D hρ) D.profile.val D.s).map
      (Prod.map standardSKMarkedCompression id) = physicalLaw D ⊗ₘ K := by
  let P := trialNativeLaw D hρ
  let C := standardSKMarkedCompression (n := D.N)
  let f : AnisotropicDisorderBrownianSample D.N × Configuration D.N → AnisotropicDisorderBrownianSample D.N :=
    Prod.fst
  have hf : Measurable f := measurable_fst
  let L := S.sideKernel (trialCompleted D hρ) D.profile.val
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let _ : IsMarkovKernel L := S.sideKernel_markov _ _
  have hM : L.comap f hf =ᵐ[P] K.comap C measurable_standardSKMarkedCompression := hK
  rw [show S.sideSpinLaw (trialCompleted D hρ) D.profile.val D.s = P ⊗ₘ L.comap f hf from rfl,
    Measure.compProd_congr hM, map_compProd_left, trialNativeLaw_compression]

theorem trialForkLaw_compression (D : Trial) (hρ : 0 < D.ρ) (S : Spine X) (p : Level)
    (A : CompactForest X) (K : Kernel (Sample D) (SideOutcome D.N S × ForkOutcome D.N A)) [IsMarkovKernel K]
    (hK : ∀ᵐ z ∂trialNativeLaw D hρ,
      S.forkKernel (trialCompleted D hρ) D.profile.val p A z.1 = K (standardSKMarkedCompression z)) :
    ∃ ν : Measure ((AnisotropicDisorderBrownianSample D.N × Configuration D.N) ×
        (SideOutcome D.N S × ForkOutcome D.N A)),
      ν.map (Prod.map Prod.fst id) = S.forkLaw (trialCompleted D hρ) D.profile.val D.s p A ∧
      ν.map (Prod.map standardSKMarkedCompression id) = physicalLaw D ⊗ₘ K := by
  let P := trialNativeLaw D hρ
  let f : AnisotropicDisorderBrownianSample D.N × Configuration D.N → AnisotropicDisorderBrownianSample D.N :=
    Prod.fst
  have hf : Measurable f := measurable_fst
  let L := S.forkKernel (trialCompleted D hρ) D.profile.val p A
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  let _ : IsMarkovKernel L := S.forkKernel_markov _ _ p A
  refine ⟨P ⊗ₘ L.comap f hf, ?_, ?_⟩
  · change (P ⊗ₘ L.comap f hf).map (Prod.map f id) = _
    rw [map_compProd_left, (measurePreserving_anisotropicMeasureSpinPathLaw_fst
       (trialCompleted D hρ) D.profile.val D.s).map_eq]
    rfl
  · have hM : L.comap f hf =ᵐ[P]
        K.comap standardSKMarkedCompression measurable_standardSKMarkedCompression := hK
    rw [Measure.compProd_congr hM, map_compProd_left, trialNativeLaw_compression]

def readPhysicalFork (D : Trial) (S : Spine X) (p : Level) (A : CompactForest X) :
    Sample D × (SideOutcome D.N S × ForkOutcome D.N A) →
      Outcome (Configuration D.N) (S.continuationShape (.fork p A)) :=
  fun y => (y.2.1,y.2.2,())

theorem readPhysicalFork_measurable (D : Trial) (S : Spine X) (p : Level) (A : CompactForest X) :
    Measurable (S.readPhysicalFork D p A) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)

theorem trialNamedFork_integral (D : Trial) (hρ : 0 < D.ρ) (S : Spine X) (hS : S.ordered 0)
    {p : Level} (hp : S.cut 0 ≤ p) (A : CompactForest X)
    (K : Kernel (Sample D) (SideOutcome D.N S × ForkOutcome D.N A)) [IsMarkovKernel K]
    (hK : ∀ᵐ z ∂trialNativeLaw D hρ,
      S.forkKernel (trialCompleted D hρ) D.profile.val p A z.1 = K (standardSKMarkedCompression z))
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x ∈ M, (S.plug (.fork p A)).labels.count x = 1) :
    let U := shapeOf (S.plug (.fork p A))
    (∫ σ, F (readNames M U.1 σ) ∂spinLaw (trialCompleted D hρ) D.profile.val D.s U.1 U.2) =
      ∫ y, F (readNames M (S.continuationShape (.fork p A)) (S.readPhysicalFork D p A y))
        ∂(physicalLaw D ⊗ₘ K) := by
  dsimp only
  rw [S.namedFork_integral (trialCompleted D hρ) D.profile.val D.s hS hp A M F hM]
  obtain ⟨ν, hν, hν'⟩ := S.trialForkLaw_compression D hρ p A K hK
  rw [← hν, ← hν']
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p A))
  let f := fun z => F (readNames M (S.continuationShape (.fork p A)) z)
  have hf : Measurable f := measurable_of_finite _
  have h₁ : Measurable (Prod.map
      (Prod.fst : AnisotropicDisorderBrownianSample D.N × Configuration D.N → AnisotropicDisorderBrownianSample D.N)
      (id : SideOutcome D.N S × ForkOutcome D.N A → SideOutcome D.N S × ForkOutcome D.N A)) :=
    measurable_fst.prodMap measurable_id
  have h₂ := (measurable_standardSKMarkedCompression (n := D.N)).prodMap
    (measurable_id (α := SideOutcome D.N S × ForkOutcome D.N A))
  change (∫ y, (f ∘ S.readFork p A) y ∂ν.map (Prod.map Prod.fst id)) =
    ∫ y, (f ∘ S.readPhysicalFork D p A) y ∂ν.map (Prod.map standardSKMarkedCompression id)
  rw [integral_map h₁.aemeasurable (hf.comp (S.readFork_measurable p A)).aestronglyMeasurable,
    integral_map h₂.aemeasurable (hf.comp (S.readPhysicalFork_measurable D p A)).aestronglyMeasurable]
  rfl

end
end SKSharp.Heat.Spine
