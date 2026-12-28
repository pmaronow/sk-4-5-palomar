module
public import EnergySpineContinuation

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Classical
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat.Spine
noncomputable section

variable {n : ℕ} {X : Type}
variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

theorem native_root_fork (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0)
    {p : ClockLevel} (hp : S.cut 0 ≤ p) (P : CompactForest X) (F : X → Configuration n → ℝ) :
    (∫ z, conditionalTensor D μ F 0 (S.plug (.fork p P)) z ∂anisotropicObservationInitialLaw D μ s₀) =
      ∫ ω, S.nativeWeight D μ F ω * conditionalForestTensor D μ F p P
        (anisotropicNativeObservation D μ p ω) ∂anisotropicMeasureSampleLaw D μ s₀ := by
  rw [S.native_root_tensor D μ F s₀ hS, conditionalTensor]
  obtain ⟨hm, B, _, hb⟩ := conditionalForestTensor_data D μ F p P
  obtain ⟨C, _, hc⟩ := S.nativeWeight_bound D μ F
  exact Thermal.nativeWeightedTransition D μ s₀ hp (S.nativeWeight_adapted D μ F 0 hS) hc hm hb

abbrev ForkOutcome (n : ℕ) (P : CompactForest X) := ForestOutcome (Configuration n) (forestShapeOf P).1

def forkKernel (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    Kernel (AnisotropicDisorderBrownianSample n) (SideOutcome n S × ForkOutcome n P) :=
  S.sideKernel D μ ×ₖ (forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2).comap
    (anisotropicNativeObservation D μ p) (measurable_anisotropicNativeObservation D μ p)

theorem forkKernel_markov (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    IsMarkovKernel (S.forkKernel D μ p P) := by
  let _ := S.sideKernel_markov D μ
  let _ := forestKernel_markov D μ p (forestShapeOf P).1 (forestShapeOf P).2
  unfold forkKernel
  infer_instance

def forkLaw (s₀ : ℝ) (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    Measure (AnisotropicDisorderBrownianSample n × (SideOutcome n S × ForkOutcome n P)) :=
  anisotropicMeasureSampleLaw D μ s₀ ⊗ₘ S.forkKernel D μ p P

theorem forkLaw_probability (s₀ : ℝ) (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    IsProbabilityMeasure (S.forkLaw D μ s₀ p P) := by
  let _ := S.forkKernel_markov D μ p P
  unfold forkLaw
  infer_instance

theorem forkLaw_factor (s₀ : ℝ) (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (F : SideOutcome n S → ℝ) (G : ForkOutcome n P → ℝ) :
    (∫ y, F y.2.1 * G y.2.2 ∂S.forkLaw D μ s₀ p P) =
      ∫ ω, (∫ y, F y ∂S.sideKernel D μ ω) *
        (∫ z, G z ∂(forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2)
          (anisotropicNativeObservation D μ p ω)) ∂anisotropicMeasureSampleLaw D μ s₀ := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf P).1
  let _ := S.forkKernel_markov D μ p P
  let _ := S.sideKernel_markov D μ
  let _ := forestKernel_markov D μ p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.forkLaw_probability D μ s₀ p P
  let proj : AnisotropicDisorderBrownianSample n × (SideOutcome n S × ForkOutcome n P) →
      SideOutcome n S × ForkOutcome n P := Prod.snd
  let f : SideOutcome n S × ForkOutcome n P → ℝ := fun z => F z.1 * G z.2
  have hi : Integrable (f ∘ proj) (S.forkLaw D μ s₀ p P) :=
    (Integrable.of_finite (f := f) (μ := (S.forkLaw D μ s₀ p P).map proj)).comp_measurable measurable_snd
  rw [show (∫ y, F y.2.1 * G y.2.2 ∂S.forkLaw D μ s₀ p P) =
    ∫ ω, ∫ z, F z.1 * G z.2 ∂S.forkKernel D μ p P ω ∂anisotropicMeasureSampleLaw D μ s₀ from
      Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  rw [forkKernel, Kernel.prod_apply, integral_prod_mul, Kernel.comap_apply]

def readFork (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    AnisotropicDisorderBrownianSample n × (SideOutcome n S × ForkOutcome n P) →
      Outcome (Configuration n) (S.continuationShape (.fork p P)) :=
  fun y => (y.2.1,y.2.2,())

theorem readFork_measurable (S : Spine X) (p : ClockLevel) (P : CompactForest X) :
    Measurable (S.readFork (n := n) p P) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)

theorem namedFork_tensor (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0)
    {p : ClockLevel} (hp : S.cut 0 ≤ p) (P : CompactForest X)
    (F : X → Configuration n → ℝ) :
    let U := shapeOf (S.plug (.fork p P))
    (∫ σ, tensor F U.1 σ ∂spinLaw D μ s₀ U.1 U.2) =
      ∫ y, tensor F (S.continuationShape (.fork p P)) (S.readFork p P y)
          ∂S.forkLaw D μ s₀ p P := by
  dsimp only
  rw [conditionalTensor_root, realize_shapeOf, S.native_root_fork D μ s₀ hS hp P F]
  change _ = ∫ y, forestTensor F S.sideShape y.2.1 *
    (forestTensor F (forestShapeOf P).1 y.2.2 * 1) ∂S.forkLaw D μ s₀ p P
  simp only [mul_one]
  rw [S.forkLaw_factor D μ s₀ p P]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  rw [S.sideKernel_tensor D μ F, ← conditionalForestTensor_eq, realize_forestShapeOf]

theorem namedFork_integral (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0)
    {p : ClockLevel} (hp : S.cut 0 ≤ p) (P : CompactForest X)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x ∈ M, (S.plug (.fork p P)).labels.count x = 1) :
    let U := shapeOf (S.plug (.fork p P))
    (∫ σ, F (readNames M U.1 σ) ∂spinLaw D μ s₀ U.1 U.2) =
      ∫ y, F (readNames M (S.continuationShape (.fork p P)) (S.readFork p P y))
        ∂S.forkLaw D μ s₀ p P := by
  dsimp only
  let T : CompactTree X := .fork p P
  let U := shapeOf (S.plug T)
  let _ := spinLaw_probability D μ s₀ U.1 U.2
  let _ := S.forkLaw_probability D μ s₀ p P
  have hMU (x : X) (hx : x ∈ M) : (shapeLabels U.1).count x = 1 := by
    rw [← labels_realize _ U.2, realize_shapeOf]
    exact hM x hx
  have hMS (x : X) (hx : x ∈ M) : (shapeLabels (S.continuationShape T)).count x = 1 := by
    rw [continuationShape_labels]
    exact hM x hx
  let _ := outcomeSingleton (S := Configuration n) (S.continuationShape T)
  rw [← joint_integral M F U.1 _ hMU]
  trans ∑ a : Assignment (Configuration n) M, ∫ y, F a *
    tensor (indicatorObs (fun _ _ => 1) M a) (S.continuationShape T) (S.readFork p P y)
      ∂S.forkLaw D μ s₀ p P
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact (congrArg (fun g : ℝ => F a*g) (S.namedFork_tensor D μ s₀ hS hp P _)).trans
      (integral_const_mul _ _).symm
  · have hi (a : Assignment (Configuration n) M) :
        Integrable (fun y => F a * tensor (indicatorObs (fun _ _ => 1) M a)
          (S.continuationShape T) (S.readFork p P y)) (S.forkLaw D μ s₀ p P) :=
      (Integrable.of_finite (f := fun z => F a * tensor (indicatorObs (fun _ _ => 1) M a)
        (S.continuationShape T) z) (μ := (S.forkLaw D μ s₀ p P).map (S.readFork p P))).comp_measurable
          (S.readFork_measurable p P)
    rw [← integral_finsetSum _ (fun a _ => hi a)]
    exact integral_congr_ae (.of_forall fun y => sum_indicator_tensor M F _ _ hMS)

end
end SKSharp.Heat.Spine
