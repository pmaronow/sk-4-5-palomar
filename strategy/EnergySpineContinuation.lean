module
public import EnergySpineReadout

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Classical
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat.Spine
noncomputable section

variable {n : ℕ} {X : Type}
variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)

abbrev ActiveOutcome (n : ℕ) (T : CompactTree X) := Outcome (Configuration n) (shapeOf T).1

def continuationKernel (S : Spine X) (a : ClockLevel) (T : CompactTree X) :
    Kernel (AnisotropicDisorderBrownianSample n) (SideOutcome n S × ActiveOutcome n T) :=
  S.sideKernel D μ ×ₖ (kernel D μ (S.cut a) (shapeOf T).1 (shapeOf T).2).comap
    (anisotropicNativeObservation D μ (S.cut a)) (measurable_anisotropicNativeObservation D μ (S.cut a))

theorem continuationKernel_markov (S : Spine X) (a : ClockLevel) (T : CompactTree X) :
    IsMarkovKernel (S.continuationKernel D μ a T) := by
  let _ := S.sideKernel_markov D μ
  let _ := kernel_markov D μ (S.cut a) (shapeOf T).1 (shapeOf T).2
  unfold continuationKernel
  infer_instance

def continuationLaw (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (T : CompactTree X) :
    Measure (AnisotropicDisorderBrownianSample n × (SideOutcome n S × ActiveOutcome n T)) :=
  anisotropicMeasureSampleLaw D μ s₀ ⊗ₘ S.continuationKernel D μ a T

theorem continuationLaw_probability (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (T : CompactTree X) :
    IsProbabilityMeasure (S.continuationLaw D μ s₀ a T) := by
  let _ := S.continuationKernel_markov D μ a T
  unfold continuationLaw
  infer_instance

theorem continuationKernel_tensor (F : X → Configuration n → ℝ) (S : Spine X) (a : ClockLevel)
    (T : CompactTree X) (ω : AnisotropicDisorderBrownianSample n) :
    (∫ z, forestTensor F S.sideShape z.1 * tensor F (shapeOf T).1 z.2
      ∂S.continuationKernel D μ a T ω) =
      S.nativeWeight D μ F ω *
        conditionalTensor D μ F (S.cut a) T (anisotropicNativeObservation D μ (S.cut a) ω) := by
  let _ := S.sideKernel_markov D μ
  let _ := kernel_markov D μ (S.cut a) (shapeOf T).1 (shapeOf T).2
  rw [continuationKernel, Kernel.prod_apply, integral_prod_mul, sideKernel_tensor, Kernel.comap_apply,
    ← conditionalTensor_eq, realize_shapeOf]

def continuationShape (S : Spine X) (T : CompactTree X) : CompactShape X :=
  .fork (.cons (.fork S.sideShape) (.cons (shapeOf T).1 .nil))

theorem continuationShape_labels (S : Spine X) (T : CompactTree X) :
    shapeLabels (S.continuationShape T) = (S.plug T).labels := by
  rw [plug_labels]
  simp only [continuationShape, shapeLabels, forestShapeLabels, sideShape_labels, add_zero]
  rw [← labels_realize _ (shapeOf T).2, realize_shapeOf]

def readContinuation (S : Spine X) (T : CompactTree X) :
    AnisotropicDisorderBrownianSample n × (SideOutcome n S × ActiveOutcome n T) →
      Outcome (Configuration n) (S.continuationShape T) :=
  fun y => (y.2.1,y.2.2,())

theorem readContinuation_measurable (S : Spine X) (T : CompactTree X) :
    Measurable (S.readContinuation (n := n) T) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const)

theorem namedContinuation_tensor (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (T : CompactTree X)
    (F : X → Configuration n → ℝ) :
    let U := shapeOf (S.plug T)
    (∫ σ, tensor F U.1 σ ∂spinLaw D μ s₀ U.1 U.2) =
      ∫ y, tensor F (S.continuationShape T) (S.readContinuation T y) ∂S.continuationLaw D μ s₀ 0 T := by
  dsimp only
  rw [conditionalTensor_root, realize_shapeOf, S.native_root_tensor D μ F s₀ hS T]
  let _ := outcomeSingleton (S := Configuration n) (S.continuationShape T)
  let _ := S.continuationLaw_probability D μ s₀ 0 T
  let _ := S.continuationKernel_markov D μ 0 T
  let g := tensor F (S.continuationShape T)
  have hi : Integrable (g ∘ S.readContinuation T) (S.continuationLaw D μ s₀ 0 T) :=
    (Integrable.of_finite (f := g) (μ := (S.continuationLaw D μ s₀ 0 T).map (S.readContinuation T))).comp_measurable
      (S.readContinuation_measurable T)
  change _ = ∫ y, (g ∘ S.readContinuation T) y ∂(anisotropicMeasureSampleLaw D μ s₀ ⊗ₘ
    S.continuationKernel D μ 0 T)
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change _ = ∫ z, forestTensor F S.sideShape z.1 * (tensor F (shapeOf T).1 z.2 * 1)
    ∂S.continuationKernel D μ 0 T ω
  simpa only [mul_one] using (S.continuationKernel_tensor D μ F 0 T ω).symm

theorem namedContinuation_integral (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (T : CompactTree X)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ x ∈ M, (S.plug T).labels.count x = 1) :
    let U := shapeOf (S.plug T)
    (∫ σ, F (readNames M U.1 σ) ∂spinLaw D μ s₀ U.1 U.2) =
      ∫ y, F (readNames M (S.continuationShape T) (S.readContinuation T y))
        ∂S.continuationLaw D μ s₀ 0 T := by
  dsimp only
  let U := shapeOf (S.plug T)
  let _ := spinLaw_probability D μ s₀ U.1 U.2
  let _ := S.continuationLaw_probability D μ s₀ 0 T
  let _ := S.continuationKernel_markov D μ 0 T
  have hMU (x : X) (hx : x ∈ M) : (shapeLabels U.1).count x = 1 := by
    rw [← labels_realize _ U.2, realize_shapeOf]
    exact hM x hx
  have hMS (x : X) (hx : x ∈ M) : (shapeLabels (S.continuationShape T)).count x = 1 := by
    rw [continuationShape_labels]
    exact hM x hx
  let _ := outcomeSingleton (S := Configuration n) (S.continuationShape T)
  rw [← joint_integral M F U.1 _ hMU]
  have hT (a : Assignment (Configuration n) M) :
      (∫ σ, tensor (indicatorObs (fun _ _ => 1) M a) U.1 σ ∂spinLaw D μ s₀ U.1 U.2) =
        ∫ y, tensor (indicatorObs (fun _ _ => 1) M a) (S.continuationShape T) (S.readContinuation T y)
          ∂S.continuationLaw D μ s₀ 0 T :=
    S.namedContinuation_tensor D μ s₀ hS T _
  trans ∑ a : Assignment (Configuration n) M, ∫ y, F a *
    tensor (indicatorObs (fun _ _ => 1) M a) (S.continuationShape T) (S.readContinuation T y) ∂S.continuationLaw D μ s₀ 0 T
  · refine Finset.sum_congr rfl fun a _ => ?_
    exact (congrArg (fun g : ℝ => F a*g) (hT a)).trans (integral_const_mul _ _).symm
  · have hi (a : Assignment (Configuration n) M) :
        Integrable (fun y => F a * tensor (indicatorObs (fun _ _ => 1) M a)
          (S.continuationShape T) (S.readContinuation T y)) (S.continuationLaw D μ s₀ 0 T) :=
      (Integrable.of_finite (f := fun z => F a * tensor (indicatorObs (fun _ _ => 1) M a)
        (S.continuationShape T) z) (μ := (S.continuationLaw D μ s₀ 0 T).map (S.readContinuation T))).comp_measurable
          (S.readContinuation_measurable T)
    rw [← integral_finsetSum _ (fun a _ => hi a)]
    exact integral_congr_ae (.of_forall fun y => sum_indicator_tensor M F _ _ hMS)

end
end SKSharp.Heat.Spine
