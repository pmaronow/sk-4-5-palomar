module
public import ShortMixedForkWeighted
public import ShortMixedDoublePath
public import ShortMixedProjectedMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape Thermal SKSharp.Scalar SKSharp.Energy
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

theorem Spine.forkLaw_conditional (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (F : SideOutcome n S → ℝ) (G : AnisotropicDisorderBrownianSample n × ForkOutcome n P → ℝ)
    (hG : Measurable G) {B : ℝ} (hGB : ∀ y,‖G y‖≤B) :
    (∫ y,F y.2.1*G (y.1,y.2.2) ∂S.forkLaw D μ s p P) =
      ∫ ω,(∫ y,F y ∂S.sideKernel D μ ω) *
        (∫ z,G (ω,z) ∂forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2
          (anisotropicNativeObservation D μ p ω)) ∂anisotropicMeasureSampleLaw D μ s := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf P).1
  let _ := S.forkKernel_markov D μ p P
  let _ := S.sideKernel_markov D μ
  let _ := forestKernel_markov D μ p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.forkLaw_probability D μ s p P
  let C := ∑ y : SideOutcome n S,‖F y‖
  have hB (y : SideOutcome n S) : ‖F y‖≤C := Finset.single_le_sum (fun z _ => norm_nonneg (F z)) (Finset.mem_univ y)
  have hi : Integrable (fun y => F y.2.1*G (y.1,y.2.2)) (S.forkLaw D μ s p P) :=
    Integrable.of_bound (((measurable_of_finite F).comp measurable_snd.fst).mul
        (hG.comp (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable (C*B)
      (.of_forall fun y => (norm_mul _ _).trans_le
        (mul_le_mul (hB y.2.1) (hGB (y.1,y.2.2)) (norm_nonneg _) ((norm_nonneg _).trans (hB y.2.1))))
  unfold Spine.forkLaw
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [Spine.forkKernel,Kernel.prod_apply,Kernel.comap_apply]
    exact integral_prod_mul F (fun z => G (ω,z))

variable (D : Trial) (ht : 0<D.ρ)

def forkResidual (p : Level) (P : CompactForest X) (x y : X)
    (v : AnisotropicDisorderBrownianSample D.N × Spine.ForkOutcome D.N P) : ℝ :=
  forkPairTest D p (forestShapeOf P).1 x y v.2 - Sites.anchorPredictor D ht p v.1

theorem forkResidual_measurable (p : Level) (P : CompactForest X) (x y : X) :
    Measurable (forkResidual D ht p P x y) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  exact ((measurable_of_finite (forkPairTest D p (forestShapeOf P).1 x y)).comp measurable_snd).sub
    ((Sites.anchorPredictor_measurable D ht p).comp measurable_fst)

theorem forkResidual_bound (p : Level) (P : CompactForest X) (x y : X)
    (v : AnisotropicDisorderBrownianSample D.N × Spine.ForkOutcome D.N P) : ‖forkResidual D ht p P x y v‖≤4 := by
  unfold forkResidual forkPairTest
  exact (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D p _)
    (Sites.anchorPredictor_bound D ht p _)).trans_eq (by norm_num))

theorem Spine.forkResidual_square (S : Spine X) (p : Level) (P : CompactForest X) (hP : P.forward p)
    (x y : X) (hs : separatedAtFork x y P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1) (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (H : SideOutcome D.N S → ℝ) :
    let M := trialCompleted D ht
    let μ := D.profile.val
    (∫ z,H z.2.1*(forkResidual D ht p P x y (z.1,z.2.2))^2 ∂S.forkLaw M μ D.s p P) =
      ∫ ω, S.prefixRead D ht H ω * nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
        ∂anisotropicMeasureSampleLaw M μ D.s := by
  intro M μ
  have h := S.forkLaw_conditional M μ D.s p P H (fun z => (forkResidual D ht p P x y z)^2)
    ((forkResidual_measurable D ht p P x y).pow_const 2)
    (fun z => (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) (forkResidual_bound D ht p P x y z) 2).trans_eq
      (show (4:ℝ)^2=16 by norm_num)))
  rw [h]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only [Spine.prefixRead]
    congr 1
    exact forkPairTest_residual_square D ht p (forestShapeOf P).1 (forestShapeOf P).2 hP x y
      ((separatesPair_iff_realize x y _ _).mpr (by rwa [realize_forestShapeOf])) hx hy
      (anisotropicNativeObservation M μ p ω)

theorem Spine.forkResidual_square_path (S : Spine X) (hS : S.sideOrdered)
    (p : Level) (P : CompactForest X) (hP : P.forward p) (x y : X) (hs : separatedAtFork x y P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1) (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (H : SideOutcome D.N S → ℝ) :
    let M := trialCompleted D ht
    let μ := D.profile.val
    (∫ z,H z.2.1*(forkResidual D ht p P x y (z.1,z.2.2))^2 ∂S.forkLaw M μ D.s p P) =
      ∫ ω, (∫ z,H z ∂S.trialSideKernel D ω)*Energy.drawThermal D p ω ∂Path.law D := by
  intro M μ
  rw [S.forkResidual_square D ht p P hP x y hs hx hy H]
  let F (ω : AnisotropicDisorderBrownianSample D.N) :=
    S.prefixRead D ht H ω * nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
  let G (ω : Sample D) := (∫ z,H z ∂S.trialSideKernel D ω)*Sites.rawDrawThermal D p ω
  have hFm : Measurable F := (S.prefixRead_measurable D ht H).mul
    ((nativeForkVariance_measurable D ht p).comp (measurable_anisotropicNativeObservation M μ p))
  have hGm : Measurable G := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    exact ((measurable_of_finite H).stronglyMeasurable.integral_kernel.measurable).mul (Sites.rawDrawThermal_measurable D p)
  calc
    _ = ∫ ω,F ω ∂anisotropicMeasureSampleLaw M μ D.s := rfl
    _ = ∫ ω,G ω ∂physicalLaw D := by
      rw [← (measurePreserving_anisotropicMeasureSpinPathLaw_fst M μ D.s).map_eq,← trialNativeLaw_compression D ht,
        integral_map measurable_fst.aemeasurable hFm.aestronglyMeasurable,
        integral_map measurable_standardSKMarkedCompression.aemeasurable hGm.aestronglyMeasurable]
      apply integral_congr_ae
      have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
        ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
      filter_upwards [nativeForkVariance_ae D ht p,hMP.quasiMeasurePreserving.ae (Sites.rawDrawThermal_eq_ae D p)]
        with z hz hR
      change (S.prefixRead D ht H z.1)*nativeForkVariance D ht p (trialState D ht p z)=G (standardSKMarkedCompression z)
      rw [hz,hR]
      unfold G Spine.prefixRead
      rw [S.trialSideKernel_completed D ht hS z]
    _ = ∫ ω,G ω ∂Path.law D := (integral_measure_completion (physicalLaw D) G hGm).symm
    _ = _ := integral_congr_ae ((Sites.rawDrawThermal_eq_ae D p).mono fun ω hw => by simp only [G,hw])

end
end SKSharp.Heat
