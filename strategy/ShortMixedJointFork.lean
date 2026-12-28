module
public import ShortMixedForkThermal
public import ShortThermalLater

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology ENNReal

namespace SKSharp.Heat
noncomputable section

open CompactShape Thermal SKSharp.Scalar
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

abbrev Spine.ForkSample (n : ℕ) (S : Spine X) (P : CompactForest X) :=
  AnisotropicDisorderBrownianSample n × (Spine.SideOutcome n S × Spine.ForkOutcome n P)

theorem Spine.forkLaw_integral (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (S : Spine X) (p : ClockLevel) (P : CompactForest X)
    (F : Spine.ForkSample n S P → ℝ) (hF : Measurable F) {B : ℝ} (hB : ∀ z,‖F z‖≤B) :
    (∫ z,F z ∂S.forkLaw D μ s p P) =
      ∫ ω,∫ side,∫ active,F (ω,(side,active)) ∂forestKernel D μ p (forestShapeOf P).1 (forestShapeOf P).2
        (anisotropicNativeObservation D μ p ω) ∂S.sideKernel D μ ω ∂anisotropicMeasureSampleLaw D μ s := by
  let _ := forestOutcomeSingleton (S := Configuration n) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration n) (forestShapeOf P).1
  let _ := S.forkKernel_markov D μ p P
  let _ := S.sideKernel_markov D μ
  let _ := forestKernel_markov D μ p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.forkLaw_probability D μ s p P
  have hi := Integrable.of_bound (μ := S.forkLaw D μ s p P) hF.aestronglyMeasurable B (.of_forall hB)
  unfold Spine.forkLaw
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  exact .of_forall fun ω => by
    dsimp only
    rw [Spine.forkKernel,Kernel.prod_apply,Kernel.comap_apply]
    exact integral_prod _ Integrable.of_finite

variable (D : Trial) (ht : 0<D.ρ)

theorem Spine.forkResidual_mean_zero_at (p : Level) (P : CompactForest X) (hP : P.forward p)
    (x y : X) (hs : separatedAtFork x y P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1) (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (ω : AnisotropicDisorderBrownianSample D.N) :
    ∫ u,forkResidual D ht p P x y (ω,u) ∂forestKernel (trialCompleted D ht) D.profile.val p
      (forestShapeOf P).1 (forestShapeOf P).2 (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω) = 0 := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ := forestKernel_markov (trialCompleted D ht) D.profile.val p (forestShapeOf P).1 (forestShapeOf P).2
  unfold forkResidual
  dsimp only
  rw [integral_sub Integrable.of_finite (integrable_const _),integral_const,probReal_univ,smul_eq_mul,one_mul,
    forkPairTest_integral D ht p (forestShapeOf P).1 (forestShapeOf P).2 hP x y
      ((separatesPair_iff_realize x y _ _).mpr (by rwa [realize_forestShapeOf])) hx hy]
  exact sub_self _

theorem Spine.forkResidual_known_integral_zero (S : Spine X) (p : Level) (P : CompactForest X) (hP : P.forward p)
    (x y : X) (hs : separatedAtFork x y P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1) (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (F : AnisotropicDisorderBrownianSample D.N × SideOutcome D.N S → ℝ)
    (hF : Measurable F) {B : ℝ} (hB : ∀ z,‖F z‖≤B) :
    ∫ z,F (z.1,z.2.1)*forkResidual D ht p P x y (z.1,z.2.2)
        ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p P=0 := by
  have hm : Measurable (fun z : Spine.ForkSample D.N S P => F (z.1,z.2.1)*forkResidual D ht p P x y (z.1,z.2.2)) :=
    (hF.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((forkResidual_measurable D ht p P x y).comp (measurable_fst.prodMk measurable_snd.snd))
  rw [S.forkLaw_integral (trialCompleted D ht) D.profile.val D.s p P _ hm
    (fun v => (norm_mul _ _).trans_le (mul_le_mul (hB (v.1,v.2.1)) (forkResidual_bound D ht p P x y (v.1,v.2.2))
      (norm_nonneg _) ((norm_nonneg _).trans (hB (v.1,v.2.1)))))]
  simp_rw [integral_const_mul,Spine.forkResidual_mean_zero_at D ht p P hP x y hs hx hy,mul_zero,integral_zero]

theorem Spine.forkResidual_abs_product (S : Spine X) (hS : S.sideOrdered)
    (p : Level) (P : CompactForest X) (hP : P.forward p) (x y : X) (hs : separatedAtFork x y P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1) (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (H : SideOutcome D.N S → ℝ) (F : Spine.ForkSample D.N S P → ℝ)
    (hF : MemLp F 2 (S.forkLaw (trialCompleted D ht) D.profile.val D.s p P)) :
    let μ := S.forkLaw (trialCompleted D ht) D.profile.val D.s p P
    |∫ z, (H z.2.1*forkResidual D ht p P x y (z.1,z.2.2))*F z ∂μ| ≤
      Real.sqrt (∫ ω,(∫ side,(H side)^2 ∂S.trialSideKernel D ω) * Energy.drawThermal D p ω ∂Path.law D)*
        Real.sqrt (∫ z,(F z)^2 ∂μ) := by
  intro μ
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p P
  let C := ∑ s : SideOutcome D.N S,‖H s‖
  let Z (z : Spine.ForkSample D.N S P) := H z.2.1*forkResidual D ht p P x y (z.1,z.2.2)
  have hB (s : SideOutcome D.N S) : ‖H s‖≤C := Finset.single_le_sum (fun z _ => norm_nonneg (H z)) (Finset.mem_univ s)
  have hZm : Measurable Z := ((measurable_of_finite H).comp measurable_snd.fst).mul
    ((forkResidual_measurable D ht p P x y).comp (measurable_fst.prodMk measurable_snd.snd))
  have hz : MemLp Z ⊤ μ := MemLp.of_bound hZm.aestronglyMeasurable (C*4) (.of_forall fun z =>
    (norm_mul _ _).trans_le (mul_le_mul (hB z.2.1) (forkResidual_bound D ht p P x y (z.1,z.2.2))
      (norm_nonneg _) ((norm_nonneg _).trans (hB z.2.1))))
  have he : (∫ z,(Z z)^2 ∂μ) =
      ∫ ω,(∫ side,(H side)^2 ∂S.trialSideKernel D ω)*Energy.drawThermal D p ω ∂Path.law D := by
    simp only [Z,mul_pow]
    exact S.forkResidual_square_path D ht hS p P hP x y hs hx hy (fun v => (H v)^2)
  have hb := Thermal.abs_product_integral (hz.mono_exponent (show (2:ℝ≥0∞)≤⊤ from le_top)) hF
  rw [he] at hb
  exact hb

end
end SKSharp.Heat
