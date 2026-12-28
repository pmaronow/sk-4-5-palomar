module
public import ShortMixedForkPrice
public import EnergyTrimClock

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Scalar SKSharp.Path

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

theorem centeredDrawOverlap_bound (D : Trial) (p : Level) (z : PairSpin D) :
    ‖centeredDrawOverlap D p z‖ ≤ 2 := by
  rw [Real.norm_eq_abs]
  unfold centeredDrawOverlap
  have hR := SpinGlass.Targets.abs_overlap_le_one D.positiveSize z.1 z.2
  change |overlap D.N z.1 z.2| ≤ 1 at hR
  obtain ⟨h₀,h₁⟩ := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) p
  have hg : |expectedSelfOverlap D p| ≤ 1 := (abs_of_nonneg h₀).trans_le h₁
  exact (abs_sub _ _).trans (by linarith)

theorem nativeForkPredictor_bound (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (v : AnisotropicObservationState D.N) :
    ‖nativeForkPredictor D ht p v‖ ≤ 2 := by
  unfold nativeForkPredictor nativePairRead
  let _ : IsMarkovKernel (nativeTerminal D ht p) := inferInstance
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (nativeTerminal D ht p ×ₖ nativeTerminal D ht p) v) (.of_forall (centeredDrawOverlap_bound D p))

theorem nativeForkVariance_eq (D : Trial) (ht : 0 < D.ρ) (p : Level) (v : AnisotropicObservationState D.N) :
    nativeForkVariance D ht p v =
      nativePairRead D ht p (fun σ => (centeredDrawOverlap D p σ)^2) v-(nativeForkPredictor D ht p v)^2 := by
  let Q := (nativeTerminal D ht p ×ₖ nativeTerminal D ht p) v
  let _ : IsMarkovKernel (nativeTerminal D ht p) := inferInstance
  let X := centeredDrawOverlap D p
  let B := nativeForkPredictor D ht p v
  change (∫ σ,(X σ-B)^2 ∂Q) = (∫ σ,(X σ)^2 ∂Q)-B^2
  have h (σ : PairSpin D) : (X σ-B)^2 = (X σ)^2-(2*B)*X σ+B^2 := by ring
  simp_rw [h]
  rw [integral_add Integrable.of_finite (integrable_const _),integral_sub Integrable.of_finite
    (Integrable.of_finite.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  change (∫ σ,X σ^2 ∂Q)-(2*B)*B+B^2 = _
  ring

theorem nativeForkVariance_measurable (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    Measurable (nativeForkVariance D ht p) := by
  rw [show nativeForkVariance D ht p = _ from funext (nativeForkVariance_eq D ht p)]
  exact (nativePairRead_measurable D ht p _).sub ((nativePairRead_measurable D ht p _).pow_const 2)

theorem nativeForkVariance_bound (D : Trial) (ht : 0 < D.ρ) (p : Level) (v : AnisotropicObservationState D.N) :
    nativeForkVariance D ht p v ∈ Icc 0 16 := by
  let _ : IsMarkovKernel (nativeTerminal D ht p) := inferInstance
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  let Q := (nativeTerminal D ht p ×ₖ nativeTerminal D ht p) v
  have h (σ : PairSpin D) : (centeredDrawOverlap D p σ-nativeForkPredictor D ht p v)^2 ≤ 16 := by
    have h := (norm_sub_le _ _).trans (add_le_add (centeredDrawOverlap_bound D p σ)
      (nativeForkPredictor_bound D ht p v))
    have h' : |centeredDrawOverlap D p σ-nativeForkPredictor D ht p v| ≤ 4 := by
      rw [← Real.norm_eq_abs]
      exact h.trans_eq (by norm_num)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h' 2).trans_eq (by norm_num)
  change (∫ σ,(centeredDrawOverlap D p σ-nativeForkPredictor D ht p v)^2 ∂Q) ≤ 16
  have he := integral_mono (μ := Q) Integrable.of_finite (integrable_const (16:ℝ)) h
  simpa only [integral_const,probReal_univ,one_smul] using he

def Spine.prefixRead (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (H : SideOutcome D.N S → ℝ)
    (ω : AnisotropicDisorderBrownianSample D.N) : ℝ :=
  ∫ σ, H σ ∂S.sideKernel (trialCompleted D ht) D.profile.val ω

theorem Spine.prefixRead_measurable (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (H : SideOutcome D.N S → ℝ) :
    Measurable (S.prefixRead D ht H) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  exact (measurable_of_finite H).stronglyMeasurable.integral_kernel.measurable

theorem Spine.prefixRead_bound (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (H : SideOutcome D.N S → ℝ) (B : ℝ)
    (hH : ∀ σ, ‖H σ‖ ≤ B) (ω : AnisotropicDisorderBrownianSample D.N) : ‖S.prefixRead D ht H ω‖ ≤ B := by
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  simpa only [Spine.prefixRead,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := S.sideKernel (trialCompleted D ht) D.profile.val ω) (.of_forall hH)

theorem Spine.twiceRetained_prefix_price (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (H : SideOutcome D.N S → ℝ)
    (p : Level) (P : CompactForest X) (hP : P.forward p) (x y z t : X)
    (hSep₁ : separatedAtFork x y P) (hSep₂ : separatedAtFork z t P)
    (hx : (forestShapeLabels (forestShapeOf P).1).count x=1)
    (hy : (forestShapeLabels (forestShapeOf P).1).count y=1)
    (hz : (forestShapeLabels (forestShapeOf P).1).count z=1)
    (ht' : (forestShapeLabels (forestShapeOf P).1).count t=1) :
    let M := trialCompleted D ht
    let μ := D.profile.val
    let B (ω : AnisotropicDisorderBrownianSample D.N) :=
      nativeForkPredictor D ht p (anisotropicNativeObservation M μ p ω)
    let V (ω : AnisotropicDisorderBrownianSample D.N) :=
      nativeForkVariance D ht p (anisotropicNativeObservation M μ p ω)
    let F := forkPairTest D p (forestShapeOf P).1 x y
    let G := forkPairTest D p (forestShapeOf P).1 z t
    |(∫ ω, H ω.2.1*(F ω.2.2*G ω.2.2) ∂S.forkLaw M μ D.s p P) -
      (∫ ω, S.prefixRead D ht H ω*(B ω)^2 ∂anisotropicMeasureSampleLaw M μ D.s)| ≤
      ∫ ω, S.prefixRead D ht (fun σ => |H σ|) ω*V ω ∂anisotropicMeasureSampleLaw M μ D.s := by
  intro M μ B V F G
  let K := forestKernel M μ p (forestShapeOf P).1 (forestShapeOf P).2
  let a := anisotropicNativeObservation M μ p
  let Q := anisotropicMeasureSampleLaw M μ D.s
  let H' := S.prefixRead D ht H
  let E := S.prefixRead D ht (fun σ => |H σ|)
  let J (ω : AnisotropicDisorderBrownianSample D.N) := ∫ σ, F σ*G σ ∂K (a ω)
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsMarkovKernel K := forestKernel_markov M μ p _ _
  let _ := S.sideKernel_markov M μ
  let _ := anisotropicMeasureSampleLaw_probability M μ D.s
  have hObs : Measurable a := measurable_anisotropicNativeObservation M μ p
  have hJm : Measurable J :=
    ((measurable_of_finite (fun σ => F σ*G σ)).stronglyMeasurable.integral_kernel.measurable).comp hObs
  have hBm : Measurable B := (nativePairRead_measurable D ht p _).comp hObs
  have hVm : Measurable V := (nativeForkVariance_measurable D ht p).comp hObs
  let C := ∑ σ : SideOutcome D.N S, ‖H σ‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hHb (σ : SideOutcome D.N S) : ‖H σ‖ ≤ C :=
    Finset.single_le_sum (fun τ _ => norm_nonneg (H τ)) (Finset.mem_univ σ)
  have hH' := S.prefixRead_bound D ht H C hHb
  have hEb := S.prefixRead_bound D ht (fun σ => |H σ|) C
    (fun σ => by simpa only [Real.norm_eq_abs,abs_abs] using hHb σ)
  have hJb (ω : AnisotropicDisorderBrownianSample D.N) : ‖J ω‖ ≤ 4 := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := K (a ω))
      (.of_forall fun σ => (norm_mul _ _).trans_le (by
        exact (mul_le_mul (centeredDrawOverlap_bound D p _) (centeredDrawOverlap_bound D p _)
          (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)))
  have hiJ : Integrable (fun ω => H' ω*J ω) Q := by
    apply Integrable.of_bound ((S.prefixRead_measurable D ht H).mul hJm).aestronglyMeasurable (C*4)
    exact .of_forall fun ω => (norm_mul _ _).trans_le (mul_le_mul (hH' ω) (hJb ω) (norm_nonneg _) hC)
  have hiB : Integrable (fun ω => H' ω*(B ω)^2) Q := by
    apply Integrable.of_bound ((S.prefixRead_measurable D ht H).mul (hBm.pow_const 2)).aestronglyMeasurable (C*4)
    exact .of_forall fun ω => (norm_mul _ _).trans_le (mul_le_mul (hH' ω) (by rw [norm_pow]; exact
      (pow_le_pow_left₀ (norm_nonneg _) (nativeForkPredictor_bound D ht p (a ω)) 2).trans_eq (by norm_num))
      (norm_nonneg _) hC)
  have hiV : Integrable (fun ω => E ω*V ω) Q := by
    apply Integrable.of_bound ((S.prefixRead_measurable D ht (fun σ => |H σ|)).mul hVm).aestronglyMeasurable (C*16)
    exact .of_forall fun ω => (norm_mul _ _).trans_le (mul_le_mul (hEb ω)
      ((Real.norm_of_nonneg (nativeForkVariance_bound D ht p (a ω)).1).trans_le
        (nativeForkVariance_bound D ht p (a ω)).2) (norm_nonneg _) hC)
  rw [S.forkLaw_factor M μ D.s p P H (fun σ => F σ*G σ)]
  change |(∫ ω,H' ω*J ω ∂Q)-(∫ ω,H' ω*(B ω)^2 ∂Q)| ≤ ∫ ω,E ω*V ω ∂Q
  rw [← integral_sub hiJ hiB]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hiV (.of_forall fun ω => ?_))
  have h1 : |H' ω| ≤ E ω := abs_integral_le_integral_abs
  have h2 : |J ω-(B ω)^2| ≤ V ω :=
    forkPairTest_product_price D ht p (forestShapeOf P).1 (forestShapeOf P).2 hP x y z t
      ((separatesPair_iff_realize x y _ _).2 (by rw [realize_forestShapeOf]; exact hSep₁))
      ((separatesPair_iff_realize z t _ _).2 (by rw [realize_forestShapeOf]; exact hSep₂))
      hx hy hz ht' (a ω)
  change |H' ω*J ω-H' ω*(B ω)^2| ≤ E ω*V ω
  rw [← mul_sub,abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

end
end SKSharp.Heat
