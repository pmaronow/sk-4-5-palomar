module
public import Reciprocal
public import FourPapersCommon.FiniteStateCascadeGibbs

@[expose] public section

open FourPapersCommon OverlapPaper MeasureTheory ProbabilityTheory Real
open scoped NNReal
namespace SKSharp.Reciprocal
noncomputable section

variable {S I : Type*} [Fintype S] [Fintype I]

abbrev Direction (I S : Type*) [Fintype S] [Fintype I] :=
  FiniteStateGaussianInput I →L[ℝ] FiniteStateField S

variable (L : Direction I S) (H : FiniteStateField S)
  {a b c d k : ℝ} {A B C f g : FiniteStateField S → ℝ}

private def weight (a : ℝ) (A : FiniteStateField S → ℝ) (x : FiniteStateGaussianInput I) :=
  density a (finiteStateGaussianStep a L A H) (A (H + L x))

private theorem gaussianMean (ha : 0 < a) (hA : LipschitzWith 1 A) (hf : Measurable f) :
    (∫ y, f y ∂finiteStateGaussianStepKernel a L A H) =
      ∫ x, weight L H a A x * f (H + L x) ∂stdGaussian (FiniteStateGaussianInput I) := by
  have hm := hA.continuous.measurable
  have he := integrable_exp_finiteStateGaussian_lipschitz A hA L H a
  have hp := integral_exp_pos he
  rw [finiteStateGaussianStepKernel_apply _ _ _ hm,
      finiteStateGaussianStepLaw_eq_map_tilted _ _ _ hm,
      integral_map (by fun_prop : Measurable (fun x => H + L x)).aemeasurable
        hf.aestronglyMeasurable, integral_tilted]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, weight, density, mul_sub, exp_sub, finiteStateGaussianStep,
      sourceLogAverage, ite_eq_right ha.ne', mul_div_cancel₀ _ ha.ne', exp_log hp]

private theorem normalized (ha : 0 < a) (hA : LipschitzWith 1 A) :
    Integrable (weight L H a A) (stdGaussian (FiniteStateGaussianInput I)) ∧
      ∫ x, weight L H a A x ∂stdGaussian (FiniteStateGaussianInput I) = 1 := by
  let := isMarkovKernel_finiteStateGaussianStepKernel a L A hA
  have hx := gaussianMean L H ha hA (measurable_const (a := (1:ℝ)))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hx
  refine ⟨?_,hx.symm⟩
  by_contra h
  rw [integral_undef h] at hx
  norm_num at hx

private theorem withTest {K : ℝ} (ha : 0 < a) (hA : LipschitzWith 1 A)
    (hf : Measurable f) (hfK : ∀ y, |f y| ≤ K) :
    Integrable (fun x => weight L H a A x * f (H + L x)) (stdGaussian (FiniteStateGaussianInput I)) := by
  have hi := (normalized L H ha hA).1
  refine (hi.mul_const K).mono'
    (hi.aestronglyMeasurable.mul (hf.comp (by fun_prop :
      Measurable (fun x => H + L x))).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight L H a A x from exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hfK _) (exp_pos _).le

theorem positiveMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : Ω → ℝ} (hi : Integrable v P) (h : ∀ x, 0 < v x) : 0 < ∫ x, v x ∂P := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) hi).mpr
  have hs : Function.support v = Set.univ := Set.eq_univ_of_forall fun x => (h x).ne'
  simp [hs]

theorem gaussianStep {K : ℝ} (h : Compatible d a b c) (hk : 1 ≤ k)
    (hA : LipschitzWith 1 A) (hB : LipschitzWith 1 B) (hC : LipschitzWith 1 C)
    (hf : Measurable f) (hg : Measurable g)
    (hfK : ∀ y, |f y| ≤ K) (hgK : ∀ y, |g y| ≤ K) (hpos : ∀ y, 0 < g y)
    (hfg : ∀ y, f y ≤ log (g y) + k*gap d (A y) (B y) (C y)) :
    (∫ y, f y ∂finiteStateGaussianStepKernel a L A H) ≤
      log (∫ y, g y ∂finiteStateGaussianStepKernel b L B H) +
      k*gap d (finiteStateGaussianStep a L A H)
        (finiteStateGaussianStep b L B H) (finiteStateGaussianStep c L C H) := by
  let := isMarkovKernel_finiteStateGaussianStepKernel b L B hB
  have hp := positiveMean (source_bounded_integrable
    (finiteStateGaussianStepKernel b L B H) g hg K hgK) hpos
  obtain ⟨i₁,n₁⟩ := normalized L H h.aPos hA
  obtain ⟨i₂,n₂⟩ := normalized L H h.bPos hB
  obtain ⟨i₃,n₃⟩ := normalized L H h.cPos hC
  rw [gaussianMean L H h.aPos hA hf]
  exact step (A := fun x => A (H+L x)) (B := fun x => B (H+L x)) (C := fun x => C (H+L x))
    (f := fun x => f (H+L x)) (g := fun x => g (H+L x))
    h hk i₁ i₂ i₃ n₁ n₂ n₃ (withTest L H h.aPos hA hf hfK)
    (withTest L H h.bPos hB hg hgK) (fun _ => hpos _) hp
    (gaussianMean L H h.bPos hB hg).symm (fun _ => hfg _)

end
end SKSharp.Reciprocal
