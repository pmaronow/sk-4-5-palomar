module
public import KScalarNativeTransition
public import HeatEndpointTests

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper Paper SKUpper
open SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

mutual

  def nativeSpinProduct : (t : CompactShape X) → Outcome (Configuration 1) t → ℝ
    | .leaf A, σ => Paper.spinSign (σ 0)^A.card
    | .fork cs, σ => nativeSpinForestProduct cs σ

  def nativeSpinForestProduct : (t : CompactForestShape X) → ForestOutcome (Configuration 1) t → ℝ
    | .nil, _ => 1
    | .cons t ts, σ => nativeSpinProduct t σ.1*nativeSpinForestProduct ts σ.2
end

private theorem nativeSpinSign_pow_parity (σ : Configuration 1) (k : ℕ) :
    Paper.spinSign (σ 0)^k = if k % 2 = 0 then 1 else Paper.spinSign (σ 0) := by
  have hk : k % 2 < 2 := Nat.mod_lt _ (by decide)
  cases σ 0
  · simp only [Paper.spinSign,Bool.false_eq_true,ite_false,neg_one_pow_eq_pow_mod_two k]
    split_ifs with hh
    · rw [hh,pow_zero]
    · rw [show k%2=1 by omega,pow_one]
  · simp [Paper.spinSign]

mutual
  theorem nativeScalarKernel_spinProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
      (t : CompactShape X) → (a : Paper.Overlap) → (q : clocks t) →
      clockOrdered a t q → (z : AnisotropicObservationState 1) →
      (∫ σ, nativeSpinProduct t σ ∂kernel (scalarRestartSpinModel β hβ) μ a t q z) =
        scalarTreeValue β μ a (realize t q) (nativeScalarField β hβ z)
    | .leaf A, a, q, _, z => by
      let D := scalarRestartSpinModel β hβ
      change (∫ σ, Paper.spinSign (σ 0)^A.card ∂(CompactShape.terminal D ∘ₖ
        anisotropicObservationTransition D μ a 1) z) = scalarTreeValue β μ a (.leaf A) (nativeScalarField β hβ z)
      simp_rw [nativeSpinSign_pow_parity]
      rw [scalarTreeValue]
      split_ifs
      · simp [integral_const,probReal_univ]
      · exact nativeScalar_terminalContinue_sign β hβ μ a z
    | .fork cs, a, q, hq, z => by
      change a ≤ q.1 ∧ forestClockOrdered q.1 cs q.2 at hq
      let D := scalarRestartSpinModel β hβ
      let ν := (forestKernel D μ q.1 cs q.2 ∘ₖ anisotropicObservationTransition D μ a q.1) z
      let _ : IsMarkovKernel (forestKernel D μ q.1 cs q.2) := forestKernel_markov D μ q.1 cs q.2
      let _ : MeasurableSingletonClass (ForestOutcome (Configuration 1) cs) := forestOutcomeSingleton cs
      have hi : Integrable (nativeSpinForestProduct cs) ν := Integrable.of_finite
      change (∫ σ, nativeSpinForestProduct cs σ ∂ν) =
        scalarTreeValue β μ a (.fork q.1 (realizeForest cs q.2)) (nativeScalarField β hβ z)
      rw [Kernel.integral_comp hi]
      change (∫ y, (∫ σ, nativeSpinForestProduct cs σ ∂forestKernel D μ q.1 cs q.2 y)
        ∂anisotropicObservationTransition D μ a q.1 z) = _
      have hPoint (y : AnisotropicObservationState 1) :
          (∫ σ, nativeSpinForestProduct cs σ ∂forestKernel D μ q.1 cs q.2 y) =
            scalarForestValue β μ q.1 (realizeForest cs q.2) (nativeScalarField β hβ y) :=
        nativeScalarForestKernel_spinProduct β hβ μ cs q.1 q.2 hq.2 y
      rw [funext hPoint]
      have hF := (scalarForestValue_control β μ (realizeForest cs q.2) q.1).1.measurable
      rw [nativeScalarTransition_expectation β hβ μ a q.1 hq.1 _ hF,
        scalarTreeValue,max_eq_right hq.1]

  theorem nativeScalarForestKernel_spinProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
      (t : CompactForestShape X) → (a : Paper.Overlap) → (q : forestClocks t) →
      forestClockOrdered a t q → (z : AnisotropicObservationState 1) →
      (∫ σ, nativeSpinForestProduct t σ ∂forestKernel (scalarRestartSpinModel β hβ) μ a t q z) =
        scalarForestValue β μ a (realizeForest t q) (nativeScalarField β hβ z)
    | .nil, a, q, _, z => by
      simp only [nativeSpinForestProduct,forestKernel,Kernel.const_apply,integral_dirac,realizeForest,scalarForestValue]
    | .cons t ts, a, q, hq, z => by
      change clockOrdered a t q.1 ∧ forestClockOrdered a ts q.2 at hq
      let D := scalarRestartSpinModel β hβ
      let _ : IsMarkovKernel (kernel D μ a t q.1) := kernel_markov D μ a t q.1
      let _ : IsMarkovKernel (forestKernel D μ a ts q.2) := forestKernel_markov D μ a ts q.2
      change (∫ σ, nativeSpinProduct t σ.1*nativeSpinForestProduct ts σ.2
        ∂(kernel D μ a t q.1 ×ₖ forestKernel D μ a ts q.2) z) = _
      rw [Kernel.prod_apply,integral_prod_mul,nativeScalarKernel_spinProduct β hβ μ t a q.1 hq.1,
        nativeScalarForestKernel_spinProduct β hβ μ ts a q.2 hq.2]
      rfl
end

theorem nativeScalarSpinLaw_spinProduct (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (t : CompactShape X) (q : clocks t) (hq : clockOrdered 0 t q) :
    (∫ σ, nativeSpinProduct t σ ∂spinLaw (scalarRestartSpinModel β hβ) μ s t q) =
      scalarRootValue β μ (realize t q) := by
  let D := scalarRestartSpinModel β hβ
  let κ := kernel D μ 0 t q
  let ρ := anisotropicObservationInitialLaw D μ s
  let _ : IsMarkovKernel κ := kernel_markov D μ 0 t q
  let _ : MeasurableSingletonClass (Outcome (Configuration 1) t) := outcomeSingleton t
  change (∫ σ, nativeSpinProduct t σ ∂κ ∘ₘ ρ) = _
  have hi : Integrable (nativeSpinProduct t) (κ ∘ₘ ρ) := Integrable.of_finite
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  simp only [Kernel.const_apply]
  change (∫ y, (∫ σ, nativeSpinProduct t σ ∂κ y) ∂ρ) = _
  have hPoint (y : AnisotropicObservationState 1) : (∫ σ, nativeSpinProduct t σ ∂κ y) =
      scalarTreeValue β μ 0 (realize t q) (nativeScalarField β hβ y) :=
    nativeScalarKernel_spinProduct β hβ μ t 0 q hq y
  rw [funext hPoint]
  unfold ρ anisotropicObservationInitialLaw
  have hm : Measurable (fun y : AnisotropicObservationState 1 =>
      scalarTreeValue β μ 0 (realize t q) (nativeScalarField β hβ y)) :=
    (scalarTreeValue_control β μ (realize t q) 0).1.measurable.comp (measurable_nativeScalarField β hβ)
  let f (g : AnisotropicDisorder 1) : AnisotropicObservationState 1 := (g,0)
  have hmf : Measurable f := measurable_id.prodMk measurable_const
  change (∫ y, scalarTreeValue β μ 0 (realize t q) (nativeScalarField β hβ y)
    ∂(anisotropicMeasureOuterLaw D μ s).map f) = _
  rw [integral_map hmf.aemeasurable hm.aestronglyMeasurable]
  simp [scalarRootValue,f]

end
end SKSharp.Scalar
