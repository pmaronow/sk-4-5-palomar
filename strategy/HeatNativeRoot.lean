module
public import HeatNativeScheme
public import HeatJointMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon SpinGlass.AT SpinGlass.Targets QuantitativePaper QuantitativeFollowup Signed

namespace Cascade

variable {X S I : Type} [Fintype S] [Fintype I] [Nonempty S] (d : Cascade S I X)

def rootNormalizer (h : ℕ) : ℝ := Real.exp (d.mass h*d.potential (h+1) 0)

omit [Nonempty S] in
theorem rootNormalizer_pos (h : ℕ) : 0 < d.rootNormalizer h := Real.exp_pos _

theorem value_root (h : ℕ) (A : Signed.Tree X h) :
    d.value (h+1) (d.mass h) (A ::ₘ 0) 0 =
      d.rootNormalizer h * ∫ H, d.normalized h A H ∂d.step h 0 := by
  rw [d.integral_step_normalized,d.value_succ,node_cons,node_empty]
  change _ * Real.exp ((d.mass h-d.mass h)*_) = Real.exp (_*_) * (_ / Real.exp (_*_))
  rw [sub_self,zero_mul,Real.exp_zero,mul_one,← mul_div_assoc,mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

end Cascade

namespace NativeScheme

open CompactShape GridTree

variable {n k : ℕ} {I X : Type} [Fintype I]
variable {d : Cascade (Configuration n) I X} {D : AnisotropicSpinModel n} {s : RSBScheme k} (M : NativeScheme d D s)

include M in
theorem root_spin_moment_raw (h : finiteStateGaussianRawKernel (anisotropicRootEnergyMap D) 0 =
    finiteStateGaussianRawKernel (d.edge (k+2)) 0) (t : GridTree X (k+2)) :
    d.value (k+3) (d.mass (k+2)) (t.expand ::ₘ 0) 0 =
      d.rootNormalizer (k+2) * ∫ σ, tensor d.observation (shape t) σ ∂
        spinLaw D (Paper.parisiSchemeMeasure s) (d.mass (k+2)) (shape t) (clockTuple (schemeClock s) t) := by
  let a := d.mass (k+2)
  let q := clockTuple (schemeClock s) t
  let ψ := tensor d.observation (shape t)
  let μ := Paper.parisiSchemeMeasure s
  let K := CompactShape.kernel D μ 0 (shape t) q
  let P := anisotropicObservationInitialLaw D μ a
  let _ := outcomeSingleton (S := Configuration n) (shape t)
  let _ : IsMarkovKernel K := kernel_markov D μ 0 (shape t) q
  have hI : (∫ σ, ψ σ ∂K ∘ₘ P) = ∫ z, (∫ σ, ψ σ ∂K z) ∂P := by
    rw [Measure.comp_eq_comp_const_apply,Kernel.integral_comp Integrable.of_finite,Kernel.const_apply]
  have hP (z : AnisotropicObservationState n) :
      (∫ σ, ψ σ ∂K z) = d.normalized (k+2) (expand t) (anisotropicObservationEnergy D z) := by
    have ht := GridTree.nativeMoment_eq M.comparison t le_rfl z
    unfold nativeMoment at ht
    rw [schemeClock_root s M.first_zero] at ht
    exact ht
  simp_rw [hP] at hI
  rw [← integral_map (measurable_anisotropicObservationEnergy D).aemeasurable
    (d.normalized_continuous (k+2) (expand t)).measurable.aestronglyMeasurable] at hI
  change (∫ σ, ψ σ ∂K ∘ₘ P) =
    ∫ H, d.normalized (k+2) (expand t) H ∂(anisotropicObservationInitialLaw D μ a).map (anisotropicObservationEnergy D) at hI
  rw [M.initial_map_raw a h] at hI
  change (∫ σ, ψ σ ∂K ∘ₘ P) =
    ∫ H, d.normalized (k+2) (expand t) H ∂finiteStateGaussianStepLaw a (d.edge (k+2)) (d.potential (k+2)) 0 at hI
  rw [← d.step_apply] at hI
  change _ = d.rootNormalizer (k+2)*(∫ σ, ψ σ ∂K ∘ₘ P)
  rw [hI]
  exact d.value_root (k+2) t.expand

end NativeScheme
end
end SKSharp.Heat
