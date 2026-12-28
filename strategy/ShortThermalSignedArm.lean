module
public import ShortThermalForkAlgebra

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Thermal
noncomputable section

variable {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
variable (ν : Measure I) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
theorem signedArm_add (f g : Option I → ℝ) (hf : Integrable (fun u => f (some u)) ν)
    (hg : Integrable (fun u => g (some u)) ν) :
    signedArm ν (fun u => f u + g u) = signedArm ν f + signedArm ν g := by
  unfold signedArm
  dsimp only
  rw [integral_add hf hg]
  ring

omit [IsFiniteMeasure ν] in
theorem signedArm_sub (f g : Option I → ℝ) (hf : Integrable (fun u => f (some u)) ν)
    (hg : Integrable (fun u => g (some u)) ν) :
    signedArm ν (fun u => f u - g u) = signedArm ν f - signedArm ν g := by
  unfold signedArm
  dsimp only
  rw [integral_sub hf hg]
  ring

omit [IsFiniteMeasure ν] in
theorem signedArm_const_mul (f : Option I → ℝ) (c : ℝ) :
    signedArm ν (fun u => c * f u) = c * signedArm ν f := by
  unfold signedArm
  rw [integral_const_mul,mul_sub]

omit [IsFiniteMeasure ν] in
theorem signedArm_mul_const (f : Option I → ℝ) (c : ℝ) :
    signedArm ν (fun u => f u * c) = signedArm ν f * c := by
  unfold signedArm
  rw [integral_mul_const,sub_mul]

theorem signedArm_integral (μ : Measure X) [IsFiniteMeasure μ] (F : Option I → X → ℝ)
    (h₀ : Integrable (F none) μ) (h : Integrable (Function.uncurry (F ∘ some)) (ν.prod μ)) :
    signedArm ν (fun u => ∫ x, F u x ∂μ) = ∫ x, signedArm ν (fun u => F u x) ∂μ := by
  unfold signedArm
  have he : (∫ u, ∫ x, F (some u) x ∂μ ∂ν) = ∫ x, ∫ u, F (some u) x ∂ν ∂μ :=
    integral_integral_swap h
  dsimp only
  rw [he]
  exact (integral_sub h₀ h.swap.integral_prod_left).symm

theorem signedArm_swap {J : Type*} [MeasurableSpace J] (μ : Measure J) [IsFiniteMeasure μ]
    (F : Option I → Option J → ℝ) (hI : Integrable (fun u => F (some u) none) ν)
    (hJ : Integrable (fun v => F none (some v)) μ)
    (h : Integrable (fun x : I × J => F (some x.1) (some x.2)) (ν.prod μ)) :
    signedArm ν (fun u => signedArm μ (F u)) = signedArm μ (fun v => signedArm ν (fun u => F u v)) := by
  unfold signedArm
  have hL : Integrable (fun u => ∫ v, F (some u) (some v) ∂μ) ν := h.integral_prod_left
  have hR : Integrable (fun v => ∫ u, F (some u) (some v) ∂ν) μ := h.swap.integral_prod_left
  have he : (∫ u, ∫ v, F (some u) (some v) ∂μ ∂ν) = ∫ v, ∫ u, F (some u) (some v) ∂ν ∂μ :=
    integral_integral_swap h
  dsimp only
  rw [integral_sub hI hL,integral_sub hJ hR,he]
  ring

theorem signedArm_bound (f : Option I → ℝ) {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C) :
    ‖signedArm ν f‖ ≤ C + C * ν.real univ := by
  unfold signedArm
  exact (norm_sub_le _ _).trans (add_le_add (hC none) (norm_integral_le_of_norm_le_const (.of_forall fun u => hC (some u))))

end
end SKSharp.Thermal
