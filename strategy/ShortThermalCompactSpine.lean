module
public import ShortThermalNativeSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ} {X : Type}

def sideRead (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (s : CompactForestShape X) (r : forestClocks s)
    (z : AnisotropicObservationState n) : ℝ :=
  ∫ σ, forestTensor F s σ ∂forestKernel D μ p s r z

theorem sideRead_measurable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (s : CompactForestShape X) (r : forestClocks s) :
    Measurable (sideRead D μ p F s r) := by
  let _ := forestOutcomeSingleton (S := Configuration n) s
  exact (measurable_of_finite (forestTensor F s)).stronglyMeasurable.integral_kernel.measurable

theorem sideRead_bound (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (p : ClockLevel)
    (F : X → Configuration n → ℝ) (s : CompactForestShape X) (r : forestClocks s)
    (z : AnisotropicObservationState n) : ‖sideRead D μ p F s r z‖ ≤
    ∑ σ : ForestOutcome (Configuration n) s, ‖forestTensor F s σ‖ := by
  let _ : IsMarkovKernel (forestKernel D μ p s r) := forestKernel_markov D μ p s r
  simpa only [sideRead, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := forestKernel D μ p s r z) (.of_forall fun σ =>
      Finset.single_le_sum (fun τ _ => norm_nonneg (forestTensor F s τ)) (Finset.mem_univ σ))

def twoSpineShape (A : Multiset X) (Q P : CompactForestShape X) : CompactShape X :=
  .fork (.cons (.fork (.cons (.leaf A) Q)) P)

def twoSpineClocks {A : Multiset X} {Q P : CompactForestShape X} (p q : ClockLevel)
    (s : forestClocks Q) (r : forestClocks P) : clocks (twoSpineShape A Q P) :=
  (p,((q,((),s)),r))

set_option maxHeartbeats 850000 in
theorem twoSpine_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    {p q : ClockLevel} (hpq : p ≤ q) (F : X → Configuration n → ℝ)
    (A : Multiset X) (Q P : CompactForestShape X) (s : forestClocks Q) (r : forestClocks P) :
    (∫ σ, tensor F (twoSpineShape A Q P) σ ∂spinLaw D μ a
      (twoSpineShape A Q P) (twoSpineClocks p q s r)) =
      ∫ ω, sideRead D μ p F P r (anisotropicNativeObservation D μ p ω.1) *
        sideRead D μ q F Q s (anisotropicNativeObservation D μ q ω.1) *
        ((A.map (fun x => F x ω.2)).prod) ∂anisotropicMeasureSpinPathLaw D μ a := by
  let f : Configuration n → ℝ := fun σ => (A.map (fun x => F x σ)).prod
  let S := anisotropicObservationInitialLaw D μ a
  let T := anisotropicObservationTransition D μ 0 p
  let V := anisotropicObservationTransition D μ p q
  let K := anisotropicObservationTerminalSpinKernel D μ q
  let U := forestKernel D μ q Q s
  let J := forestKernel D μ p P r
  let W := sideRead D μ p F P r
  let G := sideRead D μ q F Q s
  let fP := forestTensor F P
  let fQ := forestTensor F Q
  let fA := fun σ : Configuration n × ForestOutcome (Configuration n) Q => f σ.1 * fQ σ.2
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ := forestOutcomeSingleton (S := Configuration n) Q
  let _ : IsMarkovKernel U := forestKernel_markov D μ q Q s
  let _ : IsMarkovKernel J := forestKernel_markov D μ p P r
  have hK' : ∀ y : AnisotropicObservationState n,
      (∫ σ, f σ.1*fQ σ.2 ∂(K ×ₖ U) y) = G y * terminalRead D μ q f y := by
    intro y
    rw [Kernel.prod_apply, integral_prod_mul]
    exact mul_comm _ _
  have hV (z : AnisotropicObservationState n) :
      (∫ σ, f σ.1*fQ σ.2 ∂((K ×ₖ U) ∘ₖ V) z) =
        ∫ y, G y * terminalRead D μ q f y ∂V z := by
    rw [Kernel.integral_comp Integrable.of_finite]
    simp_rw [hK']
  have hJ' (z : AnisotropicObservationState n) :
      (∫ σ, (f σ.1.1*fQ σ.1.2)*fP σ.2 ∂(((K ×ₖ U) ∘ₖ V) ×ₖ J) z) =
        W z*(∫ y, G y*terminalRead D μ q f y ∂V z) := by
    change (∫ σ, fA σ.1*fP σ.2 ∂(((K ×ₖ U) ∘ₖ V) ×ₖ J) z) = _
    rw [Kernel.prod_apply, integral_prod_mul]
    change (∫ σ, f σ.1*fQ σ.2 ∂((K ×ₖ U) ∘ₖ V) z)*(∫ σ, fP σ ∂J z) = _
    rw [hV]
    exact mul_comm _ _
  change (∫ σ, (f σ.1.1*fQ σ.1.2)*fP σ.2 ∂
    ((((K ×ₖ U) ∘ₖ V) ×ₖ J) ∘ₖ T) ∘ₘ S) = _
  rw [← Measure.comp_assoc, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.const_apply]
  simp_rw [hJ']
  exact nativeSpine_weighted_terminal D μ a hpq f
    (sideRead_measurable D μ p F P r) (sideRead_measurable D μ q F Q s)
    (sideRead_bound D μ p F P r) (sideRead_bound D μ q F Q s)

end
end SKSharp.Thermal
