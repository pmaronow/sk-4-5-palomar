module
public import ShortThermalCompactSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ} {X : Type}

theorem atFork_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a p : ClockLevel) (F : X → Configuration n → ℝ) (T : CompactShape X) (u : clocks T)
    (P : CompactForestShape X) (r : forestClocks P) (z : AnisotropicObservationState n) :
    (∫ σ, tensor F (.fork (.cons T P)) σ ∂kernel D μ a (.fork (.cons T P)) (p,(u,r)) z) =
      ∫ y, sideRead D μ p F P r y * (∫ σ, tensor F T σ ∂kernel D μ p T u y)
        ∂anisotropicObservationTransition D μ a p z := by
  let _ := outcomeSingleton (S := Configuration n) T
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ : IsMarkovKernel (kernel D μ p T u) := kernel_markov D μ p T u
  let _ : IsMarkovKernel (forestKernel D μ p P r) := forestKernel_markov D μ p P r
  change (∫ σ, tensor F T σ.1 * forestTensor F P σ.2 ∂
    ((kernel D μ p T u ×ₖ forestKernel D μ p P r) ∘ₖ anisotropicObservationTransition D μ a p) z) = _
  rw [Kernel.integral_comp Integrable.of_finite]
  apply integral_congr_ae
  filter_upwards with y
  rw [Kernel.prod_apply, integral_prod_mul]
  exact mul_comm _ _

theorem atRoot_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) (p : ClockLevel) (F : X → Configuration n → ℝ) (T : CompactShape X) (u : clocks T)
    (P : CompactForestShape X) (r : forestClocks P) :
    (∫ σ, tensor F (.fork (.cons T P)) σ ∂spinLaw D μ a (.fork (.cons T P)) (p,(u,r))) =
      ∫ y, sideRead D μ p F P r y * (∫ σ, tensor F T σ ∂kernel D μ p T u y)
        ∂((anisotropicObservationTransition D μ 0 p) ∘ₘ anisotropicObservationInitialLaw D μ a) := by
  let _ := outcomeSingleton (S := Configuration n) T
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ : IsMarkovKernel (kernel D μ p T u) := kernel_markov D μ p T u
  let _ : IsMarkovKernel (forestKernel D μ p P r) := forestKernel_markov D μ p P r
  change (∫ σ, tensor F T σ.1 * forestTensor F P σ.2 ∂
    ((kernel D μ p T u ×ₖ forestKernel D μ p P r) ∘ₖ anisotropicObservationTransition D μ 0 p) ∘ₘ
      anisotropicObservationInitialLaw D μ a) = _
  rw [← Measure.comp_assoc, Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite,
    Kernel.const_apply]
  apply integral_congr_ae
  filter_upwards with y
  rw [Kernel.prod_apply, integral_prod_mul]
  exact mul_comm _ _

def threeSpineShape (A : Multiset X) (U Q P : CompactForestShape X) : CompactShape X :=
  .fork (.cons (twoSpineShape A U Q) P)

def threeSpineClocks {A : Multiset X} {U Q P : CompactForestShape X} (p q u : ClockLevel)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P) : clocks (threeSpineShape A U Q P) :=
  (p,(twoSpineClocks q u r t,s))

set_option maxHeartbeats 700000 in
theorem threeSpine_tensor (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    {p q u : ClockLevel} (hpq : p ≤ q) (hqu : q ≤ u) (F : X → Configuration n → ℝ)
    (A : Multiset X) (U Q P : CompactForestShape X) (r : forestClocks U) (t : forestClocks Q)
    (s : forestClocks P) :
    (∫ σ, tensor F (threeSpineShape A U Q P) σ ∂spinLaw D μ a
        (threeSpineShape A U Q P) (threeSpineClocks p q u r t s)) =
      ∫ ω, sideRead D μ p F P s (anisotropicNativeObservation D μ p ω.1) *
        sideRead D μ q F Q t (anisotropicNativeObservation D μ q ω.1) *
        sideRead D μ u F U r (anisotropicNativeObservation D μ u ω.1) *
        ((A.map (fun x => F x ω.2)).prod) ∂anisotropicMeasureSpinPathLaw D μ a := by
  unfold threeSpineShape threeSpineClocks
  rw [atRoot_tensor D μ a p F (twoSpineShape A U Q) (twoSpineClocks q u r t) P s]
  unfold twoSpineShape twoSpineClocks
  simp_rw [atFork_tensor D μ p q F (.fork (.cons (.leaf A) U)) (u,((),r)) Q t]
  have h (z : AnisotropicObservationState n) :
      (∫ σ, tensor F (.fork (.cons (.leaf A) U)) σ ∂kernel D μ q
        (.fork (.cons (.leaf A) U)) (u,((),r)) z) =
      ∫ x, sideRead D μ u F U r x * terminalRead D μ u (fun σ => (A.map (fun y => F y σ)).prod) x
        ∂anisotropicObservationTransition D μ q u z :=
    atFork_tensor D μ q u F (.leaf A) () U r z
  simp_rw [h]
  exact nativeSpine_three_terminal D μ a hpq hqu (fun σ => (A.map (fun y => F y σ)).prod)
    (sideRead_measurable D μ p F P s) (sideRead_measurable D μ q F Q t) (sideRead_measurable D μ u F U r)
    (sideRead_bound D μ p F P s) (sideRead_bound D μ q F Q t) (sideRead_bound D μ u F U r)

end
end SKSharp.Thermal
