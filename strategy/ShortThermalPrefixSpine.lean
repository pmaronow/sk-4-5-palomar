module
public import ShortThermalCompactThree

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKSharp.Heat
open CompactShape

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ} {X : Type}

set_option maxHeartbeats 900000 in
theorem nativeSpine_three_prefix (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (a : ℝ) {p q u : ClockLevel} (hpq : p ≤ q) (hqu : q ≤ u) (f : Configuration n → ℝ)
    {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (p:ℝ).toNNReal] W)
    {G H : AnisotropicObservationState n → ℝ} (hG : Measurable G) (hH : Measurable H)
    {C B A : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) (hGb : ∀ z, ‖G z‖ ≤ B) (hHb : ∀ z, ‖H z‖ ≤ A) :
    (∫ ω, W ω.1*(∫ y, G y*(∫ x, H x*terminalRead D μ u f x ∂anisotropicObservationTransition D μ q u y)
      ∂anisotropicObservationTransition D μ p q (anisotropicNativeObservation D μ p ω.1))
      ∂anisotropicMeasureSpinPathLaw D μ a) =
    ∫ ω, W ω.1*G (anisotropicNativeObservation D μ q ω.1)*
      H (anisotropicNativeObservation D μ u ω.1)*f ω.2 ∂anisotropicMeasureSpinPathLaw D μ a := by
  let P := anisotropicMeasureSampleLaw D μ a
  let X := fun p => anisotropicNativeObservation D μ p
  let F := fun x => H x*terminalRead D μ u f x
  let K := fun y => ∫ x, F x ∂anisotropicObservationTransition D μ q u y
  let J := fun y => G y*K y
  let Z := fun z => W z*G (X q z)
  let Y := fun z => Z z*H (X u z)
  let b := ∑ σ : Configuration n, ‖f σ‖
  have hC : 0 ≤ C := (norm_nonneg (W 0)).trans (hWb 0)
  have hB : 0 ≤ B := (norm_nonneg (G 0)).trans (hGb 0)
  have hA : 0 ≤ A := (norm_nonneg (H 0)).trans (hHb 0)
  have hfb (σ : Configuration n) : ‖f σ‖ ≤ b :=
    Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ)
  have hF : Measurable F := hH.mul (terminalRead_measurable D μ u f)
  have hFb (x : AnisotropicObservationState n) : ‖F x‖ ≤ A*b := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (hHb x) (terminalRead_bound D μ u hfb x) (norm_nonneg _) hA
  have hK : Measurable K := hF.stronglyMeasurable.integral_kernel.measurable
  have hKb (y : AnisotropicObservationState n) : ‖K y‖ ≤ A*b := by
    simpa only [K,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := anisotropicObservationTransition D μ q u y) (.of_forall hFb)
  have hJ : Measurable J := hG.mul hK
  have hJb (y : AnisotropicObservationState n) : ‖J y‖ ≤ B*(A*b) := by
    unfold J
    rw [norm_mul]
    exact mul_le_mul (hGb y) (hKb y) (norm_nonneg _) hB
  have hXm (r : ClockLevel) : Measurable (X r) := measurable_anisotropicNativeObservation D μ r
  have hXa (r : ClockLevel) : Measurable[anisotropicBrownianFiltration n (r:ℝ).toNNReal] (X r) :=
    adapted_anisotropicNativeObservation D μ r
  have hZa : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] Z :=
    (hW.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hpq)) le_rfl).mul
      (hG.comp (hXa q))
  have hZb (z : AnisotropicDisorderBrownianSample n) : ‖Z z‖ ≤ C*B := by
    unfold Z
    rw [norm_mul]
    exact mul_le_mul (hWb _) (hGb _) (norm_nonneg _) hC
  have hYa : Measurable[anisotropicBrownianFiltration n (u:ℝ).toNNReal] Y :=
    (hZa.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hqu)) le_rfl).mul (hH.comp (hXa u))
  have hYb (z : AnisotropicDisorderBrownianSample n) : ‖Y z‖ ≤ C*B*A := by
    unfold Y
    rw [norm_mul]
    exact mul_le_mul (hZb z) (hHb _) (norm_nonneg _) (mul_nonneg hC hB)
  let R (z : AnisotropicDisorderBrownianSample n) :=
    W z * ∫ y, J y ∂anisotropicObservationTransition D μ p q (X p z)
  have hR : Measurable R := (hW.mono ((anisotropicBrownianFiltration n).le _) le_rfl).mul
    ((hJ.stronglyMeasurable.integral_kernel.measurable).comp (hXm p))
  change (∫ z, R z.1 ∂anisotropicMeasureSpinPathLaw D μ a) =
    ∫ z, Y z.1*f z.2 ∂anisotropicMeasureSpinPathLaw D μ a
  rw [integral_anisotropicMeasureSpinPathLaw_sample D μ a R hR]
  calc
    _ = ∫ z, W z * J (X q z) ∂P := nativeWeightedTransition D μ a hpq hW hWb hJ hJb
    _ = ∫ z, Z z * K (X q z) ∂P := by
      exact integral_congr_ae (.of_forall fun z => (mul_assoc ..).symm)
    _ = ∫ z, Z z * F (X u z) ∂P := nativeWeightedTransition D μ a hqu hZa hZb hF hFb
    _ = ∫ z, Y z * terminalRead D μ u f (X u z) ∂P := by
      exact integral_congr_ae (.of_forall fun z => (mul_assoc ..).symm)
    _ = _ := nativeWeightedTerminal D μ a u f hYa hYb

set_option maxHeartbeats 850000 in

theorem threeSpine_forestKernel_prefix (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (a : ℝ)
    {p q u : ClockLevel} (hpq : p ≤ q) (hqu : q ≤ u) (F : X → Configuration n → ℝ)
    (M : Multiset X) (U Q P : CompactForestShape X)
    (r : forestClocks U) (t : forestClocks Q) (s : forestClocks P)
    {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (p:ℝ).toNNReal] W)
    {C : ℝ} (hWb : ∀ z, ‖W z‖ ≤ C) :
    let A : CompactForestShape X := .cons (twoSpineShape M U Q) P
    let c : forestClocks A := (twoSpineClocks q u r t,s)
    (∫ ω, W ω.1*(∫ σ, forestTensor F A σ ∂forestKernel D μ p A c (anisotropicNativeObservation D μ p ω.1))
      ∂anisotropicMeasureSpinPathLaw D μ a) =
      ∫ ω, W ω.1*sideRead D μ p F P s (anisotropicNativeObservation D μ p ω.1) *
        sideRead D μ q F Q t (anisotropicNativeObservation D μ q ω.1) *
        sideRead D μ u F U r (anisotropicNativeObservation D μ u ω.1) *
        ((M.map (fun x => F x ω.2)).prod) ∂anisotropicMeasureSpinPathLaw D μ a := by
  intro A c
  let ν := anisotropicMeasureSpinPathLaw D μ a
  let Z (b : ClockLevel) := anisotropicNativeObservation D μ b
  let Ψ (σ : Configuration n) := ((M.map (fun x => F x σ)).prod)
  let W' := fun ω => W ω*sideRead D μ p F P s (Z p ω)
  have hm : Measurable[anisotropicBrownianFiltration n (p:ℝ).toNNReal] W' :=
    hW.mul ((sideRead_measurable D μ p F P s).comp (adapted_anisotropicNativeObservation D μ p))
  let B := ∑ σ : ForestOutcome (Configuration n) P, ‖forestTensor F P σ‖
  have hb (z : AnisotropicObservationState n) : ‖sideRead D μ p F P s z‖ ≤ B :=
    sideRead_bound D μ p F P s z
  have hC : 0 ≤ C := (norm_nonneg (W 0)).trans (hWb 0)
  have hW' (z : AnisotropicDisorderBrownianSample n) : ‖W' z‖ ≤ C*B := by
    unfold W'
    rw [norm_mul]
    exact mul_le_mul (hWb _) (hb _) (norm_nonneg _) hC
  let T := twoSpineShape M U Q
  let cT : clocks T := twoSpineClocks (A := M) q u r t
  let _ := outcomeSingleton (S := Configuration n) T
  let _ := forestOutcomeSingleton (S := Configuration n) P
  let _ := kernel_markov D μ p T cT
  let _ := forestKernel_markov D μ p P s
  have hroot (z : AnisotropicObservationState n) :
      (∫ σ, forestTensor F A σ ∂forestKernel D μ p A c z) =
        sideRead D μ p F P s z * (∫ σ, tensor F T σ ∂kernel D μ p T cT z) := by
    change (∫ σ, tensor F T σ.1 * forestTensor F P σ.2 ∂(kernel D μ p T cT ×ₖ forestKernel D μ p P s) z) = _
    rw [Kernel.prod_apply,integral_prod_mul]
    exact mul_comm _ _
  simp_rw [hroot]
  simp_rw [← mul_assoc]
  have hq (z : AnisotropicObservationState n) :
      (∫ σ, tensor F T σ ∂kernel D μ p T cT z) =
      ∫ y, sideRead D μ q F Q t y*(∫ x, sideRead D μ u F U r x*terminalRead D μ u Ψ x
        ∂anisotropicObservationTransition D μ q u y) ∂anisotropicObservationTransition D μ p q z := by
    change (∫ σ, tensor F (.fork (.cons (.fork (.cons (.leaf M) U)) Q)) σ ∂kernel D μ p
      (.fork (.cons (.fork (.cons (.leaf M) U)) Q)) (q,((u,((),r)),t)) z) = _
    rw [atFork_tensor]
    apply integral_congr_ae
    filter_upwards with y
    rw [atFork_tensor]
    rfl
  simp_rw [hq]
  exact nativeSpine_three_prefix D μ a hpq hqu Ψ hm
    (sideRead_measurable D μ q F Q t) (sideRead_measurable D μ u F U r) hW'
    (sideRead_bound D μ q F Q t) (sideRead_bound D μ u F U r)

end
end SKSharp.Thermal
