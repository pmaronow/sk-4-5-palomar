module
public import SpineSupport

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {n : ℕ} {X : Type}

mutual
  theorem conditionalTensor_data (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (T : CompactTree X) :
      Measurable (conditionalTensor D μ F a T) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖conditionalTensor D μ F a T z‖ ≤ C := by
    cases T with
    | leaf A =>
      let f : Configuration n → ℝ := fun σ => (A.map fun x => F x σ).prod
      let C := ∑ σ : Configuration n, ‖f σ‖
      change Measurable (Thermal.terminalRead D μ a f) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖Thermal.terminalRead D μ a f z‖ ≤ B
      have hC (σ : Configuration n) : ‖f σ‖ ≤ C :=
        Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ)
      exact ⟨Thermal.terminalRead_measurable D μ a f, C,
        Finset.sum_nonneg (fun _ _ => norm_nonneg _), Thermal.terminalRead_bound D μ a hC⟩
    | fork q ts =>
      obtain ⟨hm, C, hC, hb⟩ := conditionalForestTensor_data D μ F q ts
      rw [conditionalTensor]
      refine ⟨hm.stronglyMeasurable.integral_kernel.measurable, C, hC, fun z => ?_⟩
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const
          (μ := anisotropicObservationTransition D μ a q z) (.of_forall hb)
  theorem conditionalForestTensor_data (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
      (F : X → Configuration n → ℝ) (a : ClockLevel) (ts : CompactForest X) :
      Measurable (conditionalForestTensor D μ F a ts) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖conditionalForestTensor D μ F a ts z‖ ≤ C := by
    cases ts with
    | nil =>
      rw [conditionalForestTensor]
      exact ⟨measurable_const, 1, zero_le_one, fun _ => le_of_eq norm_one⟩
    | cons T ts =>
      obtain ⟨ht, A, hA, hTb⟩ := conditionalTensor_data D μ F a T
      obtain ⟨hs, B, hB, hsb⟩ := conditionalForestTensor_data D μ F a ts
      rw [conditionalForestTensor]
      refine ⟨ht.mul hs, A*B, mul_nonneg hA hB, fun z => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (hTb z) (hsb z) (norm_nonneg _) hA
end

namespace Spine

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
  (F : X → Configuration n → ℝ)

def nativeWeight : Spine X → AnisotropicDisorderBrownianSample n → ℝ
  | .hole => fun _ => 1
  | .fork q l s r => fun ω =>
    conditionalForestTensor D μ F q l (anisotropicNativeObservation D μ q ω) *
      conditionalForestTensor D μ F q r (anisotropicNativeObservation D μ q ω) *
      nativeWeight s ω

theorem nativeWeight_bound (S : Spine X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖S.nativeWeight D μ F ω‖ ≤ C := by
  induction S with
  | hole => exact ⟨1, zero_le_one, fun _ => le_of_eq norm_one⟩
  | fork q l s r ih =>
    obtain ⟨_, A, hA, hAb⟩ := conditionalForestTensor_data D μ F q l
    obtain ⟨_, B, hB, hBb⟩ := conditionalForestTensor_data D μ F q r
    obtain ⟨C, hC, hCb⟩ := ih
    refine ⟨A*B*C, mul_nonneg (mul_nonneg hA hB) hC, fun ω => ?_⟩
    rw [nativeWeight, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hAb _) (hBb _) (norm_nonneg _) hA)
      (hCb ω) (norm_nonneg _) (mul_nonneg hA hB)

theorem nativeWeight_adapted (S : Spine X) (a : ClockLevel) (hS : S.ordered a) :
    Measurable[anisotropicBrownianFiltration n ((S.cut a : ClockLevel):ℝ).toNNReal]
      (S.nativeWeight D μ F) := by
  induction S generalizing a with
  | hole => exact measurable_const
  | fork q l s r ih =>
    have hq : q ≤ s.cut q := Spine.le_cut hS.2
    have hX := (adapted_anisotropicNativeObservation D μ q).mono
      ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hq)) le_rfl
    exact (((conditionalForestTensor_data D μ F q l).1.comp hX).mul
      ((conditionalForestTensor_data D μ F q r).1.comp hX)).mul (ih q hS.2)

theorem native_weighted_tensor (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (hS : S.ordered a)
    (T : CompactTree X) {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (a:ℝ).toNNReal] W)
    {C : ℝ} (hWb : ∀ ω, ‖W ω‖ ≤ C) :
    (∫ ω, W ω * conditionalTensor D μ F a (S.plug T) (anisotropicNativeObservation D μ a ω)
        ∂anisotropicMeasureSampleLaw D μ s₀) =
      ∫ ω, W ω * S.nativeWeight D μ F ω *
        conditionalTensor D μ F (S.cut a) T (anisotropicNativeObservation D μ (S.cut a) ω)
          ∂anisotropicMeasureSampleLaw D μ s₀ := by
  induction S generalizing a W C with
  | hole => simp only [plug, cut, nativeWeight, mul_one]
  | fork q l s r ih =>
    let G := fun z => conditionalForestTensor D μ F q l z * conditionalForestTensor D μ F q r z
    let H := fun z => G z * conditionalTensor D μ F q (s.plug T) z
    obtain ⟨hl, A, hA, hlb⟩ := conditionalForestTensor_data D μ F q l
    obtain ⟨hr, B, hB, hrb⟩ := conditionalForestTensor_data D μ F q r
    obtain ⟨ht, E, _, htb⟩ := conditionalTensor_data D μ F q (s.plug T)
    have hG : Measurable G := hl.mul hr
    have hH : Measurable H := hG.mul ht
    have hGb (z) : ‖G z‖ ≤ A*B := by
      dsimp only [G]
      rw [norm_mul]
      exact mul_le_mul (hlb z) (hrb z) (norm_nonneg _) hA
    have hHb (z) : ‖H z‖ ≤ A*B*E := by
      dsimp only [H]
      rw [norm_mul]
      exact mul_le_mul (hGb z) (htb z) (norm_nonneg _) (mul_nonneg hA hB)
    let W' := fun ω => W ω * G (anisotropicNativeObservation D μ q ω)
    have hW' : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W' :=
      (hW.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hS.1)) le_rfl).mul
        (hG.comp (adapted_anisotropicNativeObservation D μ q))
    have hC : 0 ≤ C := (norm_nonneg (W 0)).trans (hWb 0)
    have hW'b (ω) : ‖W' ω‖ ≤ C*(A*B) := by
      dsimp only [W']
      rw [norm_mul]
      exact mul_le_mul (hWb ω) (hGb _) (norm_nonneg _) hC
    calc
      _ = ∫ ω, W ω * (∫ y, H y
            ∂anisotropicObservationTransition D μ a q (anisotropicNativeObservation D μ a ω))
              ∂anisotropicMeasureSampleLaw D μ s₀ := by
        apply integral_congr_ae (.of_forall fun ω => ?_)
        rw [plug, conditionalTensor]
        congr 1
        apply integral_congr_ae (.of_forall fun y => ?_)
        rw [conditionalForestTensor_append, conditionalForestTensor]
        dsimp only [H, G]
        ring
      _ = ∫ ω, W' ω * conditionalTensor D μ F q (s.plug T)
              (anisotropicNativeObservation D μ q ω) ∂anisotropicMeasureSampleLaw D μ s₀ := by
        simpa only [H, W', mul_assoc] using
          Thermal.nativeWeightedTransition D μ s₀ hS.1 hW hWb hH hHb
      _ = _ := by
        simpa only [W', G, cut, nativeWeight, mul_assoc] using ih q hS.2 hW' hW'b

theorem native_weighted_terminal (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (hS : S.ordered a)
    (A : Multiset X) {W : AnisotropicDisorderBrownianSample n → ℝ}
    (hW : Measurable[anisotropicBrownianFiltration n (a:ℝ).toNNReal] W)
    {C : ℝ} (hWb : ∀ ω, ‖W ω‖ ≤ C) :
    (∫ ω, W ω * conditionalTensor D μ F a (S.plug (.leaf A)) (anisotropicNativeObservation D μ a ω)
        ∂anisotropicMeasureSampleLaw D μ s₀) =
      ∫ ω, W ω.1 * S.nativeWeight D μ F ω.1 * (A.map fun x => F x ω.2).prod
        ∂anisotropicMeasureSpinPathLaw D μ s₀ := by
  rw [S.native_weighted_tensor D μ F s₀ a hS (.leaf A) hW hWb]
  let Z := fun ω => W ω * S.nativeWeight D μ F ω
  have hZ : Measurable[anisotropicBrownianFiltration n (S.cut a:ℝ).toNNReal] Z :=
    (hW.mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono (S.le_cut hS))) le_rfl).mul
      (S.nativeWeight_adapted D μ F a hS)
  obtain ⟨B, _, hb⟩ := S.nativeWeight_bound D μ F
  have hC : 0 ≤ C := (norm_nonneg (W 0)).trans (hWb 0)
  have hZb (ω) : ‖Z ω‖ ≤ C*B := by
    dsimp only [Z]
    rw [norm_mul]
    exact mul_le_mul (hWb ω) (hb ω) (norm_nonneg _) hC
  exact Thermal.nativeWeightedTerminal D μ s₀ (S.cut a) (fun σ => (A.map fun x => F x σ).prod) hZ hZb

theorem native_tensor (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (hS : S.ordered a)
    (T : CompactTree X) :
    (∫ z, conditionalTensor D μ F a (S.plug T) z
        ∂((anisotropicObservationTransition D μ 0 a) ∘ₘ anisotropicObservationInitialLaw D μ s₀)) =
      ∫ ω, S.nativeWeight D μ F ω *
        conditionalTensor D μ F (S.cut a) T (anisotropicNativeObservation D μ (S.cut a) ω)
          ∂anisotropicMeasureSampleLaw D μ s₀ := by
  rw [← anisotropicNativeObservation_law D μ s₀ a,
    integral_map (measurable_anisotropicNativeObservation D μ a).aemeasurable
      (conditionalTensor_data D μ F a (S.plug T)).1.aestronglyMeasurable]
  simpa only [one_mul] using
    S.native_weighted_tensor D μ F s₀ a hS T (W := fun _ => 1) measurable_const
      (C := 1) (fun _ => le_of_eq norm_one)

theorem native_terminal (s₀ : ℝ) (S : Spine X) (a : ClockLevel) (hS : S.ordered a)
    (A : Multiset X) :
    (∫ z, conditionalTensor D μ F a (S.plug (.leaf A)) z
        ∂((anisotropicObservationTransition D μ 0 a) ∘ₘ anisotropicObservationInitialLaw D μ s₀)) =
      ∫ ω, S.nativeWeight D μ F ω.1 * (A.map fun x => F x ω.2).prod
        ∂anisotropicMeasureSpinPathLaw D μ s₀ := by
  rw [← anisotropicNativeObservation_law D μ s₀ a,
    integral_map (measurable_anisotropicNativeObservation D μ a).aemeasurable
      (conditionalTensor_data D μ F a (S.plug (.leaf A))).1.aestronglyMeasurable]
  simpa only [one_mul] using
    S.native_weighted_terminal D μ F s₀ a hS A (W := fun _ => 1) measurable_const
      (C := 1) (fun _ => le_of_eq norm_one)

theorem native_root_tensor (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (T : CompactTree X) :
    (∫ z, conditionalTensor D μ F 0 (S.plug T) z ∂anisotropicObservationInitialLaw D μ s₀) =
      ∫ ω, S.nativeWeight D μ F ω *
        conditionalTensor D μ F (S.cut 0) T (anisotropicNativeObservation D μ (S.cut 0) ω)
          ∂anisotropicMeasureSampleLaw D μ s₀ := by
  simpa only [anisotropicObservationTransition_same_time, Measure.id_comp] using
    S.native_tensor D μ F s₀ 0 hS T

theorem native_root_terminal (s₀ : ℝ) (S : Spine X) (hS : S.ordered 0) (A : Multiset X) :
    (∫ z, conditionalTensor D μ F 0 (S.plug (.leaf A)) z ∂anisotropicObservationInitialLaw D μ s₀) =
      ∫ ω, S.nativeWeight D μ F ω.1 * (A.map fun x => F x ω.2).prod
        ∂anisotropicMeasureSpinPathLaw D μ s₀ := by
  simpa only [anisotropicObservationTransition_same_time, Measure.id_comp] using
    S.native_terminal D μ F s₀ 0 hS A

end Spine
end
end SKSharp.Heat
