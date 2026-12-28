module
public import ShortMixedAnchorContinuous
public import SpineReady
public import SpineWarp
public import ShortThermalWarpNames
public import KCompactRetimingTrim

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape CompactTree
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (F : X → Configuration n → ℝ)
variable (x : X)

mutual
  theorem anchorTensorAt_meas (T : CompactTree X) :
      Measurable (fun z : AnisotropicDisorderBrownianSample n × Configuration n => anchorTensorAt D μ F z x T) := by
    cases T with
    | leaf A => exact (measurable_of_finite (fun s : Configuration n => (A.map fun w => F w s).prod)).comp measurable_snd
    | fork p P => exact anchorForestAt_meas p P
  termination_by structural T

  theorem anchorForestAt_meas (p : ClockLevel) (P : CompactForest X) :
      Measurable (fun z : AnisotropicDisorderBrownianSample n × Configuration n => anchorForestAt D μ F z x p P) := by
    cases P with
    | nil => exact measurable_const
    | cons T P =>
      have hh : Measurable (fun z : AnisotropicDisorderBrownianSample n × Configuration n =>
          anisotropicNativeObservation D μ p z.1) :=
        (measurable_anisotropicNativeObservation D μ p).comp measurable_fst
      simp only [anchorForestAt]
      split_ifs
      · exact (anchorTensorAt_meas T).mul ((conditionalForestTensor_data D μ F p P).1.comp hh)
      · exact ((conditionalTensor_data D μ F p T).1.comp hh).mul (anchorForestAt_meas p P)
  termination_by structural P
end

mutual
  theorem anchorTensorAt_bound (hF : ∀ z σ,‖F z σ‖≤1)
      (ω : AnisotropicDisorderBrownianSample n × Configuration n) (T : CompactTree X) :
      ‖anchorTensorAt D μ F ω x T‖≤1 := by
    cases T with
    | leaf A => exact tensor_norm_le_one F hF (.leaf A) ω.2
    | fork q P => exact anchorForestAt_bound hF ω q P
  termination_by structural T

  theorem anchorForestAt_bound (hF : ∀ z σ,‖F z σ‖≤1)
      (ω : AnisotropicDisorderBrownianSample n × Configuration n) (q : ClockLevel) (P : CompactForest X) :
      ‖anchorForestAt D μ F ω x q P‖≤1 := by
    cases P with
    | nil => simp [anchorForestAt]
    | cons T P =>
      simp only [anchorForestAt]
      split_ifs
      · rw [norm_mul]
        exact (mul_le_mul (anchorTensorAt_bound hF ω T) (conditionalForestTensor_norm_le_one D μ F hF q P _)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have ht := conditionalForestTensor_norm_le_one D μ F hF q (.cons T .nil)
          (anisotropicNativeObservation D μ q ω.1)
        simp only [conditionalForestTensor,mul_one] at ht
        rw [norm_mul]
        exact (mul_le_mul ht (anchorForestAt_bound hF ω q P) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  termination_by structural P
end

theorem clippedAnchorTensor_integral_cont (s : ℝ) (T : CompactShape X) (hF : ∀ z σ,‖F z σ‖≤1)
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ z,‖W z‖≤B) :
    Continuous (fun r : clocks T =>
      ∫ ω, W ω.1*anchorTensorAt D μ F ω x (CompactShape.realize T (CompactShape.clip 0 T r)) ∂anisotropicMeasureSpinPathLaw D μ s) := by
  let _ := clockSecondCountable T
  let ν := anisotropicMeasureSpinPathLaw D μ s
  let _ : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (anisotropicMeasureSpinPathLaw D μ s))
  apply continuous_iff_continuousAt.mpr
  intro r
  have hM (q : clocks T) :
      AEStronglyMeasurable (fun ω => W ω.1*anchorTensorAt D μ F ω x (CompactShape.realize T (CompactShape.clip 0 T q))) ν :=
    ((hW.comp measurable_fst).mul (anchorTensorAt_meas D μ F x (CompactShape.realize T (CompactShape.clip 0 T q)))).aestronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall hM)
    (.of_forall fun q => .of_forall fun ω => (norm_mul _ _).trans_le
      ((mul_le_mul (hB ω.1) (anchorTensorAt_bound D μ F x hF ω (CompactShape.realize T (CompactShape.clip 0 T q)))
        (norm_nonneg _) ((norm_nonneg _).trans (hB ω.1))).trans_eq (mul_one _))) (integrable_const _)
  refine .of_forall fun ω => tendsto_const_nhds.mul ?_
  exact ((anchorTensorAt_clip_cont D μ F ω x T).comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto

def clippedAnchorNamed (s : ℝ) (x : X) (T : CompactTree X) (M : Finset X)
    (G : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ) : ℝ :=
  if T.labels.Nodup then
    ∑ a, G a * ∫ ω, W ω.1 * anchorTensorAt D μ (indicatorObs (fun _ _ => 1) M a) ω x (Rearranged.restore id 0 T)
      ∂anisotropicMeasureSpinPathLaw D μ s
  else 0

theorem indicatorObs_norm_one (M : Finset X) (a : Assignment (Configuration n) M) (y : X) (σ : Configuration n) :
    ‖indicatorObs (fun _ _ => 1) M a y σ‖≤1 := by
  unfold indicatorObs
  split_ifs <;> simp [Cascade.stateIndicator_apply]
  split_ifs <;> norm_num

theorem clippedAnchorNamed_cont (s : ℝ) (x : X) (T : CompactShape X) (M : Finset X)
    (G : clocks T → Assignment (Configuration n) M → ℝ) (hG : ∀ a, Continuous (G · a))
    (W : AnisotropicDisorderBrownianSample n → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ ω,‖W ω‖≤B) :
    Continuous (fun q : clocks T => clippedAnchorNamed D μ s x (CompactShape.realize T q) M (G q) W) := by
  simp only [clippedAnchorNamed,labels_realize,Rearranged.restore_realize,mapClocks_id]
  by_cases hn : (shapeLabels T).Nodup
  · simp only [ite_eq_left hn]
    apply continuous_finsetSum _ (fun a _ => (hG a).mul ?_)
    exact clippedAnchorTensor_integral_cont D μ _ x s T (indicatorObs_norm_one M a) W hW hB
  · simp only [ite_eq_right hn,continuous_const]

theorem clippedAnchorNamed_eq (s : ℝ) (x : X) (T : CompactTree X) (hT : T.forward 0)
    (M : Finset X) (G : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hn : T.labels.Nodup) (hx : x∈T.labels) :
    clippedAnchorNamed D μ s x T M G W=T.anchoredNamed D μ s x M G W := by
  obtain ⟨P,hP,he,hxA,hPS⟩ := T.focus_of_nodup x hn hx
  rw [clippedAnchorNamed,ite_eq_left hn,CompactTree.anchoredNamed,hP,Option.elim_some,
    Rearranged.restore_ordered id 0 T hT,T.retime_eq_of_fixed id (fun _ _ => rfl)]
  unfold Spine.anchoredNamed Spine.anchoredTensor
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [he,anchorTensorAt_plug D μ _ z x P.stem P.terminal hxA hPS]

theorem clippedAnchorNamed_stable (s : ℝ) (x : X) {T U : CompactTree X} (e : Rearranged T U)
    (M : Finset X) (G : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ) :
    clippedAnchorNamed D μ s x T M G W=clippedAnchorNamed D μ s x U M G W := by
  simp only [clippedAnchorNamed,← e.labels]
  split_ifs with hn
  · apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply integral_congr_ae
    exact .of_forall fun z => by
      have h := e.clock id 0
      have hL : (Rearranged.restore id 0 T).labels=T.labels := CompactTree.restore_labels id 0 T
      dsimp only
      rw [anchorTensorAt_rearranged D μ _ z x h (hL.symm ▸ hn)]
  · rfl

theorem clippedAnchorNamed_bound (s : ℝ) (x : X) (T : CompactTree X) (M : Finset X)
    (G : Assignment (Configuration n) M → ℝ) (W : AnisotropicDisorderBrownianSample n → ℝ)
    {C B : ℝ} (hC : 0≤C) (hB : 0≤B) (hG : ∀ a, ‖G a‖≤C) (hW : ∀ ω, ‖W ω‖≤B) :
    ‖clippedAnchorNamed D μ s x T M G W‖≤(Fintype.card (Assignment (Configuration n) M):ℝ)*(C*B) := by
  unfold clippedAnchorNamed
  split_ifs
  · refine (norm_sum_le _ _).trans ?_
    have e : (Fintype.card (Assignment (Configuration n) M):ℝ)*(C*B)=
        ∑ _ : Assignment (Configuration n) M, C*B := by simp
    rw [e]
    apply Finset.sum_le_sum
    intro a _
    rw [norm_mul]
    have ht := norm_integral_le_of_norm_le_const (μ := anisotropicMeasureSpinPathLaw D μ s)
      (.of_forall fun ω => (norm_mul _ _).trans_le ((mul_le_mul (hW ω.1)
        (anchorTensorAt_bound D μ _ x (indicatorObs_norm_one M a) ω (Rearranged.restore id 0 T))
        (norm_nonneg _) hB).trans_eq (mul_one _)))
    exact mul_le_mul (hG a) (ht.trans_eq (by rw [probReal_univ,mul_one])) (norm_nonneg _) hC
  · simpa only [norm_zero] using mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC hB)

end
end SKSharp.Heat
