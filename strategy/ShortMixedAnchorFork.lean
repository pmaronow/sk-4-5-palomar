module
public import ShortMixedAnchorRead
public import EnergySpineTrialFactor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape CompactTree
variable {X : Type} {n : ℕ}
local infixr:65 " +++ " => CompactForest.append

set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false

def Spine.attach (S P : Spine X) : Spine X :=
  match S with
  | .hole => P
  | .fork p L S R => .fork p L (S.attach P) R

theorem Spine.attach_plug (S P : Spine X) (U : CompactTree X) :
    (S.attach P).plug U=S.plug (P.plug U) := by
  induction S with
  | hole => rfl
  | fork p L S R ih => simp only [Spine.attach,Spine.plug,ih]

theorem Spine.nativeWeight_attach (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (F : X → Configuration n → ℝ) (S P : Spine X) (ω : AnisotropicDisorderBrownianSample n) :
    (S.attach P).nativeWeight D μ F ω=S.nativeWeight D μ F ω*P.nativeWeight D μ F ω := by
  induction S with
  | hole => exact (one_mul _).symm
  | fork p L S R ih =>
    simp only [Spine.attach,Spine.nativeWeight,ih]
    ring

theorem Spine.anchoredTensor_attach_fork (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)
    (F : X → Configuration n → ℝ) (S P : Spine X) (q : ClockLevel) (L R : CompactForest X) (A : Multiset X)
    (hS : S.ordered 0) (hCut : S.cut 0≤q) (hP : P.ordered q)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W)
    {C : ℝ} (hC : ∀ ω,‖W ω‖≤C) :
    (S.attach (.fork q L P R)).anchoredTensor D μ s A F W =
      ∫ ω, W ω*(S.nativeWeight D μ F ω * conditionalForestTensor D μ F q (L +++ .cons (P.plug (.leaf A)) R)
        (anisotropicNativeObservation D μ q ω)) ∂anisotropicMeasureSampleLaw D μ s := by
  let v := anisotropicNativeObservation D μ q
  let B : AnisotropicDisorderBrownianSample n → ℝ := fun ω =>
    W ω*S.nativeWeight D μ F ω*conditionalForestTensor D μ F q L (v ω)*conditionalForestTensor D μ F q R (v ω)
  have hV := adapted_anisotropicNativeObservation D μ q
  have hSM : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] (S.nativeWeight D μ F) :=
    (S.nativeWeight_adapted D μ F 0 hS).mono ((anisotropicBrownianFiltration n).mono (Real.toNNReal_mono hCut)) le_rfl
  have hB : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] B :=
    (((hW.mul hSM).mul ((conditionalForestTensor_data D μ F q L).1.comp hV)).mul
      ((conditionalForestTensor_data D μ F q R).1.comp hV))
  obtain ⟨K,hK,hS'⟩ := S.nativeWeight_bound D μ F
  obtain ⟨_,M,hM,hLb⟩ := conditionalForestTensor_data D μ F q L
  obtain ⟨_,N,_,hRb⟩ := conditionalForestTensor_data D μ F q R
  have hb (ω : AnisotropicDisorderBrownianSample n) : ‖B ω‖≤C*K*M*N := by
    unfold B
    simp only [norm_mul]
    have hCK : 0≤C*K := mul_nonneg ((norm_nonneg _).trans (hC ω)) hK
    exact mul_le_mul (mul_le_mul (mul_le_mul (hC ω) (hS' ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))
      (hLb _) (norm_nonneg _) hCK) (hRb _) (norm_nonneg _) (mul_nonneg hCK hM)
  have he := P.native_weighted_terminal D μ F s q hP A hB hb
  calc
    _ = ∫ ω, B ω.1*P.nativeWeight D μ F ω.1*(A.map fun x => F x ω.2).prod ∂anisotropicMeasureSpinPathLaw D μ s := by
      unfold Spine.anchoredTensor
      apply integral_congr_ae
      exact .of_forall fun ω => by
        dsimp only
        rw [nativeWeight_attach]
        simp only [Spine.nativeWeight,B,v]
        ring
    _ = ∫ ω, B ω*conditionalTensor D μ F q (P.plug (.leaf A)) (v ω) ∂anisotropicMeasureSampleLaw D μ s :=
      he.symm
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun ω => by
        dsimp only
        rw [conditionalForestTensor_append,conditionalForestTensor]
        unfold B v
        ring

end
end SKSharp.Heat
