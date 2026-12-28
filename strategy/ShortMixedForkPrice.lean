module
public import ShortMixedForkMean
public import ShortMixedConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Scalar

set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

def nativeForkVariance (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (v : AnisotropicObservationState D.N) : ℝ :=
  nativePairRead D ht p (fun σ => (centeredDrawOverlap D p σ-nativeForkPredictor D ht p v)^2) v

theorem forkPairTest_product_price (D : Trial) (ht : 0 < D.ρ) (p : Level) (P : CompactForestShape X)
    (r : forestClocks P) (ho : forestClockOrdered p P r)
    (x y z t : X) (hSep₁ : separatesPair x y P) (hSep₂ : separatesPair z t P)
    (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (hz : (forestShapeLabels P).count z=1) (ht' : (forestShapeLabels P).count t=1)
    (v : AnisotropicObservationState D.N) :
    let B := nativeForkPredictor D ht p v
    |(∫ σ, forkPairTest D p P x y σ*forkPairTest D p P z t σ
        ∂forestKernel (trialCompleted D ht) D.profile.val p P r v)-B^2| ≤ nativeForkVariance D ht p v := by
  intro B
  let Q := forestKernel (trialCompleted D ht) D.profile.val p P r v
  let _ := forestOutcomeSingleton (S := Configuration D.N) P
  let _ := forestKernel_markov (trialCompleted D ht) D.profile.val p P r
  let F := fun σ => forkPairTest D p P x y σ-B
  let G := fun σ => forkPairTest D p P z t σ-B
  have hF : MemLp F ⊤ Q := MemLp.of_bound (measurable_of_finite F).aestronglyMeasurable _
    (.of_forall fun σ => Finset.single_le_sum (fun τ _ => norm_nonneg (F τ)) (Finset.mem_univ σ))
  have hG : MemLp G ⊤ Q := MemLp.of_bound (measurable_of_finite G).aestronglyMeasurable _
    (.of_forall fun σ => Finset.single_le_sum (fun τ _ => norm_nonneg (G τ)) (Finset.mem_univ σ))
  have hw : MemLp (fun _ : ForestOutcome (Configuration D.N) P => (1:ℝ)) ⊤ Q := memLp_const _
  have hNon : 0 ≤ nativeForkVariance D ht p v := integral_nonneg fun _ => sq_nonneg _
  have h := weightedResidualPair_abs_le hw hF hG
  simp only [abs_one,one_mul] at h
  change |(∫ σ, forkPairTest D p P x y σ*forkPairTest D p P z t σ ∂Q)-B^2| ≤ _
  rw [forkPairTest_product_collapse D ht p P r ho x y z t hSep₁ hSep₂ hx hy hz ht' v,
    add_sub_cancel_left]
  change |∫ σ, F σ*G σ ∂Q| ≤ _
  have h₁ : (∫ σ, F σ^2 ∂Q) = nativeForkVariance D ht p v :=
    forkPairTest_residual_square D ht p P r ho x y hSep₁ hx hy v
  have h₂ : (∫ σ, G σ^2 ∂Q) = nativeForkVariance D ht p v :=
    forkPairTest_residual_square D ht p P r ho z t hSep₂ hz ht' v
  rwa [h₁,h₂,← pow_two,Real.sq_sqrt hNon] at h

theorem nativeForkVariance_ae (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      nativeForkVariance D ht p (trialState D ht p z) =
        Energy.drawThermal D p (standardSKMarkedCompression z) := by
  filter_upwards [nativeForkPredictor_ae D ht p,nativeTerminal_eq_state_ae D ht p] with z hZ hY
  unfold nativeForkVariance Energy.drawThermal nativePairRead
  rw [hZ, Kernel.prod_apply, hY, trialCompletedState_path]
  apply integral_congr_ae
  exact .of_forall fun y => by unfold centeredDrawOverlap centeredSelf; ring

end
end SKSharp.Heat
