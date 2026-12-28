module
public import ShortMixedForestPair
public import EnergySpineFork
public import EnergyThermalWeight

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Scalar SKSharp.Path

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

def centeredDrawOverlap (D : Trial) (p : Level) (z : PairSpin D) : ℝ :=
  overlap D.N z.1 z.2-expectedSelfOverlap D p

def nativeForkPredictor (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (z : AnisotropicObservationState D.N) : ℝ :=
  nativePairRead D ht p (centeredDrawOverlap D p) z

theorem pathPairRead_centered (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    pathPairRead D p (centeredDrawOverlap D p) =ᵐ[Path.law D] fun ω => centeredSelf D p ω := by
  filter_upwards [Energy.drawCentered_mean_zero D ht p] with ω hω
  unfold pathPairRead centeredDrawOverlap centeredSelf
  rw [show (fun z : PairSpin D => overlap D.N z.1 z.2-expectedSelfOverlap D p) =
    fun z => (overlap D.N z.1 z.2-selfOverlap D p ω)+(selfOverlap D p ω-expectedSelfOverlap D p) from
      funext fun _ => by ring,
    integral_add Integrable.of_finite (integrable_const _), hω, integral_const,probReal_univ,one_smul,zero_add]

theorem nativeForkPredictor_ae (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      nativeForkPredictor D ht p (trialState D ht p z) =
        centeredSelf D p (standardSKMarkedCompression z) := by
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  have he : pathPairRead D p (centeredDrawOverlap D p) =ᵐ[physicalLaw D] fun ω => centeredSelf D p ω :=
    pathPairRead_centered D ht p
  filter_upwards [nativePairRead_path_ae D ht p (centeredDrawOverlap D p),hMP.quasiMeasurePreserving.ae he] with z hz hz'
  exact hz.trans hz'

def forkPairTest (D : Trial) (p : Level) (P : CompactForestShape X) (x y : X)
    (σ : ForestOutcome (Configuration D.N) P) : ℝ :=
  centeredDrawOverlap D p
    (forestReadName (Configuration D.N) P x σ,forestReadName (Configuration D.N) P y σ)

theorem forkPairTest_integral (D : Trial) (ht : 0 < D.ρ) (p : Level) (P : CompactForestShape X)
    (r : forestClocks P) (ho : forestClockOrdered p P r)
    (x y : X) (hSep : separatesPair x y P) (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (v : AnisotropicObservationState D.N) :
    (∫ σ, forkPairTest D p P x y σ ∂forestKernel (trialCompleted D ht) D.profile.val p P r v) =
      nativeForkPredictor D ht p v := by
  unfold forkPairTest nativeForkPredictor nativePairRead
  rw [Kernel.prod_apply]
  exact forestKernel_separated_pair_integral (trialCompleted D ht) D.profile.val p P r ho x y hSep hx hy
    (centeredDrawOverlap D p) v

theorem forkPairTest_residual_square (D : Trial) (ht : 0 < D.ρ) (p : Level) (P : CompactForestShape X)
    (r : forestClocks P) (ho : forestClockOrdered p P r)
    (x y : X) (hSep : separatesPair x y P) (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (v : AnisotropicObservationState D.N) :
    (∫ σ, (forkPairTest D p P x y σ-nativeForkPredictor D ht p v)^2
        ∂forestKernel (trialCompleted D ht) D.profile.val p P r v) =
      nativePairRead D ht p (fun z => (centeredDrawOverlap D p z-nativeForkPredictor D ht p v)^2) v := by
  unfold forkPairTest nativePairRead
  rw [Kernel.prod_apply]
  exact forestKernel_separated_pair_integral (trialCompleted D ht) D.profile.val p P r ho x y hSep hx hy
    (fun z => (centeredDrawOverlap D p z-nativeForkPredictor D ht p v)^2) v

theorem forkPairTest_product_collapse (D : Trial) (ht : 0 < D.ρ) (p : Level) (P : CompactForestShape X)
    (r : forestClocks P) (ho : forestClockOrdered p P r)
    (x y z t : X) (hSep₁ : separatesPair x y P) (hSep₂ : separatesPair z t P)
    (hx : (forestShapeLabels P).count x=1) (hy : (forestShapeLabels P).count y=1)
    (hz : (forestShapeLabels P).count z=1) (ht' : (forestShapeLabels P).count t=1)
    (v : AnisotropicObservationState D.N) :
    let B := nativeForkPredictor D ht p v
    (∫ σ, forkPairTest D p P x y σ*forkPairTest D p P z t σ
      ∂forestKernel (trialCompleted D ht) D.profile.val p P r v) =
        B^2+(∫ σ, (forkPairTest D p P x y σ-B)*(forkPairTest D p P z t σ-B)
          ∂forestKernel (trialCompleted D ht) D.profile.val p P r v) := by
  intro B
  let Q := forestKernel (trialCompleted D ht) D.profile.val p P r v
  let _ := forestOutcomeSingleton (S := Configuration D.N) P
  let _ := forestKernel_markov (trialCompleted D ht) D.profile.val p P r
  let F := forkPairTest D p P x y
  let G := forkPairTest D p P z t
  have hF : (∫ σ, F σ ∂Q)=B := forkPairTest_integral D ht p P r ho x y hSep₁ hx hy v
  have hG : (∫ σ, G σ ∂Q)=B := forkPairTest_integral D ht p P r ho z t hSep₂ hz ht' v
  have he : (fun σ => (F σ-B)*(G σ-B)) = fun σ => F σ*G σ - (B*F σ+B*G σ) + B^2 := by
    funext σ
    ring
  change (∫ σ, F σ*G σ ∂Q) = B^2+∫ σ,(F σ-B)*(G σ-B) ∂Q
  rw [he,integral_add Integrable.of_finite (integrable_const _),integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,integral_const_mul,
    hF,hG,integral_const,probReal_univ,one_smul]
  ring

end
end SKSharp.Heat
