module
public import ShortMixedAnchorRead
public import ShortMixedProjectedMoment
public import ShortMixedProjectionReadout
public import KCompactRetimingTrim

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape Thermal
variable {X : Type} {n : ℕ}

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem CompactTree.anchoredNamed_trim_moving (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (a : X) (T U : CompactTree X) (keep : X → Prop) (hK : keep a)
    (hTrim : T.trimKeep keep=some U) (hN : T.labels.Nodup) (ha : a∈T.labels)
    (M : Finset X) (hM : ∀ x∈M,keep x) (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (σ : ClockLevel → ClockLevel) (v q : ClockLevel) (hNo : v∉U.forkNodes)
    (hT : (T.retimeClocks (Function.update σ v q)).forward 0) :
    (T.retimeClocks (Function.update σ v q)).anchoredNamed D μ s a M F W =
      (U.retimeClocks σ).anchoredNamed D μ s a M F W := by
  have he : U.retimeClocks (Function.update σ v q)=U.retimeClocks σ := by
    apply U.retime_congr_forkNodes
    intro z hz
    have h : z≠v := fun e => hNo (e ▸ hz)
    exact Function.update_of_ne h _ _
  have hTrim' : (T.retimeClocks (Function.update σ v q)).trimKeep keep=some (U.retimeClocks σ) := by
    rw [CompactTree.retime_trim,hTrim,Option.map_some,he]
  exact CompactTree.anchoredNamed_onTrim D μ s a _ _ hT (by simpa only [CompactTree.retime_labels] using hN)
    (by simpa only [CompactTree.retime_labels] using ha) M F W keep hK hM hTrim'

namespace Sites

open MarkedNames
variable {O : Type}
local instance : DecidableEq (Name O) := Classical.decEq _

theorem anchoredLaw_fst_preserving (D : Trial) (ht : 0<D.ρ) (S : Spine (Name O)) :
    MeasurePreserving Prod.fst (anchoredLaw D ht S) (trialNativeLaw D ht) := by
  let K : Kernel (AnisotropicDisorderBrownianSample D.N × Configuration D.N) (Spine.SideOutcome D.N S) :=
    (S.sideKernel (trialCompleted D ht) D.profile.val).comap Prod.fst measurable_fst
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  refine ⟨measurable_fst,?_⟩
  change (trialNativeLaw D ht ⊗ₘ K).fst=trialNativeLaw D ht
  exact Measure.fst_compProd _ _

theorem anchoredLaw_path_preserving (D : Trial) (ht : 0<D.ρ) (S : Spine (Name O)) :
    MeasurePreserving (fun z : AnchoredOutcome D S => standardSKMarkedCompression z.1)
      (anchoredLaw D ht S) (physicalLaw D) := by
  have hE : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D ht) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
  exact hE.comp (anchoredLaw_fst_preserving D ht S)

theorem anchoredPredictor_eq_path (D : Trial) (ht : 0<D.ρ) (q : Level) (S : Spine (Name O)) :
    ∀ᵐ z : AnchoredOutcome D S ∂anchoredLaw D ht S,
      anchorPredictor D ht q z.1.1=centeredSelf D q (standardSKMarkedCompression z.1) := by
  exact (anchoredLaw_fst_preserving D ht S).quasiMeasurePreserving.ae (nativeForkPredictor_ae D ht q)

theorem anchoredNamed_conditionalOverlap (D : Trial) (ht : 0<D.ρ) (q : Level)
    (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ z∈M,(S.plug (.leaf A)).labels.count z=1) :
    S.anchoredNamed (trialCompleted D ht) D.profile.val D.s A M F (anchorPredictor D ht q) =
      ∫ z, F (readNames M (S.sideSpinShape A) (S.readSideSpin A z)) *
        centeredSelf D q (standardSKMarkedCompression z.1) ∂anchoredLaw D ht S := by
  have he := S.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M F (anchorPredictor D ht q)
    (anchorPredictor_measurable D ht q) (anchorPredictor_bound D ht q) hM
  rw [he]
  apply integral_congr_ae
  filter_upwards [anchoredPredictor_eq_path D ht q S] with z hz
  rw [hz,mul_comm]

end Sites

end
end SKSharp.Heat
