module
public import EnergyForestMarginal
public import PathSpine

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type}

theorem trialPathForest_readName_marginal (D : Trial) (hρ : 0 < D.ρ) (a : Level)
    (P : CompactForestShape X) (q : forestClocks P) (h : forestClockOrdered a P q)
    (x : X) (hx : (forestShapeLabels P).count x = 1) :
    ∀ᵐ ω ∂Path.law D, (trialPathForest D a P q ω).map (forestReadName (Configuration D.N) P x) =
      Path.draw D a ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) P
  let e := forestReadName (Configuration D.N) P x
  have he : Measurable e := measurable_of_finite _
  let K := trialPathForest D a P q
  let K' := K.map e
  have hK' : ∀ᵐ ω ∂trialNativeLaw D hρ,
      K' (standardSKMarkedCompression ω) = terminalKernel D a (standardSKMarkedCompression ω) := by
    filter_upwards [nativeTerminal_ae_eq_trialKernel D hρ a] with ω hw
    rw [show K' = K.map e from rfl, Kernel.map_apply _ he]
    change (trialPathForest D a P q (standardSKMarkedCompression ω)).map e = _
    rw [← trialPathForest_completed D hρ a P q h, ← Kernel.map_apply _ he,
      forestKernel_readName (trialCompleted D hρ) D.profile.val a P q h x hx, hw]
  have hs (σ : Configuration D.N) :
      ∀ᵐ ω ∂physicalLaw D, K' ω {σ} = terminalKernel D a ω {σ} := by
    have hm : MeasurableSet {ω | K' ω {σ} = terminalKernel D a ω {σ}} :=
      measurableSet_eq_fun (K'.measurable_coe (measurableSet_singleton σ))
        ((terminalKernel D a).measurable_coe (measurableSet_singleton σ))
    have h' := (ae_map_iff (μ := trialNativeLaw D hρ)
      (measurable_standardSKMarkedCompression (n := D.N)).aemeasurable hm).mpr ?_
    · rwa [trialNativeLaw_compression D hρ] at h'
    · filter_upwards [hK'] with ω hw
      exact congrArg (fun P : Measure (Configuration D.N) => P {σ}) hw
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [ae_all_iff.mpr hs, Path.draw_native D a] with ω hw hdraw
  rw [hdraw, ← Kernel.map_apply _ he]
  exact Measure.ext_of_singleton hw

end
end SKSharp.Heat.CompactShape
