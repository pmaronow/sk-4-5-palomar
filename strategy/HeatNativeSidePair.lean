module
public import HeatFarReadout
public import ShortThermalNativeArm
import all SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators NNReal

namespace SKSharp.Heat
noncomputable section

open SKSharp.Path SKSharp.Moving SKSharp.Thermal
open private projection_eq_raw from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main

variable (D : Trial)

abbrev stateDraw (q : Level) : Kernel (VectorState D.N) (Configuration D.N) :=
  cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q

def statePairRead (q : Level) (F : PairSpin D → ℝ) (x : VectorState D.N) : ℝ :=
  ∫ y, F y ∂(stateDraw D q ×ₖ stateDraw D q) x

theorem statePairRead_measurable (q : Level) (F : PairSpin D → ℝ) : Measurable (statePairRead D q F) :=
  (measurable_of_finite F).stronglyMeasurable.integral_kernel.measurable

theorem statePairRead_bound (q : Level) (F : PairSpin D → ℝ) {C : ℝ} (hF : ∀ x, ‖F x‖≤C)
    (x : VectorState D.N) : ‖statePairRead D q F x‖≤C := by
  have := norm_integral_le_of_norm_le_const (μ := (stateDraw D q ×ₖ stateDraw D q) x) (.of_forall hF)
  simpa only [statePairRead,probReal_univ,mul_one] using this

def pathPairRead (q : Level) (F : PairSpin D → ℝ) (ω : Point D) : ℝ :=
  ∫ y, F y ∂(draw D q ω).prod (draw D q ω)

theorem pathPairRead_state (q : Level) (F : PairSpin D → ℝ) (ω : Point D) :
    pathPairRead D q F ω = statePairRead D q F (vectorTrialObservation D q ω.1) := by
  unfold pathPairRead statePairRead
  rw [Kernel.prod_apply]
  rfl

theorem pathPairRead_power (q : Level) (w : ℝ) (m : ℕ) (ω : Point D) :
    pathPairRead D q (fun y => |(overlap D.N y.1 y.2-expectedSelfOverlap D q)/w|^m) ω =
      sidePair D q w m ω := by
  unfold pathPairRead sidePair
  rw [integral_prod _ Integrable.of_finite]

def nativePairRead (hρ : 0<D.ρ) (q : Level) (F : PairSpin D → ℝ) (x : AnisotropicObservationState D.N) : ℝ :=
  ∫ y, F y ∂(nativeTerminal D hρ q ×ₖ nativeTerminal D hρ q) x

theorem nativePairRead_measurable (hρ : 0<D.ρ) (q : Level) (F : PairSpin D → ℝ) :
    Measurable (nativePairRead D hρ q F) :=
  (measurable_of_finite F).stronglyMeasurable.integral_kernel.measurable

theorem nativeTerminal_eq_state_ae (hρ : 0<D.ρ) (q : Level) :
    ∀ᵐ z ∂trialNativeLaw D hρ,
      nativeTerminal D hρ q (trialState D hρ q z) =
        stateDraw D q (completedState D.β (oldTime D) (trialState D hρ q z)) := by
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D hρ) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D hρ⟩
  filter_upwards [nativeTerminal_ae_eq_trialKernel D hρ q,hMP.quasiMeasurePreserving.ae (draw_native D q)] with z hz hd
  rw [hz,trialCompletedState_path,← hd]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativePairRead_path_ae (hρ : 0<D.ρ) (q : Level) (F : PairSpin D → ℝ) :
    ∀ᵐ z ∂trialNativeLaw D hρ,
      nativePairRead D hρ q F (trialState D hρ q z) = pathPairRead D q F (standardSKMarkedCompression z) := by
  filter_upwards [nativeTerminal_eq_state_ae D hρ q] with z hz
  unfold nativePairRead
  rw [Kernel.prod_apply,hz,trialCompletedState_path,pathPairRead_state,statePairRead,Kernel.prod_apply]
  rfl

def nativePairFuture (hρ : 0<D.ρ) (p q : Level) (F : PairSpin D → ℝ) (x : AnisotropicObservationState D.N) : ℝ :=
  ∫ y, nativePairRead D hρ q F y ∂nativeAdvance D hρ p q x

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
theorem nativePairFuture_projection (hN : 2≤D.N) (hρ : 0<D.ρ) {p q : Level} (hpq : p≤q)
    (F : PairSpin D → ℝ) :
    ∀ᵐ z ∂trialNativeLaw D hρ,
      nativePairFuture D hρ p q F (trialState D hρ p z) =
        (law D)[pathPairRead D q F | past D p] (standardSKMarkedCompression z) := by
  let B := completedState (n := D.N) D.β (oldTime D)
  let f := statePairRead D q F
  let V := fun z : Sample D => f (vectorTrialObservation D q z.1)
  let E : Set (AnisotropicObservationState D.N) := {z | nativePairRead D hρ q F z = f (B z)}
  have hE : MeasurableSet E := measurableSet_eq_fun (nativePairRead_measurable D hρ q F)
    ((statePairRead_measurable D q F).comp (completedState_measurable D.β (oldTime D)))
  have hab : ∀ᵐ z ∂trialNativeLaw D hρ, trialState D hρ q z ∈ E := by
    filter_upwards [nativePairRead_path_ae D hρ q F] with z hz
    change nativePairRead D hρ q F (trialState D hρ q z) = f (B (trialState D hρ q z))
    rw [hz,pathPairRead_state]
    unfold f B
    rw [trialCompletedState_path]
    rfl
  have ha := trialState_advance_ae D hρ hpq hE hab
  let C := ∑ y : PairSpin D, ‖F y‖
  have hC (x : PairSpin D) : ‖F x‖≤C := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
  have hb (z : VectorState D.N) : ‖f z‖≤C := statePairRead_bound D q F hC z
  have hf : Measurable f := statePairRead_measurable D q F
  have hVm : Measurable V := hf.comp ((vectorTrialObservation_measurable D q).comp measurable_fst)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hVi : Integrable V (physicalLaw D) := Integrable.of_bound hVm.aestronglyMeasurable C (.of_forall fun _ => hb _)
  have hRaw := projection_eq_raw D p (native.spin.1 D hN hρ).1 hVm hVi
  have hCond := (vectorTrialTransition_condExp D hpq f hf C hb).symm.trans hRaw
  have hMP : MeasurePreserving standardSKMarkedCompression (trialNativeLaw D hρ) (physicalLaw D) :=
    ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D hρ⟩
  filter_upwards [ha,hMP.quasiMeasurePreserving.ae hCond] with z hz hc
  let ω := standardSKMarkedCompression z
  have hProj : physicalProjection D p V ω = (law D)[pathPairRead D q F | past D p] ω := by
    have : V = pathPairRead D q F := (funext fun w => pathPairRead_state D q F w).symm
    rw [← this]
    rfl
  unfold nativePairFuture
  calc
    _ = ∫ y, f (B y) ∂nativeAdvance D hρ p q (trialState D hρ p z) := integral_congr_ae hz
    _ = ∫ y, f y ∂vectorTrialTransition D p q (vectorTrialObservation D p ω.1) := by
      rw [completedTransition_integral D hρ hpq f hf,trialCompletedState_path]
      rfl
    _ = _ := hc.trans hProj

end
end SKSharp.Heat
