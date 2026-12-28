module
public import SKUpper.Route.Marked.CubicRestorationAxis
public import SKUpper.Route.Marked.CubicRestorationOriginalBudget
public import SKUpper.Route.Marked.QuadraticRestorationNativeCells
public import SKUpper.Route.Marked.CubicRestorationSlots
import all SKUpper.Route.Marked.CubicRestorationOriginalBudget
import all SKUpper.Route.Marked.QuadraticRestorationNativeCells
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration
open Marked.NativeSchedule (AllGeometry history_arity_pos)
open private oneOriginalSplit_paid protectedSplit_paid from SKUpper.Route.Marked.CubicRestorationOriginalBudget
open private QuadraticRestoration.singleBaseCharged QuadraticRestoration.protectedBaseCharged
  from SKUpper.Route.Marked.QuadraticRestorationNativeCells
open private ChargedHistory fourthCharge fourthCharge_pos jetConstant jetConstant_pos
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem originalSplit_derivative_price
    (attachments : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (β : ℝ) (hβ : D.β = β) {C : ℝ} (hC : 0 ≤ C) (test : MarkedTest)
    (p q : Level) (original : activeOriginalDomain D test p q)
    (moves : List (Fin 2)) (hmoves : moves.length = 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hMoment : FourthRestMomentBound D t C) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => activeSplitCorner D test p q moves x false) d (Icc 0 1) t ∧
      |d| ≤ (4 * (jetConstant β ^ 4 * C)) * taylorProtectedRate D test *
        (restorationCharge D p + restorationCharge D q + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  obtain ⟨A₀,hA₀⟩ := attachments.2 D K trial dom
  have avail : Nonempty (realizedChoices D) := ⟨⟨A₀,hA₀⟩⟩
  let A := (Classical.choice avail).val
  have hA : RealizedSourceChoices D A := (Classical.choice avail).property
  let geo : AllGeometry A := fun k H => (hA k H (history_arity_pos H)).1
  let W := fourthCharge D p + fourthCharge D q
  have hW : 0 ≤ W := add_nonneg (fourthCharge_pos D p).le (fourthCharge_pos D q).le
  cases test with
  | oneOriginal =>
    have hp : prescribedOriginal D p := original
    let native := SKUpper.Route.singleForkScheduledChoice A geo ⟨p,hp.1⟩
    have chosen : Nonempty (singleForkAppendsChoice D p) := ⟨native⟩
    let H := (Classical.choice chosen).val.base
    have hH : ChargedHistory D W H := QuadraticRestoration.singleBaseCharged hp (Classical.choice chosen).property.1
    let X := mixedCubicOneOriginalFactors D H
    let d := restoredSplitJet A t moves X
    have hd := restoredSplitJet_hasDerivWithinAt jets normal dom A hA moves X (B := 1) le_rfl
      (mixedCubicOneOriginalFactorBounds D H).2 ht
    have hp := oneOriginalSplit_paid jets normal dom A hA β hβ ht hC hW hMoment moves hmoves H hH
    refine ⟨d, ?_, ?_⟩
    · simp only [activeSplitCorner,chooseSourceValue,dite_eq_left avail,dite_eq_left chosen]
      change HasDerivWithinAt (fun x => splitSourceJet A x false moves X) d (Icc 0 1) t
      exact hd
    · have hM : 0 ≤ W + ∫ z, restorationCharge D z ∂freeMeasure D :=
        add_nonneg hW (integral_nonneg fun z => (fourthCharge_pos D z).le)
      change |d| ≤ (4 * (jetConstant β ^ 4 * C)) * 1 * (W + ∫ z, restorationCharge D z ∂freeMeasure D)
      have hG : 0 ≤ jetConstant β ^ 4 * C := by positivity
      exact hp.trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_right (by linarith) hM)
  | protectedPair =>
    have hpq : orderedOriginals D p q := original
    let native := SKUpper.Route.scheduledProtectedEndpointPacket geo hpq
    have chosen : Nonempty (protectedAppendsChoice D p q) := ⟨native⟩
    let H := (Classical.choice chosen).val.base
    have hH : ChargedHistory D W H := QuadraticRestoration.protectedBaseCharged hpq (Classical.choice chosen).property.1
    let X := mixedCubicProtectedFactors D q H false
    let Y := mixedCubicProtectedFactors D q H true
    let d := restoredSplitJet A t moves X - restoredSplitJet A t moves Y
    have hBound (b : Bool) := mixedCubicProtectedFactorBounds D q H b
    have hd₁ := restoredSplitJet_hasDerivWithinAt jets normal dom A hA moves X
      (hBound false).1 (hBound false).2.2 ht
    have hd₂ := restoredSplitJet_hasDerivWithinAt jets normal dom A hA moves Y
      (hBound true).1 (hBound true).2.2 ht
    refine ⟨d, ?_, protectedSplit_paid jets normal dom A hA β hβ ht hC hW hMoment moves hmoves H hH q⟩
    simp only [activeSplitCorner,chooseSourceValue,dite_eq_left avail,dite_eq_left chosen]
    change HasDerivWithinAt (fun x => splitSourceJet A x false moves X - splitSourceJet A x false moves Y)
      d (Icc 0 1) t
    exact hd₁.fun_sub hd₂

end SKUpper.Route.MarkedHeat.CubicRestoration
