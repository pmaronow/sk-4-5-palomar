module
public import SKUpper.Route.Marked.CubicRestorationQuadraticBudget
public import SKUpper.Route.Marked.CubicRestorationQuadraticDerivative
public import SKUpper.Route.Marked.QuadraticRestorationNativeCells
import all SKUpper.Route.Marked.CubicRestorationQuadraticBudget
import all SKUpper.Route.Marked.QuadraticRestorationNativeCells
import all SKUpper.Route.Marked.QuadraticRestorationPacketBound
import all SKUpper.Route.FreshReuseTailSections
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration
open Marked.NativeSchedule
open SKUpper.Route.RestorationNative (Protection)
open SKUpper.Route.RestorationSlope (term integral_eq_on_same_base readout)
open private quadraticRestorationIntegral_bound from SKUpper.Route.Marked.CubicRestorationQuadraticBudget
open private QuadraticRestoration.singleBaseCharged QuadraticRestoration.protectedBaseCharged
  from SKUpper.Route.Marked.QuadraticRestorationNativeCells
open private QuadraticRestoration.quadraticPacketConstant from SKUpper.Route.Marked.QuadraticRestorationPacketBound
open private FreshReuseTailSections.fixedFamily FreshReuseTailSections.fixedFamily_eq
  from SKUpper.Route.FreshReuseTailSections
open private ChargedHistory fourthCharge fourthCharge_pos taylorProtectedRate_nonneg_here
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem packetQuadraticSlope_derivative_price
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {C R W : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 0 ≤ W)
    {k : ℕ} (packet : ConnectedAppends D k) (hK : k ≤ 4) (hBase : ChargedHistory D W packet.base)
    (left right : Fin k) (protect : Protection k) (paired : Bool)
    (hWidth : match protect with | none => 1 ≤ R | some _ => endpointWidth D.N ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hMoment : FourthRestMomentBound D t C) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => sourcePrefactor D paired * packet.integral
      (fun u v => term D A left right protect x (packet.summand u v))) d (Icc 0 1) t ∧
      |d| ≤ QuadraticRestoration.quadraticPacketConstant β C * R *
        (W + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  let g : AllGeometry A := fun k H => (hA k H (history_arity_pos H)).1
  let F : Marked.NativeSchedule.HistoryFamily Unit k := FreshReuseTailSections.fixedFamily packet.base
  let E := connectedAt A g F ()
  have hEq : packet.base = E.base := (FreshReuseTailSections.fixedFamily_eq packet.base).symm
  have hCharged : ChargedHistory D W E.base := hEq ▸ hBase
  let d := sourcePrefactor D paired * E.integral (fun u v =>
    quadraticTermRestoration D A left right protect t (E.summand u v))
  have hd := (scheduledQuadraticSlope_hasDerivWithinAt dom jets normal hA g F left right protect () ht).const_mul
    (sourcePrefactor D paired)
  refine ⟨d,?_,quadraticRestorationIntegral_bound jets normal dom A hA β hβ hC hR hW E hK hCharged
    left right protect paired hWidth ht hMoment⟩
  exact hd.congr_of_mem (fun r _ => congrArg (sourcePrefactor D paired * ·)
    (integral_eq_on_same_base dom g packet E left right protect r hEq)) ht

private theorem originalQuadraticSlope_derivative_price
    (attachments : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (β : ℝ) (hβ : D.β = β) {C : ℝ} (hC : 0 ≤ C) (test : MarkedTest)
    (p q : Level) (original : activeOriginalDomain D test p q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hMoment : FourthRestMomentBound D t C) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => quadraticRestorationSlope D test p q x false) d (Icc 0 1) t ∧
      |d| ≤ QuadraticRestoration.quadraticPacketConstant β C * taylorProtectedRate D test *
        (restorationCharge D p + restorationCharge D q + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  obtain ⟨A₀,hA₀⟩ := attachments.2 D K trial dom
  have avail : Nonempty (realizedChoices D) := ⟨⟨A₀,hA₀⟩⟩
  let A := (Classical.choice avail).val
  have hA : RealizedSourceChoices D A := (Classical.choice avail).property
  let geo : AllGeometry A := fun k H => (hA k H (history_arity_pos H)).1
  let W := fourthCharge D p + fourthCharge D q
  have hW : 0 ≤ W := add_nonneg (fourthCharge_pos D p).le (fourthCharge_pos D q).le
  have hR := taylorProtectedRate_nonneg_here D test
  cases test with
  | oneOriginal =>
    have hp : prescribedOriginal D p := original
    let native := SKUpper.Route.singleForkScheduledChoice A geo ⟨p,hp.1⟩
    have chosen : Nonempty (singleForkAppendsChoice D p) := ⟨native⟩
    let packet := (Classical.choice chosen).val
    have hBase : ChargedHistory D W packet.base :=
      QuadraticRestoration.singleBaseCharged hp (Classical.choice chosen).property.1
    obtain ⟨d,hd,hPay⟩ := packetQuadraticSlope_derivative_price jets normal dom A hA β hβ hC hR hW
      packet (by decide) hBase 0 1 none false le_rfl ht hMoment
    refine ⟨d, ?_, hPay⟩
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left avail,dite_eq_left chosen]
    change HasDerivWithinAt (fun x => sourcePrefactor D false * packet.integral
      (fun u v => term D A 0 1 none x (packet.summand u v))) d (Icc 0 1) t
    exact hd
  | protectedPair =>
    have hpq : orderedOriginals D p q := original
    let native := SKUpper.Route.scheduledProtectedEndpointPacket geo hpq
    have chosen : Nonempty (protectedAppendsChoice D p q) := ⟨native⟩
    let packet := (Classical.choice chosen).val
    have hBase : ChargedHistory D W packet.base :=
      QuadraticRestoration.protectedBaseCharged hpq (Classical.choice chosen).property.1
    obtain ⟨d,hd,hPay⟩ := packetQuadraticSlope_derivative_price jets normal dom A hA β hβ hC hR hW
      packet (by decide) hBase 0 1 (some (q,2,3)) true le_rfl ht hMoment
    refine ⟨d, ?_, hPay⟩
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left avail,dite_eq_left chosen]
    change HasDerivWithinAt (fun x => sourcePrefactor D true * packet.integral
      (fun u v => term D A 0 1 (some (q,2,3)) x (packet.summand u v))) d (Icc 0 1) t
    exact hd

end SKUpper.Route.MarkedHeat.CubicRestoration
