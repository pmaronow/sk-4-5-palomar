module
public import SKUpper.Route.Marked.ThirdNativeQuadraticPrice
public import SKUpper.Route.RestorationSlopeExterior
public import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open Marked.NativeSchedule (AllGeometry history_arity_pos)
open SKUpper.Route.RestorationSlopeExterior (packetValue)
open private SKUpper.no_terminal_atom from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem quadraticRestorationSlope_third_price_of_scalar {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (dom : sourceTestDomain D K trial) (scalar : RestoredScalarBoundsOn D)
    {Δ v a : ℝ} (budget : UniformBudgetOn D Δ v a) (ha : 0 ≤ a)
    (tag : MarkedTest) (p q : Level) (original : activeOriginalDomain D tag p q) :
    |quadraticRestorationSlope D tag p q 1 true| ≤
      quadraticThirdConstant D.β * taylorProtectedRate D tag *
        (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a) := by
  obtain ⟨A₀,hA₀,_⟩ := Marked.realizedRankFamilyV4 D K trial dom
  have available : Nonempty (realizedChoices D) := ⟨⟨A₀,hA₀⟩⟩
  let A := (Classical.choice available).val
  have hA : RealizedSourceChoices D A := (Classical.choice available).property
  let geo : AllGeometry A := fun k H => (hA k H (history_arity_pos H)).1
  have htop := no_terminal_atom dom
  have hc : Marked.ClockData D := Marked.trialClockData_of_frozen Marked.trialVarianceTransportV4 D K trial dom.2.2
  have hMono : Monotone (varianceMap D) := hc.2.1
  have hMap : Measurable (varianceMap D) := hMono.measurable
  cases tag with
  | oneOriginal =>
    have hp : prescribedOriginal D p := original
    let native := SKUpper.Route.singleForkScheduledChoice A geo ⟨p,hp.1⟩
    have selected : Nonempty (singleForkAppendsChoice D p) := ⟨native⟩
    let packet := (Classical.choice selected).val
    have hBase (ranks : Fin 6 → ℝ) : NativeRankState D p q ranks ∅ 1 packet.base :=
      nativeRankState_single (Classical.choice selected).property.1 hp.1.1 hp.1.2
    have hPay := quadraticPacket_third_price dom scalar physicalSourceEndpointClosedV3 budget ha htop hMap A
      (fun k H hk => (hA k H hk).1) packet (by decide) 0 1 none false p q hBase
      (rate := 1) zero_le_one (by norm_num [restoredClipCost])
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
    change |packetValue D A packet 0 1 none 1 true false| ≤ _
    exact hPay
  | protectedPair =>
    have hpq : orderedOriginals D p q := original
    let native := SKUpper.Route.scheduledProtectedEndpointPacket geo hpq
    have selected : Nonempty (protectedAppendsChoice D p q) := ⟨native⟩
    let packet := (Classical.choice selected).val
    have hBase (ranks : Fin 6 → ℝ) : NativeRankState D p q ranks ∅ 1 packet.base :=
      nativeRankState_protected (Classical.choice selected).property.1
        hpq.1.1.1 hpq.2.1.1.1 hpq.1.1.2 hpq.2.1.1.2
    have hPay := quadraticPacket_third_price dom scalar physicalSourceEndpointClosedV3 budget ha htop hMap A
      (fun k H hk => (hA k H hk).1) packet (by decide) 0 1 (some (q,2,3)) true p q hBase
      (rate := endpointWidth D.N) (by unfold endpointWidth; positivity) le_rfl
    simp only [quadraticRestorationSlope,chooseSourceValue,dite_eq_left available,dite_eq_left selected]
    change |packetValue D A packet 0 1 (some (q,2,3)) 1 true true| ≤ _
    exact hPay

end SKUpper.Route.MarkedHeat.ThirdNative
