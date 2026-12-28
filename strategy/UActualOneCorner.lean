module
public import UActualMixedOrders
public import UActualPolarizedJets
public import UActualBinding
import all SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper SKUpper.Marked SKUpper.Route
open scoped Classical BigOperators

namespace SKSharp
noncomputable section

open private spinRead spinRead_congr from SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
open private forkBase_relabel forkIntegral_relabel ForkSummandRelabel
  ForkSummandRelabel.pair ForkSummandRelabel.pairMeet_eq
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem actualZeroProbeBlock_relabel {D : Trial}
    (clock : VarianceClockGeometry D) {H H' : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand H') (e : ForkSummandRelabel X Y)
    (B : Finset (Fin 3)) :
    zeroProbePairBlock D X.history.original 0 (X.pair 0 1) B =
      zeroProbePairBlock D Y.history.original 0 (Y.pair 0 1) B := by
  let ζ := sourceFace 0 0
  let f (σ : Fin X.arity → SourceSpin D) :=
    probePairTest (X.pair 0 1) B (fun a => σ a (probeSite D 0))
  let g (σ : Fin Y.arity → SourceSpin D) :=
    probePairTest (Y.pair 0 1) B (fun a => σ a (probeSite D 0))
  change spinRead (twoProbeRow D ζ) X.history.original f =
    spinRead (twoProbeRow D ζ) Y.history.original g
  refine spinRead_congr (twoProbeRow D ζ) ((rows_of_clockGeometry D clock).1 ζ)
    (Nat.zero_lt_of_lt (X.original 0).isLt) _ _ e.spin e.meets f g ?_
  intro σ
  unfold f g probePairTest
  apply Finset.prod_congr rfl
  intro b _
  have h₁ := congrArg Prod.fst (e.pair b)
  have h₂ := congrArg Prod.snd (e.pair b)
  dsimp only [Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁,h₂]

private theorem actualRestAtZero_relabel {D : Trial}
    (clock : VarianceClockGeometry D) {H H' : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand H') (e : ForkSummandRelabel X Y) :
    oneOriginalZeroSourceRest D X = oneOriginalZeroSourceRest D Y := by
  let ζ := sourceFace 0 0
  change spinRead (twoProbeRow D ζ) X.history.original (appendRestMoment X false) =
    spinRead (twoProbeRow D ζ) Y.history.original (appendRestMoment Y false)
  refine spinRead_congr (twoProbeRow D ζ) ((rows_of_clockGeometry D clock).1 ζ)
    (Nat.zero_lt_of_lt (X.original 0).isLt) _ _ e.spin e.meets _ _ ?_
  intro σ
  have h₁ := congrArg Prod.fst e.first
  have h₂ := congrArg Prod.snd e.first
  have h₃ := congrArg Prod.fst e.second
  have h₄ := congrArg Prod.snd e.second
  have meet₁ := e.pairMeet_eq e.first
  have meet₂ := e.pairMeet_eq e.second
  change restoredDefect D false (pairMeet X.history.original X.first)
      (σ (e.spin X.first.1)) (σ (e.spin X.first.2)) *
    restoredDefect D false (pairMeet X.history.original X.second)
      (σ (e.spin X.second.1)) (σ (e.spin X.second.2)) =
    restoredDefect D false (pairMeet Y.history.original Y.first) (σ Y.first.1) (σ Y.first.2) *
    restoredDefect D false (pairMeet Y.history.original Y.second) (σ Y.second.1) (σ Y.second.2)
  change e.spin X.first.1 = Y.first.1 at h₁
  change e.spin X.first.2 = Y.first.2 at h₂
  change e.spin X.second.1 = Y.second.1 at h₃
  change e.spin X.second.2 = Y.second.2 at h₄
  rw [meet₁,meet₂,h₁,h₂,h₃,h₄]

private theorem actualScalarAtZero_relabel {D : Trial}
    (clock : VarianceClockGeometry D) {H H' : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand H') (e : ForkSummandRelabel X Y) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  rw [← actualZeroProbeCumulant_eq_scalar clock X 0 0 1, ← actualZeroProbeCumulant_eq_scalar clock Y 0 0 1]
  simp only [zeroProbeCumulant, actualZeroProbeBlock_relabel clock X Y e]

theorem actualOneOriginalZeroSource_representative {D : Trial}
    (clock : VarianceClockGeometry D) {p : Level} (hp : p ∈ physicalInterior)
    (A B : singleForkAppendsChoice D p) :
    connectedQuadraticWith D false A.val 0 1 (oneOriginalZeroSourceRest D) =
      connectedQuadraticWith D false B.val 0 1 (oneOriginalZeroSourceRest D) := by
  have terminal := Marked.compensatedSourcePrunedRecordV3.2.1
  obtain ⟨R,names,marks⟩ := forkBase_relabel terminal hp.1 hp.2 A B
  unfold connectedQuadraticWith
  apply congrArg (sourcePrefactor D false * ·)
  apply forkIntegral_relabel A.val B.val terminal R names marks
    (A.property.2.2.trans B.property.2.2.symm)
    (fun X => scalarSourceCumulant D X 0 1 * oneOriginalZeroSourceRest D X)
    (fun Y => scalarSourceCumulant D Y 0 1 * oneOriginalZeroSourceRest D Y)
  intro X Y e
  rw [actualScalarAtZero_relabel clock X Y e, actualRestAtZero_relabel clock X Y e]

theorem actualOneOriginalConnectedQuadraticCorner {D : Trial} (clock : VarianceClockGeometry D)
    (raw : ActualSourceAxisDerivativeOn D) {p q : Level} (hp : prescribedOriginal D p) :
    activeRowPrefactor D .oneOriginal *
      (iteratedDerivWithin 2 (activePureRow D .oneOriginal p q) (Icc 0 1) 0 / 2 -
        derivWithin (activeMixedRow D .oneOriginal p q) (Icc 0 1) 0) =
      activeQuadratic D .oneOriginal p q 0 := by
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  have hne : Nonempty (singleForkAppendsChoice D p) :=
    ⟨singleForkRealizedAppendsV4 p A hA⟩
  let C := Classical.choice hne
  let B : singleForkAppendsChoice D p := ⟨oneOriginalSourceAppends A hA C.val.base,C.property⟩
  have h := actualCornerOneOriginalJet clock (actualRepeatedJet D clock raw) hA (q := q) C
  rw [h,actualSelectedOneOriginal_rawJets_eq_connected clock raw A hA C.val.base]
  unfold activeQuadratic
  rw [dite_eq_left hne]
  exact actualOneOriginalZeroSource_representative clock hp.1 B C

end
end SKSharp
