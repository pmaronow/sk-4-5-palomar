module
public import SKUpper.Assemblies.III.RouteTaylorPolarizedJets
public import SKUpper.Route.Marked.SourceHeatHandoff
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Assemblies.III.RouteTaylorPolarizedRows
import all SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace SKUpper.Route

open private spinRead spinRead_congr from SKUpper.W.K_III_7_3_raw_exterior_chart_V4_0f7fdcd1ede7.Main
open private forkBase_relabel forkIntegral_relabel ForkSummandRelabel
  ForkSummandRelabel.pair ForkSummandRelabel.pairMeet_eq
  from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
open private admissibleSource from SKUpper.Assemblies.III.RouteTaylorPolarizedRows

private theorem zeroProbeBlock_relabel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {H H' : HistoryTree 2}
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
  refine spinRead_congr (twoProbeRow D ζ) (admissibleSource domain ζ)
    (Nat.zero_lt_of_lt (X.original 0).isLt) _ _ e.spin e.meets f g ?_
  intro σ
  unfold f g probePairTest
  apply Finset.prod_congr rfl
  intro b _
  have h₁ := congrArg Prod.fst (e.pair b)
  have h₂ := congrArg Prod.snd (e.pair b)
  dsimp only [Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁,h₂]

private theorem restAtZero_relabel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {H H' : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand H') (e : ForkSummandRelabel X Y) :
    oneOriginalZeroSourceRest D X = oneOriginalZeroSourceRest D Y := by
  let ζ := sourceFace 0 0
  change spinRead (twoProbeRow D ζ) X.history.original (appendRestMoment X false) =
    spinRead (twoProbeRow D ζ) Y.history.original (appendRestMoment Y false)
  refine spinRead_congr (twoProbeRow D ζ) (admissibleSource domain ζ)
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

private theorem scalarAtZero_relabel {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {H H' : HistoryTree 2}
    (X : ConnectedSummand H) (Y : ConnectedSummand H') (e : ForkSummandRelabel X Y) :
    scalarSourceCumulant D X 0 1 = scalarSourceCumulant D Y 0 1 := by
  rw [← zeroProbeCumulant_eq_scalar domain X 0 0 1, ← zeroProbeCumulant_eq_scalar domain Y 0 0 1]
  simp only [zeroProbeCumulant, zeroProbeBlock_relabel domain X Y e]

theorem oneOriginalConnectedZeroSource_representative {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {p : Level} (hp : p ∈ physicalInterior)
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
  rw [scalarAtZero_relabel domain X Y e, restAtZero_relabel domain X Y e]

def ActiveOneOriginalPolarizedReadoutV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ p : Level, prescribedOriginal D p →
      ∀ (A : SourceChoices D), RealizedSourceChoices D A →
        ∀ h : Nonempty (singleForkAppendsChoice D p),
          let C := (Classical.choice h).val
          let J := activeRowRawJet A 0 0 (singleProbeFactorsV3 D C.base) (singleProbeSubtractedV3 D C.base)
          (J [0, 0] - J [0, 1] - J [1, 0]) / 2 =
            connectedQuadraticWith D false C 0 1 (fun X =>
              originalTestValue D (sourceFace 0 0) X.history.original (appendRestMoment X false))

theorem oneOriginalPolarizedReadoutV3_of_jets (jets : CompensatedSourceRepeatedSourceJetStatement) :
    ActiveOneOriginalPolarizedReadoutV3Statement := by
  intro D K trial domain p hp A hA h
  let C := Classical.choice h
  let B : singleForkAppendsChoice D p := ⟨oneOriginalSourceAppends A hA C.val.base,C.property⟩
  exact (selectedOneOriginal_rawJets_eq_connected jets domain A hA C.val.base).trans
    (oneOriginalConnectedZeroSource_representative domain hp.1 B C)

theorem oneOriginalPolarizedReadoutV3 : ActiveOneOriginalPolarizedReadoutV3Statement :=
  oneOriginalPolarizedReadoutV3_of_jets MarkedHeat.repeatedSourceJet

def ActiveProtectedPolarizedReadoutV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (p q : Level), orderedOriginals D p q →
      ∀ (A : SourceChoices D), RealizedSourceChoices D A →
        ∀ h : Nonempty (protectedAppendsChoice D p q),
          let C := (Classical.choice h).val
          let J := activeRowRawJet A 0 0 (protectedProbeFactorsV3 D C.base q)
            (protectedProbeSubtractedV3 D C.base q)
          activeRowPrefactor D .protectedPair * ((J [0, 0] - J [0, 1] - J [1, 0]) / 2) =
            connectedQuadraticWith D true C 0 1 (fun X =>
              restCovarianceAt X.history
                (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
                (appendRestMoment X false) 0)

theorem activeConnectedPolarizedReadoutV3_of_protected
    (protectedReadout : ActiveProtectedPolarizedReadoutV3Statement) :
    ActiveConnectedPolarizedReadoutV3Statement := by
  intro D K trial domain tag p q originals A hA
  cases tag with
  | oneOriginal => exact oneOriginalPolarizedReadoutV3 D K trial domain p originals A hA
  | protectedPair => exact protectedReadout D K trial domain p q originals A hA

theorem activeConnectedQuadraticCornerV3_fromProtectedPolarized
    (protectedReadout : ActiveProtectedPolarizedReadoutV3Statement) :
    ActiveConnectedQuadraticCornerStatement :=
  activeConnectedQuadraticCornerV3_of_polarized_readout MarkedHeat.oldAndFreshAttachments
    MarkedHeat.repeatedSourceJet Marked.rawNormalizationV4
    (activeConnectedPolarizedReadoutV3_of_protected protectedReadout)

end SKUpper.Route
