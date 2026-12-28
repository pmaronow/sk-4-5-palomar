module
public import SKUpper.Route.Marked.FiniteClockNativeContacts
public import SKUpper.Route.Marked.FiniteClockReceiver
public import SKUpper.Route.Marked.ClockSupportingRefinement
public import SKUpper.Route.Marked.ClockContractedNativeAtom
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy
open SKUpper.Marked SKUpper.Marked.ClockRetained SKUpper.Marked.FiveScore
namespace SKUpper.Route.MarkedHeat
open private clockRow_at_base from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def clockSupportingIntegral (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (j : ℕ) (P : SourceTest D k) (color : Fin 2) : ℝ :=
  let G := (sourceClockRefinement H.original j).refine H.original
  let V := finiteClockSiteFeature (probeSite D color)
  let Q := fun p => incidentVariance D * extendedMean D (G.level p)
  ∫ z : RawSample ((D.N-1)+2) G.tree, P (fun i => observationLeafSpin G.tree (G.labels i) z.2) *
      clockNativeRecordCofactor R G.level G.tree V Q z ∂rawLaw R G.level G.tree

def SupportingClockContactTransportOn (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k), 0 < k → ∀ (η : SourceParameters) (color : Fin 2)
    (σ : Fin k → SourceSpin D) (j : ℕ),
      let M := sourceMesh H.original
      let R := M.row (twoProbeRow D η) j
      let E := roundedTrialV5 D M j
      let P := sourceSpinAtomV4 D σ
      clockSupportingIntegral D R H j P color = incidentVariance D *
        (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color)

theorem finiteClockPrice_of_supportingTransport (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (transport : SupportingClockContactTransportOn D) : FiniteClockPriceOn D := by
  intro k H hk ζ color σ j x hx
  let C := sourceClockRefinement H.original j
  let G := C.refine H.original
  let M := sourceMesh H.original
  let E := roundedTrialV5 D M j
  let η := sourceAxis ζ color x
  let P := sourceSpinAtomV4 D σ
  let R := M.row (twoProbeRow D η) j
  obtain ⟨ht,hm,hs⟩ := sourceClockRefinement_support H.original j
  refine ⟨G,ht,hm,hs,?_⟩
  have hη : (η color : ℝ) = x := by
    simp only [η,sourceAxis,Function.update_self,sourceParameter,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  have hrow : compensatingOnlyRow D η color x = twoProbeRow D η := by
    conv_lhs => rw [← hη]
    exact clockRow_at_base D η color
  have hr : AdmissibleRow R := admissible_rounded _ ((physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η) M j
  have hc := finiteContractedClockAtom_eq_native D K tag dom H G η color σ j hs (Ioo_subset_Icc_self hx)
  dsimp only at hc
  rw [hrow] at hc
  change finiteContractedClockAtom D H G η color σ j x =
    -((1/2:ℝ) * (rootNormalizer R * clockSupportingIntegral D R H j P color)) at hc
  have ht := transport H hk η color σ j
  change clockSupportingIntegral D R H j P color =
    incidentVariance D * (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color) at ht
  have hp := (clockNativeContactIntegral_eq_nativeFive D H hk j R hr P color (gridSource D H j) (gridSource_geometry D H j)).2
  have hg : G.level 1 = 1 := (sourceClockRefinement_support H.original j).1
  rw [finiteClockAtomTrace_eq_contracted D K tag dom H G η color σ j hg hx,hc,ht,hp]
  ring

theorem normalizedResponse_of_supportingClockTransport
    (transport : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → SupportingClockContactTransportOn D) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  normalizedResponse_of_clockPrice fun D K tag dom =>
    finiteClockPrice_of_supportingTransport D K tag dom (transport D K tag dom)

end SKUpper.Route.MarkedHeat
