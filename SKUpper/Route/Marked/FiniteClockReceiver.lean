module
public import SKUpper.Route.Marked.NativeObservationIntegrability
public import SKUpper.Route.Marked.FiniteIncidentNativePrice
public import SKUpper.Route.Marked.NativeTraceBalance
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.IncidentSpatial
namespace SKUpper.Route.MarkedHeat
open private row_at_entered_parameter from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def FiniteClockPriceOn (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
    (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
      let M := sourceMesh H.original
      let η := sourceAxis ζ color x
      let R := M.row (twoProbeRow D η) j
      let P := sourceSpinAtomV4 D σ
      let E := roundedTrialV5 D M j
      let A := gridSource D H j
      ∃ G : OriginalTree k, G.level 1 = 1 ∧
        (∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
          meetLevel (M.tree H.original j).level ((M.tree H.original j).labels i) ((M.tree H.original j).labels l)) ∧
        (∀ i < G.depth, Disjoint (range (M.round j)) (Ioo (G.level (i+1)) (G.level i))) ∧
        finiteClockAtomTrace D H G η color σ j x = -(rootNormalizer R * (incidentVariance D / 2 *
          (D.s * rowTestValue D R H.original P + nativeFiveSum E A (clockGraftValue D R P color))))

theorem traceBalance_of_clockPrice (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (clock : FiniteClockPriceOn D)
:
    NativeFiniteTraceBalance D := by
  intro k H hk ζ color σ j x hx
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  let R := M.row (twoProbeRow D η) j
  let A := gridSource D H j
  let P := sourceSpinAtomV4 D σ
  have hη : (η color : ℝ) = x := by
    simp only [η,sourceAxis,Function.update_self,sourceParameter,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  have hrow : incidentOnlyRow D η color x = twoProbeRow D η := by
    conv_lhs => rw [← hη]
    exact row_at_entered_parameter D η color
  obtain ⟨G,top,meets,support,hc⟩ := clock H hk ζ color σ j x hx
  refine ⟨G,top,meets,support,?_⟩
  have hi := finiteIncidentAtomTrace_nativePrice D K tag dom H hk η color σ j x (Ioo_subset_Icc_self hx)
  dsimp only at hi
  rw [hrow] at hi
  have hr : AdmissibleRow R := admissible_rounded _ ((physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η) M j
  have hcl : NativePayIntegrable A (clockGraftValue D R P color) := by
    have hfun := funext (clockGraftValue_eq_observation D R P color (H := H))
    rw [hfun]
    exact nativePayIntegrable_graftMeetObservation D M j H hk R hr A (gridSource_geometry D H j) _
  have sub := nativeFiveDefect_eq_incident_sub_clock D A R hr P color hi.1 hcl
  rw [hi.2,hc,sub]
  ring

theorem normalizedResponse_of_clockPrice
    (clock : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag → FiniteClockPriceOn D)
:
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  normalizedResponse_of_nativeTraceBalance fun D K tag dom =>
    traceBalance_of_clockPrice D K tag dom (clock D K tag dom)

end SKUpper.Route.MarkedHeat
