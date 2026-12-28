module
public import SKUpper.Route.Marked.NativeFiveIntegration
public import SKUpper.Route.Marked.ClosedAxisHeat
public import SKUpper.MarkedAdapters.ActualMarkedHeatV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.SourceConstruction Set
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private chooseSource chooseSource_geometry from SKUpper.W.K_marked_chosen_source_charts_edd85edd7cd6.Main

namespace SKUpper.Route.MarkedHeat

public def gridSource (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ) :
    AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H :=
  chooseSource _ k H

public theorem gridSource_geometry (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ) :
    CanonicalAppendGeometry (gridSource D H j) := chooseSource_geometry _ k H

@[expose] public def NativeInteriorAtomHeat (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
    (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
      let M := sourceMesh H.original
      let R := M.row (twoProbeRow D (sourceAxis ζ color x)) j
      let P := sourceSpinAtomV4 D σ
      let physical := nativeFiveSum (roundedTrialV5 D M j) (gridSource D H j) (fun B =>
        graftMeetObservation D R B B.after.original (defectObservation D P color))
      HasDerivAt (profileMoment D H ζ color P j) (rootNormalizer R * (incidentVariance D/2 * physical)) x

public theorem interiorAtomHeatOn_of_native (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (ha : RealizedSourceChoices D A)
    (h : NativeInteriorAtomHeat D) : InteriorAtomHeatOn D A := by
  intro k H hk ζ color σ j x hx
  let η := sourceAxis ζ color x
  let M := sourceMesh H.original
  let P := sourceSpinAtomV4 D σ
  have hr := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 η
  have hi := roundedWithinEvaluation_eq_nativeFive D H hk j η color P (A k H) (ha k H hk).1
    (gridSource D H j) (gridSource_geometry D H j) (admissible_rounded _ hr M j)
  change HasDerivAt (profileMoment D H ζ color P j)
    (rootNormalizer (M.row (twoProbeRow D η) j) * (incidentVariance D/2 *
      roundedWithinEvaluation D (A k H) η color P M j)) x
  rw [hi]
  exact h H hk ζ color σ j x hx

public theorem normalizedResponse_of_nativeInterior
    (native : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → NativeInteriorAtomHeat D) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement := by
  apply normalizedResponse_of_oneSourceAtoms
  intro D K tag dom
  obtain ⟨A,ha,_⟩ := realizedRankFamilyV4 D K tag dom
  exact ⟨A,ha,atomRemainderOn_of_interior D K tag dom A ha
    (interiorAtomHeatOn_of_native D K tag dom A ha (native D K tag dom))⟩

end SKUpper.Route.MarkedHeat
