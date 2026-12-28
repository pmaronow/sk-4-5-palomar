module
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
public import SKUpper.Assemblies.III.CompensatedSourceV2
public import SKUpper.Assemblies.III.OriginalMarginal
import SKUpper.Assemblies.III.OldObservationLaw
import SKUpper.Joint.ContractedMeets
import SKUpper.Joint.MarkedAddresses
import SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2
import SKUpper.MarkedAdapters.RowLawsV3
import SKUpper.W.K_S_OldObservationLawStatement_1_31ef99cb1e0c.Main
import SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main

public section
noncomputable section
open MeasureTheory QuantitativePaper FourPapersCommon

namespace SKUpper.Marked

theorem oldObservationLawV3 : OldObservationLawStatement :=
  oldObservationLaw_of_deps subdivideObservedPath_of_deps pruneJointObservedRecordV3

theorem rawSpinLaw_eq_of_sameMeetsV3 {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G H : OriginalTree k)
    (hMeet : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) = meetLevel H.level (H.labels i) (H.labels j)) :
    (rawLaw R G.level G.tree).map
        (fun z i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2) =
      (rawLaw R H.level H.tree).map
        (fun z i => spinAt (E := VectorBrownianSample m) (H.labels i) z.2) := by
  let path : Fin 0 → Fin k := Fin.elim0
  let mark : Fin 0 → Level := Fin.elim0
  let project := fun z : ObservedTreeSample m k 0 => z.2.1
  have hProject : Measurable project := measurable_fst.comp measurable_snd
  have hProjectLaw (T : OriginalTree k) : (observedTreeLaw R T path mark).map project =
      (rawLaw R T.level T.tree).map
        (fun z i => spinAt (E := VectorBrownianSample m) (T.labels i) z.2) := by
    unfold observedTreeLaw
    have hRead : Measurable (fun z : RawSample m T.tree => (z.1,
        (fun i => spinAt (E := VectorBrownianSample m) (T.labels i) z.2),
        (fun j => fieldAlong R T.level T.tree (T.labels (path j)) 0 z.2 (mark j)))) := by
      refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
        (Measurable.of_eval fun j => j.elim0))
      exact (measurable_observationLeafSpin _ _).comp measurable_snd
    rw [Measure.map_map hProject hRead]
    rfl
  rw [← hProjectLaw G, ← hProjectLaw H, observedRecordSubdivisionV3 m k 0 R hR G H hMeet path mark]

theorem matchLabelledAncestorLevelsV3 : MatchLabelledAncestorLevelsStatement := by
  intro m k R hR _ G H hMeet
  exact rawSpinLaw_eq_of_sameMeetsV3 R hR G H hMeet

theorem compensatedSourcePrunedRecordV3 : CompensatedSourcePrunedRecordLawStatement :=
  compensatedSourcePrunedRecord_of_deps (skeletonExistence_of_deps prescribedHistoryExistenceV2)
    sameOriginalTerminal_of_contraction rowPathCompositionV3
    (originalMarginal_of_deps pruneToLabelSpan_of_deps matchLabelledAncestorLevelsV3)
    oldObservationLawV3 (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction)

end SKUpper.Marked
