module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Marked.RankedRealization

@[expose] public section
namespace SKUpper.Marked

theorem realizationV2_of_sourceAttachments (source : CompensatedSourceOldAndFreshAttachmentsStatement) :
    SourceRealizationStatement := by
  intro D K tag hβ hN trial k H hk
  obtain ⟨choices,realized⟩ := source.2 D K tag ⟨hβ,hN,trial⟩
  exact ⟨choices k H,realized k H hk⟩

theorem chosenRankSectionsV2_of_realization (realize : SourceRealizationStatement) :
    ChosenRankSectionsStatement := by
  intro D K tag domain k H hk
  obtain ⟨A, geometry, integrable⟩ := realize D K tag domain.1 domain.2.1 domain.2.2 k H hk
  refine ⟨A,geometry,fun ζ color P => ?_⟩
  obtain ⟨oldFresh,separate,same,strictFuture,independent⟩ := integrable ζ color P
  exact ⟨fun i => (oldFresh i).aestronglyMeasurable, separate.aestronglyMeasurable,
    same.aestronglyMeasurable, strictFuture.aestronglyMeasurable, independent.aestronglyMeasurable⟩

end SKUpper.Marked
