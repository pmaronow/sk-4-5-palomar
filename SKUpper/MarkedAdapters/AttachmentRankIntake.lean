module
public import SKUpper.MarkedAdapters.AttachmentRealizationV2
public import SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
public import SKUpper.W.K_III_1_5_a2dec2ffd4a6.Main

@[expose] public section

namespace SKUpper.Marked

theorem sourceRealizationV2 : SourceRealizationStatement :=
  realizationV2_of_sourceAttachments compensatedSourceOldAndFreshAttachments_of_deps

theorem chosenRankSectionsV2 : ChosenRankSectionsStatement :=
  chosenRankSectionsV2_of_realization sourceRealizationV2

theorem labelledRowLikelihoodV4 : CompensatedSourceLabelledRowLikelihoodStatement :=
  compensatedSourceLabelledRowLikelihood_of_deps

end SKUpper.Marked
