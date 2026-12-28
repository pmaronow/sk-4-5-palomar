module
public import SKUpper.Route.Marked.ThirdNativeQuadraticLastOverlay
public import SKUpper.Route.Marked.ThirdNativeScalarCut

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem restoredScalarBounds_of_sourceDomain {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (dom : sourceTestDomain D K trial) : RestoredScalarBoundsOn D := by
  intro k H B color
  let law := scalarCutDomain dom
  apply le_min
  · rw [restoredScalarPair_eq_colorMoment dom]
    exact law.pairs_unit B.after.original [(B.first,B.second)]
  · exact restoredScalarPair_abs_le_cut_of_cut dom law.pairs_cut B color

end SKUpper.Route.MarkedHeat.ThirdNative
