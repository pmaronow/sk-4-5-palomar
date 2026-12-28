module
public import SKUpper.Statements.I.HardTrialConstruction

@[expose] public section
noncomputable section
namespace SKUpper

theorem hardTrialConstruction_of_deps :
    HardTrialCenterGeometryStatement →
    PenalizedAttainmentContactStatement →
    SameTimeComparisonStatement →
    HardTrialConstantParentMomentStatement →
    HardTrialConstructionStatement := by
  intro geometry attainment sameTime moments
  refine ⟨geometry, ?_, ?_⟩
  · intro O K hβ hwindow hOrd
    have htime : 0 < O.ρ := hwindow.1.2.1.trans_le (hwindow.1.2.2.1.le.trans hwindow.2.2.1)
    obtain ⟨μ, hμ⟩ := attainment.1 O (hardCenter O) htime (geometry O K hβ hwindow hOrd).1
    have hself (p : Profile O.s) : atProfile (atProfile O p) O.profile = O := by cases O; rfl
    refine ⟨μ, hwindow.2.1, ?_, ?_⟩
    · simpa only [hself] using hOrd
    · simpa only [hself] using hμ
  · intro D K μ hβ hwindow htrial
    let O := atProfile D μ
    have hgeo := geometry O K hβ hwindow htrial.2.1
    have hbudget := sameTime D μ (hardCenter O) (hardRadius D.N D.ρ) htrial.2.1 htrial.2.2 hgeo.2.1
    exact ⟨hbudget, moments D K μ hβ hwindow htrial hbudget⟩

end SKUpper
