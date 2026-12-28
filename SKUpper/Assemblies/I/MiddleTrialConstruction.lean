module
public import SKUpper.Statements.I.MiddleTrialConstruction
public import SKUpper.Assemblies.I.HardTrialStep

@[expose] public section
namespace SKUpper

theorem middleTrialCore_of_deps :
    MiddleCenterGeometryStatement →
    PenalizedAttainmentContactStatement →
    SameTimeComparisonStatement →
    MiddleTrialFreeLawDensityStatement →
    ObjectiveSecantStatement →
    MiddleTrialCoreStatement := by
  intro geometry attainment sameTime density secant
  refine ⟨geometry, ?_, ?_⟩
  · intro O K hβ hwindow hOrd
    have htime : 0 < O.ρ :=
      hwindow.1.2.1.trans_le (hwindow.1.2.2.1.le.trans
        (hwindow.1.2.2.2.1.le.trans hwindow.2.2.1))
    exact attainment.1 O (middleCenter O) htime (geometry O K hβ hwindow hOrd).1
  · intro D K μ hβ hwindow hOrd htrial
    let O := atProfile D μ
    have hradius := (geometry O K hβ hwindow hOrd).2.1
    have hbudget := sameTime D μ (middleCenter O) (rampWeight D.N) hOrd htrial hradius
    exact ⟨hbudget, density D K μ hβ hwindow hOrd htrial,
      secant D _ htrial.1 (objectiveAllowance_of_fixedCenterBudget htrial.1 hradius.1 hbudget)⟩

theorem middleTrialConstruction_of_deps :
    MiddleTrialCoreStatement → MiddleTrialDefectBudgetStatement →
    MiddleNodeAllowanceStatement → MiddleTrialConstructionStatement :=
  fun core budget allowance => ⟨core, budget, allowance⟩

end SKUpper
