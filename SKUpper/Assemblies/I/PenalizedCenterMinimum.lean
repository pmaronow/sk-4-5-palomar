module
public import SKUpper.Statements.I.PenalizedAttainmentContactParts
public import QuantitativePaper.VectorMeasureMinimizer

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem penalizedAttainmentCompactCenterMinimum_of_deps :
    PenalizedAttainmentContactRankPenaltyContinuityStatement →
      PenalizedAttainmentContactCompactCenterMinimumStatement := by
  intro hPenalty D C hρ hC
  let : CompactSpace (Profile D.s) :=
    isCompact_iff_compactSpace.mp (QuantitativePaper.isCompact_scalarFloor D.s)
  have hFunctional : Continuous (fun μ : Profile D.s =>
      fieldFunctional D.N D.β D.ρ D.s μ.val) :=
    (QuantitativePaper.continuous_vectorMeasureFunctional D.N D.positiveSize D.β
      (oldTime D) D.s (oldTimeBound D)).comp continuous_subtype_val
  have hObjective : Continuous (centerObjective D C) :=
    hFunctional.add (continuous_const.mul (hPenalty D C hC))
  obtain ⟨μ, _, hmin⟩ := (isCompact_univ : IsCompact (univ : Set (Profile D.s))).exists_isMinOn
    ⟨D.profile, mem_univ _⟩ hObjective.continuousOn
  exact ⟨μ, hρ, hC, fun ν => hmin (mem_univ ν)⟩

end SKUpper
