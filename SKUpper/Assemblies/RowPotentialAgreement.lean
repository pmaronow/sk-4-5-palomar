module
public import SKUpper.Native.RowPotentialAgreement
public import QuantitativePaper.VectorOffDiagonalMoment

public section

open FourPapersCommon ProbabilityTheory

namespace SKUpper

theorem interiorCompletion_of_rowPotentialAgreement :
    RowPotentialAgreementStatement → InteriorCompletionStatement := by
  intro hagree D
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  change QuantitativePaper.vectorMeasureFunctional D.N D.profile.val D.β (oldTime D) D.s = _
  rw [QuantitativePaper.vectorMeasureFunctional,
    QuantitativePaper.normalizedCGF_vectorMeasurePotential_diagonal_completion
      D.profile.val D.β (oldTime D) (oldTimeBound D) D.s (0 : QuantitativePaper.Field D.N),
    normalizedCGF_of_ne _ _ D.floorRange.1.ne']
  simp only [cgf, mgf, uncompletedFunctional, rootNormalizer, hagree D]
  simp only [physicalRow, completionShift, cdf, fieldSpeed, mul_pow, Real.sq_sqrt ht]
  unfold oldTime
  ring

end SKUpper
