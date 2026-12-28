module
public import SKUpper.Statements.I.FixedTrialCompletion
public import SKUpper.Proofs.RowPotentialAgreement

@[expose] public section
noncomputable section

open MeasureTheory

namespace SKUpper

theorem physicalRow_rootNormalizer_eq_offDiagonal (D : Trial) :
    rootNormalizer (physicalRow D) =
      ∫ g : QuantitativePaper.Couplings D.N,
        Real.exp (D.s * QuantitativePaper.vectorMeasurePotential D.profile.val D.β
          (oldTime D) (g, 0) 0) ∂QuantitativePaper.couplingLaw D.N := by
  simp only [rootNormalizer, rowPotentialAgreement D]
  rfl

theorem fixedTrialOffDiagonalFunctional_eq_uncompletedFunctional (D : Trial) :
    fixedTrialOffDiagonalFunctional D = uncompletedFunctional D := by
  rw [fixedTrialOffDiagonalFunctional, uncompletedFunctional,
    physicalRow_rootNormalizer_eq_offDiagonal]

end SKUpper
