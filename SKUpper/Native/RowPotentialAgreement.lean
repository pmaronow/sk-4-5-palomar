module
public import SKUpper.Native.RowDictionary

@[expose] public section

namespace SKUpper

def RowPotentialAgreementStatement : Prop :=
  ∀ (D : Trial) (g : QuantitativePaper.Couplings D.N),
    rowPotential (physicalRow D) g 0 0 =
      QuantitativePaper.vectorMeasurePotential D.profile.val D.β (oldTime D) (g, 0) 0

end SKUpper
