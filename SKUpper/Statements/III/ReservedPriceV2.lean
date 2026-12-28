module
public import SKUpper.Statements.III.ReservedGroupsV2

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

def ReservedPriceV2Statement : Prop :=
  (∀ D : Trial, signedClassIntegral D 3 0 = 0 ∧ signedClassIntegral D 6 0 = 0 ∧
    ∀ a : ℝ, orderedOverflow D 0 a = 0) ∧ ReservedGroupsV2Statement

end SKUpper
