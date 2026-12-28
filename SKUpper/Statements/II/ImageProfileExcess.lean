module
public import SKUpper.Statements.II.ImageProfileExcessParts

@[expose] public section
noncomputable section

namespace SKUpper

def ImageProfileExcessStatement : Prop :=
  ImageProfileExcessPositionalStatement ∧
  ImageProfileExcessSpeedStatement ∧ ImageProfileExcessTrialBudgetStatement

end SKUpper
