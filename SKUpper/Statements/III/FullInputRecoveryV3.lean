module
public import SKUpper.Statements.III.FullInputRecoveryV3Parts

@[expose] public section
namespace SKUpper

def FullInputRecoveryV3Statement : Prop :=
  FullInputRecoveryFullMeanBinsV3Statement ∧
  FullInputRecoveryOrderedPairTraceV3Statement ∧
  FullInputRecoveryMissedRankTailV3Statement

end SKUpper
