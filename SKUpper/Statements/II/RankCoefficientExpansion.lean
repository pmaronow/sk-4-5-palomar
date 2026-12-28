module
public import SKUpper.Statements.II.RankCoefficientExpansionParts

@[expose] public section
namespace SKUpper

def RankCoefficientExpansionStatement : Prop :=
  RankCoefficientExpansionForwardHaarPartitionStatement ∧
  RankCoefficientExpansionReverseHaarPartitionStatement ∧
  RankCoefficientExpansionChronologySquaresStatement ∧
  RankCoefficientExpansionJointDepthBoundStatement

end SKUpper
