module

public import SKPortable.Conditional
public import SKPortable.ConditionalFubini
public import SKPortable.Martingales
public import SKPortable.Quantiles
public import SKPortable.RankAverages
public import SKPortable.SignedRectangles
public import SKPortable.Variation

@[expose] public section

namespace SKUpper

universe u v w

def PortableIIProductProjectionSectionsStatement : Prop :=
  SKPortable.ProductProjectionSectionsStatement.{u,v}

def PortableIIRightMeshEvaluationStatement : Prop :=
  SKPortable.RightMeshEvaluationStatement.{u,v,w}

def PortableIIConditionalEnergyIncrementStatement : Prop :=
  SKPortable.ConditionalEnergyIncrementStatement.{u,w}

def PortableIIConditionalExponentialMomentStatement : Prop :=
  SKPortable.ConditionalExponentialMomentStatement.{u}

def PortableIIConditionalPredictionTailStatement : Prop :=
  SKPortable.ConditionalPredictionTailStatement.{u}

def PortableIIRankWindowLawStatement : Prop :=
  SKPortable.RankWindowLawStatement

def PortableIIOrderedRankWindowSupportStatement : Prop :=
  SKPortable.OrderedRankWindowSupportStatement

def PortableIIRankChildContrastStatement : Prop :=
  SKPortable.RankChildContrastStatement

def PortableIIRankContrastVariationSumStatement : Prop :=
  SKPortable.RankContrastVariationSumStatement

def PortableIIRankAverageApproximationStatement : Prop :=
  SKPortable.RankAverageApproximationStatement

def PortableIIConditionalFubiniStatement : Prop :=
  SKPortable.ConditionalFubiniStatement.{u,v}

def PortableIISelectedDensityVariationSumStatement : Prop :=
  SKPortable.SelectedDensityVariationSumStatement

def PortableIIRankFiberL2ContractionStatement : Prop :=
  SKPortable.RankFiberL2ContractionStatement.{u,v}

def PortableIIConditionalProductVariationStatement : Prop :=
  SKPortable.ConditionalProductVariationStatement

def PortableIIDiagonalVariationMarginalsStatement : Prop :=
  SKPortable.DiagonalVariationMarginalsStatement

def PortableIIReverseSelectorProductVariationStatement : Prop :=
  SKPortable.ReverseSelectorProductVariationStatement

end SKUpper
