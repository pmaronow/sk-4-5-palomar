module

public import SKPortable.Clipping
public import SKPortable.ConditionalFubini
public import SKPortable.Martingales
public import SKPortable.OwnedIntervals
public import SKPortable.RankAverages
public import SKPortable.SignedRectangles

@[expose] public section

namespace SKUpper.III.Portable

universe u v w

def AnchoredClipErrorStatement : Prop :=
  SKPortable.AnchoredClipErrorStatement

def AnchoredClipLipschitzStatement : Prop :=
  SKPortable.AnchoredClipLipschitzStatement

def ClipRecoveryStatement : Prop :=
  SKPortable.ClipRecoveryStatement

def WeightedClipDifferenceStatement : Prop :=
  SKPortable.WeightedClipDifferenceStatement

def ConditionalFubiniStatement : Prop :=
  SKPortable.ConditionalFubiniStatement.{u, v}

def RankFiberL2ContractionStatement : Prop :=
  SKPortable.RankFiberL2ContractionStatement.{u, v}

def ConditionalEnergyIncrementStatement : Prop :=
  SKPortable.ConditionalEnergyIncrementStatement.{u, w}

def FinePieceIntervalBoundsStatement : Prop :=
  SKPortable.FinePieceIntervalBoundsStatement

def FirstCoordinateThresholdStatement : Prop :=
  SKPortable.FirstCoordinateThresholdStatement

def OwnedCoordinateBinsStatement : Prop :=
  SKPortable.OwnedCoordinateBinsStatement

def OwnedOverlayStatement : Prop :=
  SKPortable.OwnedOverlayStatement

def OwnedPhysicalGridStatement : Prop :=
  SKPortable.OwnedPhysicalGridStatement

def RankContrastVariationSumStatement : Prop :=
  SKPortable.RankContrastVariationSumStatement

def CommonPreimageDiagonalIntegralStatement : Prop :=
  SKPortable.CommonPreimageDiagonalIntegralStatement

def DiagonalVariationMarginalsStatement : Prop :=
  SKPortable.DiagonalVariationMarginalsStatement

def ReverseSelectorProductVariationStatement : Prop :=
  SKPortable.ReverseSelectorProductVariationStatement

def SelectedDensityVariationSumStatement : Prop :=
  SKPortable.SelectedDensityVariationSumStatement

def WeightedRectangleFactorStatement : Prop :=
  SKPortable.WeightedRectangleFactorStatement

end SKUpper.III.Portable
