module
public import SKPortable.Quantiles
public import SKPortable.RankSlices
public import SKPortable.Scales

@[expose] public section
namespace SKUpper.III.Portable

def QuantileMeasurabilityStatement : Prop :=
  SKPortable.QuantileMeasurabilityStatement

def QuantilePushforwardStatement : Prop :=
  SKPortable.QuantilePushforwardStatement

def RankWindowLawStatement : Prop :=
  SKPortable.RankWindowLawStatement

def DyadicRankPartitionStatement : Prop :=
  SKPortable.DyadicRankPartitionStatement

def RectangleMassMarginalsStatement : Prop :=
  SKPortable.RectangleMassMarginalsStatement

def RectangleParityScheduleStatement : Prop :=
  SKPortable.RectangleParityScheduleStatement

def RectangleStrictOrderStatement : Prop :=
  SKPortable.RectangleStrictOrderStatement

def RectangleTruncationStatement : Prop :=
  SKPortable.RectangleTruncationStatement

def ExteriorPrecisionStatement : Prop :=
  SKPortable.ExteriorPrecisionStatement

end SKUpper.III.Portable
