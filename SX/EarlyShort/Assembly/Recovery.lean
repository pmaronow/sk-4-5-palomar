module
public import SX.EarlyShort.Statements.Recovery
public import SX.EarlyShort.Assembly.Band
public import SX.EarlyShort.Assembly.Rank

@[expose] public section

open SKUpper

namespace SKSharp
noncomputable section
open UpperFlank

theorem esGeometryOfLeaves (line : ESLineStatement) (cut : ESRestrictionStatement)
    (retain : ESRetentionStatement) (sub : ESSubmeasureStatement)
    (origin : ESOriginStatement) (schedule : ESScheduleStatement) : ShortGeometryStatement :=
  esGeometryOfPrepared (esPreparedOfParts (esBandOfParts line cut retain) sub origin schedule)

theorem esSelected (geometry : ShortGeometryStatement) (prices : ShortResponseStatement) :
    EarlyShortSelectedStatement :=
  earlyShortSelectedOfPrices prices geometry

theorem esSummable (selected : EarlyShortSelectedStatement) : ESSummableStatement :=
  fun {_} hβ K => earlyShortSummableOfSelected selected hβ K

theorem esHighNear (rows : ESSummableStatement) : ESHighNearStatement :=
  fun {_} hβ K B => early_short_high_near_of_summable_rows hβ K B (rows hβ K B)

end
end SKSharp
