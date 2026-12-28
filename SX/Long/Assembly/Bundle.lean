module
public import SX.Long.Assembly.Transfer

@[expose] public section
namespace SKSharp.Long

theorem path_bundle
    (hP01 : BudgetStatement)
    (hP02 : DensityStatement)
    (hP03 : GradientStatement)
    (hP04 : TraceBoundStatement)
    (hP05 : TestBoundsStatement)
    (hP06 : MismatchStatement)
    (hP07 : LongitudinalStatement)
    (hP08 : CenteringStatement)
    (hP09 : FiltrationStatement)
    (hP10 : SectionsStatement)
    (hP11 : MasksStatement)
    (hP12 : TerminalStatement)
    (hP13 : DualityStatement)
    (hP14 : ChronologyStatement)
    (hP15 : PrecisionStatement)
    (hF01 : FreshAxisStatement)
    (hF02 : PhysicalScoreSquaresStatement)
    (hF03 : ResidualSquaresStatement)
    (hF04 : PrefixSquaresStatement)
    (hF05 : RankStatement)
    (hF06 : RankSquaresStatement)
    (hF07 : VersionPriceStatement)
    (hF08 : SignsStatement)
    (hF09 : ClampStatement)
    (hF10 : VerticalStatement)
    (hF11 : RankIdentityStatement)
    (hF12 : StaircaseStatement)
    (hF13 : UnclampStatement) : PathLeavesStatement :=
  ⟨hP01, ⟨hP02,hP03,hP04,hP05,hP06,hP07,hP08⟩, ⟨hP09,hP10,hP11,hP12,hP13,hP14,hP15⟩,
    hF01,hF02,hF03,hF04,hF05,hF06,hF07,hF08,hF09,hF10,hF11,hF12,hF13⟩

theorem exterior_bundle
    (hQ01 : Exterior.SupportStatement)
    (hQ02 : Exterior.ScalesStatement)
    (hQ03 : Exterior.ThermalStatement)
    (hQ04 : Exterior.ScoreStatement)
    (hQ05 : Exterior.CapsStatement)
    (hQ06 : Exterior.RouteSplitStatement)
    (hQ07 : Exterior.ErrorBoundStatement)
    (hQ08 : Exterior.LossBoundStatement)
    (hQ09 : Exterior.ClassesStatement)
    (hQ10 : Exterior.PriorStatement)
    (hQ11 : Exterior.IdleStatement)
    (hQ12 : Exterior.LaterStatement)
    (hQ13 : Exterior.MixedStatement)
    (hQ14 : Exterior.SeparateStatement)
    (hQ15 : Exterior.RepeatedStatement)
    (hQ16 : Exterior.PrescribedGainStatement)
    (hQ17 : Exterior.PrescribedChargeStatement)
    (hQ18 : Exterior.TraceTwigStatement)
    (hQ19 : Exterior.ScalarTwigStatement)
    (hQ20 : Exterior.TwigPhysicalStatement)
    (hQ21 : Exterior.TwigIncrementStatement)
    (hQ22 : Exterior.TwigDisconnectedStatement)
    (hQ23 : Exterior.TwigFreezeStatement)
    (hQ24 : Exterior.TwigSplitStatement)
    (hQ25 : Exterior.TwigFieldStatement)
    (hQ26 : Exterior.TwigAverageStatement)
    (hQ27 : Exterior.TwigIntegralStatement)
    (hQ28 : Exterior.TwigPayStatement)
    (hQ29 : Exterior.LocateTwigStatement)
    (hQ30 : Exterior.PanelsStatement)
    (hQ31 : Exterior.StampsStatement)
    (hQ32 : Exterior.ExtendStatement)
    (hQ33 : Exterior.LimitStatement)
    (hQ34 : Exterior.ChartStatement)
    (hQ35 : Exterior.PoolEstimateStatement) : ExteriorPartsStatement :=
  ⟨⟨hQ01,hQ02,hQ03,hQ04,hQ05⟩,
    ⟨hQ06,hQ07,hQ08,hQ09,hQ10,hQ11,hQ12,hQ13,hQ14,hQ15,hQ16,hQ17⟩,
    ⟨hQ18,hQ19,hQ20,hQ21,hQ22,hQ23,hQ24,hQ25,hQ26,hQ27,hQ28⟩,
    hQ29,hQ30,hQ31,hQ32,hQ33,hQ34,hQ35⟩

theorem spine_bundle
    (hS01 : Spine.LawStatement)
    (hS02 : Spine.NamedStatement)
    (hS03 : Spine.TraceStatement)
    (hS04 : Spine.CorrectionStatement)
    (hS05 : Spine.CarrierStatement)
    (hS06 : Spine.OrdersStatement)
    (hS07 : Spine.TieStatement)
    (hS08 : Spine.MotionStatement)
    (hS09 : Spine.RegularStatement)
    (hS10 : Spine.DeletionStatement)
    (hS11 : Spine.ClipStatement)
    (hS12 : Spine.OldGateStatement)
    (hS13 : Spine.OldPairStatement)
    (hS14 : Spine.CurrentTrackStatement)
    (hS15 : Spine.ClipTrackStatement)
    (hS16 : Spine.EnergyStatement)
    (hS17 : Spine.TrackPriceStatement)
    (hS18 : Spine.BandStatement)
    (hS19 : Spine.LossPriceStatement)
    (hS20 : Spine.LipschitzTestStatement)
    (hS21 : Spine.TimePriceStatement)
    (hS22 : Spine.WindowStatement)
    (hS23 : Spine.WeightedStatement)
    (hS24 : Spine.OnPathStatement)
    (hS25 : Spine.OffPathStatement)
    (hS26 : Spine.ReducedPriceStatement)
    (hS27 : Spine.ErrorPriceStatement)
    (hS28 : Spine.AddStatement)
    (hS29 : Spine.IntegrateStatement)
    (hS30 : Spine.SubtractStatement)
    (hS31 : Spine.ProductStatement)
    (hS32 : Spine.StrictDeletionStatement) : SpineLeavesStatement :=
  ⟨⟨hS01,hS31,hS05,hS09,hS32,hS10,
      ⟨hS11,hS12,hS13,hS14,hS15,hS16,hS17,hS18,hS19,hS27⟩,
      ⟨hS20,hS21,hS22,hS23,hS24,hS25,hS26⟩,hS28⟩,
    hS02,hS03,hS04,hS08,hS29,hS06,hS07,hS30⟩

theorem taylor_bundle
    (hT01 : Taylor.BaseStatement)
    (hT02 : Taylor.RegularStatement)
    (hT03 : Taylor.TraceStatement)
    (hT04 : Taylor.MomentsStatement)
    (hT05 : Taylor.DoubleStrictStatement)
    (hT06 : Taylor.DoubleEnvelopeStatement)
    (hT07 : Taylor.ScaleStatement)
    (hT08 : Taylor.TailEnvelopeStatement)
    (hT09 : Taylor.CutStatement)
    (hT10 : Taylor.FourthStatement)
    (hT11 : Taylor.SingleStatement)
    (hT12 : Taylor.SiteStatement)
    (hT13 : Taylor.ChildStatement)
    (hT14 : Taylor.ChildSquareStatement)
    (hT15 : Taylor.OddMomentStatement)
    (hT16 : Taylor.OddCoefficientStatement)
    (hT17 : Taylor.PanelsStatement)
    (hT18 : Taylor.AssignmentsStatement)
    (hT19 : Taylor.BirthsStatement)
    (hT20 : Taylor.OddBranchStatement)
    (hT21 : Taylor.AncestorStatement)
    (hT22 : Taylor.CoefficientStatement)
    (hT23 : Taylor.PhysicalStatement)
    (hT24 : Taylor.WeightStatement)
    (hT25 : Taylor.PointwiseStatement)
    (hT26 : Taylor.SlotsStatement)
    (hT27 : Taylor.CubicStatement) : TaylorLeavesStatement :=
  ⟨⟨hT01,hT02,hT03,hT04,hT05,hT06⟩,hT07,hT08,⟨hT09,hT10,hT11,hT12⟩,
    ⟨hT13,hT14,hT15,hT16⟩,hT17,hT18,hT19,hT20,hT21,hT22,hT23,hT24,hT25,hT26,hT27⟩

theorem transfer_of_bundles (p : PathLeavesStatement) (s : SpineLeavesStatement)
    (q : ExteriorPartsStatement) (t : TaylorLeavesStatement) : LongTransferStatement :=
  transfer_of_leaves ⟨p,s,q,t⟩

end SKSharp.Long
