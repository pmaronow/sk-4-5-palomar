module
public import SX.Short.Statements.Books
public import SX.Short.Assembly.Growth
public import SX.Short.Assembly.Moving
public import SX.Short.Assembly.Ordered
public import SX.Short.Assembly.OrderedBase
public import SX.Short.Assembly.OrderedCurrent
public import SX.Short.Assembly.OrderedPanels
public import SX.Short.Assembly.OrderedDelay
public import SX.Short.Assembly.OrderedFresh
public import SX.Short.Assembly.OrderedHigh
public import SX.Short.Assembly.OrderedSlope
public import SX.Short.Assembly.OrderedZero
public import SX.Short.Assembly.TiesLaw
public import SX.Short.Assembly.TiesExterior
public import SX.Short.Assembly.Mask
public import SX.Short.Tests.Twig

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem ShortGrowthLeaves.base (a : ShortGrowthLeaves) : GrowthBaseStatement :=
  growth_base_of_parts a.g01 a.g02 a.g03 a.g04

theorem ShortGrowthLeaves.blocks (a : ShortGrowthLeaves) : GrowthBlocksStatement :=
  growth_blocks_of_parts a.base a.g11 a.g12 a.g13 a.g14 a.g15 a.g16 a.g17

theorem ShortGrowthLeaves.pair (a : ShortGrowthLeaves) : GrowthReady growthPair :=
  growth_next a.base (a.g09 (growth_degree_of_parts a.g05 a.g06 a.g07))

theorem ShortGrowthLeaves.all (a : ShortGrowthLeaves) : ShortGrowthStatement :=
  growth_of_leaves a.g01 a.g02 a.g03 a.g04 a.g05 a.g06 a.g07 a.g08
    a.g09 a.g10 a.g11 a.g12 a.g13 a.g14 a.g15 a.g16
    a.g17 a.g18 a.g19 a.g20 a.g21 a.g22 a.g23 a.g24
    a.g25 a.g26 a.g27 a.g28 a.g29 a.g30 a.g31 a.g32
    a.g33 a.g34 a.g35 a.g36 a.g37 a.g38 a.g39 a.g40

theorem ShortMovingLeaves.all (d : ShortMovingLeaves) (r : ShortRowLeaves) : ShortMovingStatement :=
  moving_of_leaves r.r01 r.r02 d.d01 d.d02 d.d03 d.d04 d.d05 d.d06 d.d07 d.d08
    d.d09 d.d10 d.d11 d.d12 d.d13 d.d14 d.d15 d.d16
    d.d17 d.d18 d.d19 d.d20 d.d21 d.d22 d.d23 d.d24
    d.d25 d.d26 d.d27 d.d28 d.d29 d.d30 d.d31 d.d32
    d.d33 d.d34 d.d35

theorem ShortTraceLeaves.all (t : ShortTraceLeaves) : ShortTieTraceStatement :=
  shortTieTrace_of_parts t.t01 t.t02 t.t03 t.t04 t.t05 t.t06 t.t07 t.t08

theorem ShortTraceLeaves.pair (t : ShortTraceLeaves) : ShortTiePairStatement :=
  shortTiePair_of_parts t.t01 t.t09 t.t10 t.t11 t.t12 t.t13 t.t14 t.t15 t.t16
    t.t17 t.t18 t.t19 t.t20

theorem ShortTraceLeaves.exterior (t : ShortTraceLeaves) : ShortTieExteriorStatement :=
  shortTieExterior_of_parts shortTwigScalar t.t21 t.t22 t.t23

theorem ShortOrderedLeaves.all (o : ShortOrderedLeaves) (growth : ShortGrowthStatement) (t : ShortTwigInputs) :
    ShortOrderedRemainderStatement := by
  have input := shortOrderedInputs_of_parts o.o01 o.o02 o.o03 o.o04 o.o05 o.o06
    t.trim t.therm t.shell t.predictor t.cube
  have current := shortOrderedCurrent_of_parts o.o07 o.o08 o.o09 o.o10 o.o11 o.o12 o.o13 o.o14
    o.o15
  have panels := shortOrderedPanels_of_parts o.o17 o.o18 o.o19 o.o20
  have slope := shortOrderedSlope_of_parts o.o16 o.o21 o.o22 o.o23 o.o24 o.o25 o.o26
  have zero := shortOrderedZero_of_parts o.o16 o.o21 o.o27 o.o28 o.o29 o.o30 o.o31 o.o32 o.o33
    o.o34 o.o35 o.o36 o.o37 o.o38 o.o39 o.o40
    o.o41 o.o42 o.o43
  have pres := shortOrderedPrescribed_of_parts o.o44 o.o45 o.o46 o.o47 o.o48 o.o49 o.o50
  have free : ShortOrderedFreshStatement := shortOrderedFresh_of_parts o.o51 o.o52 o.o53 o.o54 o.o55
  have high := shortOrderedHigh_of_parts o.o16 pres free o.o56 o.o57 o.o58 o.o59 o.o60
    o.o61 o.o62 o.o63
  exact shortOrderedRemainder_of_parts input panels current zero slope high growth o.o64 o.o65

theorem ShortMaskLeaves.receiver (m : ShortMaskLeaves) : ShortReceiverStatement :=
  shortMaskReceiver m.m01 (shortMaskConversion m.m02 m.m03 m.m04 m.m05 m.m06 m.m07
    m.m08 m.m09 m.m10 m.m11 m.m12 m.m13
    m.m14 m.m15 m.m16)

end
end SKSharp
