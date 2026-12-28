module
public import SX.Short.Statements.MovingDistinct
public import SX.Short.Statements.Package

@[expose] public section
namespace SKSharp
open MovingPlacement

structure ShortNamedMovingLeaves : Prop where
  d01 : MovingThermalPinStatement
  d02 : MovingPlantedPinStatement
  d03 : MovingPinTransferStatement
  d04 : MovingColumnStatement
  d05 : MovingScalarStatement
  d06 : MovingSplitStatement
  d07 : MovingKernelRegularityStatement
  d08 : MovingKernelPriceStatement
  d09 : MovingTwigPriceStatement
  d10 : MovingStrictPriceStatement
  d11 : MovingWeakTraceStatement
  d12 : MovingSingleStatement
  d13 : MovingSupportStatement
  d14 : MovingCoverStatement
  d15 : MovingAnchorStatement
  d16 : MovingTransferStatement
  d17 : MovingFixedStatement
  d18 : MovingDeleteStatement
  d19 : MovingCancelStatement
  d36 : MovingNamedPayoffStatement
  d37 : MovingNamedBalanceStatement
  d38 : MovingNamedSlicesStatement
  d39 : MovingNamedExteriorStatement
  d24 : MovingGeometryStatement
  d25 : MovingRawStatement
  d26 : MovingBoundedStatement
  d27 : MovingOccupationStatement
  d28 : MovingRegularStatement
  d29 : MovingSmoothIntegratedStatement
  d30 : MovingReplacementStatement
  d31 : MovingTriangleStatement
  d32 : MovingInitialStatement
  d33 : MovingLaterStatement
  d34 : MovingFractionStatement
  d35 : MovingIntervalStatement

structure ShortNamedCoreLeaves : Prop where
  rows : ShortRowLeaves
  ties : ShortTraceLeaves
  ordered : ShortOrderedLeaves
  growth : ShortGrowthLeaves
  moving : ShortNamedMovingLeaves
  twig : ShortTwigInputs
  primitive : ShortPrimitiveInputs
  panels : ShortPanelInputs
  higher : ShortHigherInputs
  weights : ShortWeightInputs

structure ShortNamedLeaves : Prop where
  core : ShortNamedCoreLeaves
  shell : ShortShellLeaves
  shift : ShortShiftInputs
  mean : ShortMeanLeaves

def ShortNamedPackageStatement : Prop :=
  ShortNamedLeaves → ShortTransferProposedStatement

def ShortNamedEarlyPackageStatement : Prop :=
  ShortNamedLeaves → ShortMaskLeaves → ShortSummableTransferStatement

end SKSharp
