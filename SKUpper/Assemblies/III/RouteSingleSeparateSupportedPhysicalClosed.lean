module

public import SKUpper.Assemblies.III.RouteSingleSeparatePaidScalarChildPlacement
public import SKUpper.Route.Marked.SingleSeparateSupportedPrice
import SKUpper.Joint.MarkedRow
import SKUpper.Marked.Normalization
import SKUpper.Marked.PotentialComparisonContinuity
import SKUpper.Marked.PotentialComparisonLimit
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.Route.Marked.TaggedFirstRankClosed

public section
open QuantitativePaper FourPapersCommon

namespace SKUpper.Route

theorem singleSeparateSupportedPhysicalRead : SingleSeparateSupportedPhysicalReadStatement := by
  intro D K tag hTag domain p hp A b c hb hc bt ct paid u U T q R v hv below pay
  have rows := Marked.rowKernel (markedPositiveEdge_of_retainedPotentials
    Marked.retainedDyadicPotentialLocalUniform Marked.rowPotentialJointContinuity)
  have clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have trial := Marked.trialVarianceTransportV4 D K tag domain
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact trial
    | middle => exact trial
  exact singleSeparate_paidScalarChildPlacement rows clock taggedChildScalarFlow domain.2.1
    A hp.2 b c hb hc bt ct paid R v hv below pay

end SKUpper.Route
