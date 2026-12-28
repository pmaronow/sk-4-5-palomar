module
public import SX.Normalize.Statements.Physical

namespace SKSharp.Normalize.Proofs

open MeasureTheory Set SKUpper

private theorem rankTransport_quantile (D : Trial) :
    ∀ w : ℝ, freeQuantile D w = totalQuantile D.profile.val (D.s+w) :=
  fun _ => rfl

private theorem rankTransport_measurable (D : Trial) :
    Measurable (freeQuantile D) :=
  QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s

private theorem rankTransport_map (D : Trial) :
    (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
  QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s

private theorem rankTransport_atomless (D : Trial) (hc : WeakClock D)
    (mass : VarianceClockMassTransport D) (p : SKUpper.Level) :
    freeMeasure D {p} = 0 :=
  SKSharp.Heat.Placement.trialFree_atomless D hc.2.2.2.2.1 mass p

private theorem rankTransport_cdf (D : Trial) (mass : VarianceClockMassTransport D)
    (p : SKUpper.Level) :
    Paper.parisiCDF (imageProfile D) (varianceMap D p) = cdf D p :=
  (mass.1 p).1

public theorem RankTransport : SKSharp.NormRankTransportStatement := by
  intro D
  exact ⟨rankTransport_quantile D, rankTransport_measurable D, rankTransport_map D,
    fun hc mass => ⟨rankTransport_atomless D hc mass, rankTransport_cdf D mass⟩⟩

end SKSharp.Normalize.Proofs
