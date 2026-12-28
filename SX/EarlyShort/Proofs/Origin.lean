module
public import SX.EarlyShort.Statements.Rank

namespace SKSharp.EarlyShort.Proofs

open MeasureTheory Set Filter

public theorem Origin : SKSharp.ESOriginStatement := by
  unfold SKSharp.ESOriginStatement
  intro D top r A i far U ζ hClock hr hA hv₁ hCoarse hData d j
  have : IsFiniteMeasure ζ := hData.finite
  have : IsFiniteMeasure (SKUpper.freeMeasure D) := SKUpper.freeMeasure_finite_reserve D
  have hv := SKUpper.Geometry.bandValue_pos D i
  have hmeas := SKSharp.UpperFlank.scheduledRanks_measurable (ζ := ζ) r A d j
  have hdom : ∀ᵐ x ∂SKSharp.UpperFlank.scheduledRankLaw ζ r A d j,
      x ∈ SKSharp.UpperFlank.scheduledRanks ζ r A d j :=
    ae_restrict_mem (μ := volume) hmeas
  have hdomain : ∀ᵐ x ∂SKSharp.UpperFlank.scheduledRankLaw ζ r A d j,
      ∀ u ∈ Icc 0 (2*SKSharp.UpperFlank.upperRankShift r A d), x+u ∈ Ioo 0 (ζ.real univ) :=
    hdom.mono fun x hx => (SKSharp.UpperFlank.goodRanks_shift hx).1
  have hχ : SKSharp.UpperFlank.scheduledRankLaw ζ r A d j ≤ volume :=
    Measure.restrict_le_self
  refine
    { domain := hdomain
      marginal := fun u hu =>
        SKSharp.UpperFlank.rankMark_marginal hχ (hdomain.mono fun x hx => hx u hu)
      stage := fun m hm => ?_ }
  exact SKSharp.UpperFlank.scheduled_stage_ae
    (χ := SKSharp.UpperFlank.scheduledRankLaw ζ r A d j) (x := id) measurable_id
    (le_of_eq Measure.map_id) hClock hr hA hv hv₁ hData.density hData.band hData.good
    hCoarse hm

end SKSharp.EarlyShort.Proofs
