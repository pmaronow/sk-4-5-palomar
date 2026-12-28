module
public import SKUpper.Statements.I.PenalizedAttainmentContact
public import SKUpper.Statements.I.PenalizedSlope

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

public theorem penalizedSlopeInteriorToTerminal_of_deps :
    PenalizedAttainmentContactStatement → PenalizedSlopeInteriorToTerminalStatement := by
  intro hcontact D C hpen
  have htime : oldTime D < 1 := by
    unfold oldTime
    linarith [hpen.1]
  have hmean : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hmono : Monotone (expectedSelfOverlap D) := by
    unfold expectedSelfOverlap
    exact QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β
      (oldTime D) D.s D.positiveBeta.ne' htime
  have hterminal : expectedSelfOverlap D 1 < 1 := by
    unfold expectedSelfOverlap
    exact QuantitativeFollowup.vectorMeanOverlap_one_lt_one D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hcontactRanks := hcontact.2 D C hpen
  have hcenterRanks : ∀ᵐ w ∂freeRanks D.s, C w ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact (hpen.2.1.2.2 w hw).2
  have hrankBound : ∀ᵐ w ∂freeRanks D.s,
      2 * (freeQuantile D w : ℝ) - 1 ≤
        expectedSelfOverlap D (freeQuantile D w) := by
    filter_upwards [hcontactRanks, hcenterRanks] with w hcw hCw
    change 2 * (freeQuantile D w : ℝ) =
      expectedSelfOverlap D (freeQuantile D w) + C w at hcw
    linarith
  have hgoodClosed : IsClosed {q : Level |
      2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q} := by
    apply isClosed_le
    · exact (continuous_const.mul continuous_subtype_val).sub continuous_const
    · exact hmean
  have hgoodMeas : MeasurableSet {q : Level |
      2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q} := hgoodClosed.measurableSet
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D := by
    exact QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hgoodAE' : ∀ᵐ q : Level ∂((freeRanks D.s).map (freeQuantile D)),
      2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q :=
    (MeasureTheory.ae_map_iff
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).aemeasurable
      hgoodMeas).2 hrankBound
  have hgoodAE : ∀ᵐ q : Level ∂(freeMeasure D),
      2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q := by
    rw [← hmap]
    exact hgoodAE'
  have hbound : ∀ q ∈ freeSupport D,
      2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q := by
    have hsupp := MeasureTheory.Measure.support_subset_of_isClosed hgoodClosed hgoodAE
    intro q hq
    exact hsupp hq
  refine ⟨hterminal, ?_, ?_, ?_⟩
  · intro q hq
    have hqbound := hbound q hq
    linarith
  · intro q hq
    have hqbound := hbound q hq
    have hqmono := hmono (show q ≤ (1 : Level) from q.2.2)
    change expectedSelfOverlap D q ≤ expectedSelfOverlap D 1 at hqmono
    linarith
  · intro htop
    have htopbound := hbound 1 htop
    norm_num at htopbound
    linarith

end SKUpper
end
