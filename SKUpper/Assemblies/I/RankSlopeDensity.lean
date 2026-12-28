module
public import SKUpper.Statements.I.RankSlopeDensity
public import SKUpper.Statements.I.PenalizedAttainmentContact

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper

theorem rankSlopeDensityAlmostEverywhereRankSlope_of_deps :
    PenalizedAttainmentContactStatement → RankSlopeDensityAlmostEverywhereRankSlopeStatement := by
  intro contact D C E κ hmin _ _ hslope
  have hQ := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hreal : Measurable (canonicalFreeRank D) := continuous_subtype_val.measurable.comp hQ
  have hmean : Continuous (expectedSelfOverlap D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hC := hmin.2.1.1
  let good : Set ℝ := {w | 2 * canonicalFreeRank D w = expectedSelfOverlap D (freeQuantile D w) + C w}
  refine ⟨good, measurableSet_eq_fun (measurable_const.mul hreal)
    ((hmean.measurable.comp hQ).add hC), contact.2 D C hmin, ?_⟩
  have ht : oldTime D < 1 := by unfold oldTime; linarith [hmin.1]
  have hmono := QuantitativeFollowup.vectorMeanOverlap_monotone (n := D.N)
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
  intro u v hu hv huv
  have hucontact := hu.1.2
  have hvcontact := hv.1.2
  change 2 * canonicalFreeRank D u = expectedSelfOverlap D (freeQuantile D u) + C u at hucontact
  change 2 * canonicalFreeRank D v = expectedSelfOverlap D (freeQuantile D v) + C v at hvcontact
  have hc := hslope hu.1.1 hv.1.1 huv
  have hq : freeQuantile D u ≤ freeQuantile D v := by
    exact QuantitativeFollowup.parisiQuantile_monotone D.profile.val (add_le_add_right huv.le D.s)
  have hm := hmono hq
  change expectedSelfOverlap D (freeQuantile D u) ≤ expectedSelfOverlap D (freeQuantile D v) at hm
  linarith only [hc, hm, hucontact, hvcontact]

theorem rankSlopeDensity_of_deps :
    RankSlopeDensityAlmostEverywhereRankSlopeStatement →
    RankSlopeDensityCanonicalRankDensityStatement →
    RankSlopeDensityStatement := by
  intro rankSlope density D C E κ hmin hE hκ hslope J hJ hnull η hη
  obtain ⟨good, hgood, hae, hgrowth⟩ := rankSlope D C E κ hmin hE hκ hslope
  exact hη.trans (density D E good κ hE hgood hae hκ hgrowth J hJ hnull)

end SKUpper
