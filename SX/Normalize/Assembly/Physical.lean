module
public import SX.Normalize.Statements.Physical

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp

theorem normClockComparison_of_parts (mean : NormPhysicalMeanStatement)
    (alg : NormClockAlgebraStatement) : NormClockComparisonStatement := by
  intro D hc p
  obtain ⟨_, hreal, hint⟩ := mean D p
  obtain ⟨_, _, hd, _, _, _, _, _, hv, _⟩ := hc
  have h := alg (fieldSpeed D.β D.ρ) (incidentVariance D) p (extendedMean D p)
    (expectedSelfOverlap D p) (imageGamma D (varianceMap D p)) (varianceMap D p) hd (hv p)
  unfold clock
  rw [hreal.trans hint]
  exact h

theorem normCutRow_of_comparison (compareClock : NormClockComparisonStatement) :
    NormCutRowStatement := by
  intro D m hm hn ht hc Q
  have hcenter := Heat.CompactRow.ofTrial_center D hm hn ht hc
  refine ⟨rfl, rfl, rfl, Heat.CompactRow.ofTrial_alpha D hm hn ht hc,
    Heat.CompactRow.ofTrial_scalarRate D hm hn ht hc,
    Heat.CompactRow.ofTrial_fieldRate D hm ht hc, Heat.CompactRow.ofTrial_levelClock D hm ht hc,
    hcenter, ?_⟩
  intro p hp
  obtain ⟨hclock, hdisp⟩ := compareClock D hc p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := hc
  have he := (hs p hp).1
  rw [he, sub_self, mul_zero] at hclock hdisp
  exact ⟨sub_eq_zero.mp hclock, (hcenter p).trans he, hdisp.trans (sub_zero _)⟩

theorem normPhysical_of_parts (rank : NormRankTransportStatement) (cut : NormCutRowStatement) :
    PhysicalNormalizationStatement := by
  intro D m hm hn ht hc mass Q
  obtain ⟨hq, _, hmap, hmasses⟩ := rank D
  obtain ⟨ha, hcdf⟩ := hmasses hc mass
  obtain ⟨htime, hstart, hbudget, hα, hd, _, _, _, hs⟩ := cut D m hm hn ht hc
  refine ⟨hq, hmap, ha, htime, hstart, hbudget, hα, hd, ?_⟩
  intro p hp
  obtain ⟨hv, hg, hdisp⟩ := hs p hp
  exact ⟨hv, hg, hcdf p, hdisp⟩

theorem normPhysical_of_leaves (rank : NormRankTransportStatement)
    (mean : NormPhysicalMeanStatement) (alg : NormClockAlgebraStatement) :
    PhysicalNormalizationStatement :=
  normPhysical_of_parts rank (normCutRow_of_comparison (normClockComparison_of_parts mean alg))

end SKSharp
