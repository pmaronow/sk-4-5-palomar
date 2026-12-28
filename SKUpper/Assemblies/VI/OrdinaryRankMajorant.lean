module
public import SKUpper.Statements.I.ScalarReferenceComparison
public import SKUpper.Statements.VI.OrdinaryRankMajorant

@[expose] public section
open Set QuantitativeFollowup

namespace SKUpper

theorem ordinaryRankMajorant_of_deps :
    ScalarReferenceComparisonStatement → OrdinaryRankMajorantStatement := by
  intro hreference β hβ
  obtain ⟨C, hC, hcomparison⟩ := hreference.2 β hβ
  refine ⟨C, hC, ?_⟩
  intro D _ _ w hw
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hrank : D.s + w ∈ Ioo (0 : ℝ) 1 :=
    ⟨add_pos D.floorRange.1 hw.1, by linarith [hw.2]⟩
  exact ⟨parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hw,
    (hcomparison D.profile.val).2.2.1 (D.s + w) hrank⟩

end SKUpper
