module
public import SX.Mid.Statements.Band
public import LowBands

namespace SKSharp.Mid.Proofs

open MeasureTheory Set Filter SKUpper

public theorem MeanRange : SKSharp.MidMeanRangeStatement := by
  unfold SKSharp.MidMeanRangeStatement
  intro D i far η hN ht hae
  filter_upwards [hae] with q hq
  have hcut : (varianceMap D q : ℝ) ≤ far * bandValue D.s i := hq.1.2
  have hm : expectedSelfOverlap D q ≤ 3 * (varianceMap D q : ℝ) :=
    SKSharp.mean_le_three_varianceMap D hN ht hq.2
  have h3 : 3 * (varianceMap D q : ℝ) ≤ 3 * (far * bandValue D.s i) :=
    mul_le_mul_of_nonneg_left hcut (by norm_num : (0:ℝ) ≤ 3)
  exact hm.trans (h3.trans_eq (mul_assoc _ _ _).symm)

end SKSharp.Mid.Proofs
