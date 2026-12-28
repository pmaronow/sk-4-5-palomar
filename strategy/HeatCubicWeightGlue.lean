module
public import HeatCubicMultiplier
public import HeatCubicYoung
public import HeatCubicTruncation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

theorem attachedCoefficient_move {a a' c c' A C D E : ℝ}
    (hA : 0≤A) (_hC : 0≤C) (ha : |a|≤A) (hc : |c'|≤C)
    (hDa : |a'-a|≤D) (hDc : |c'-c|≤E) :
    |a'*c'-a*c|≤C*D+A*E := by
  rw [show a'*c'-a*c=(a'-a)*c'+a*(c'-c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,mul_comm C D]
  exact add_le_add (mul_le_mul hDa hc (abs_nonneg _) (abs_nonneg (a'-a) |>.trans hDa))
    (mul_le_mul ha hDc (abs_nonneg _) hA)

theorem attach_moving_truncation {a a' x x' u u' A D C ε ε' : ℝ}
    (hA : 0≤A) (_hC : 0≤C) (ha : |a|≤A) (hd : |a'-a|≤D) (hx : |x'|≤C)
    (he : |x-u|≤ε) (he' : |x'-u'|≤ε') :
    |a'*x'-a*x|≤D*C+A*(|u'-u|+ε'+ε) := by
  rw [show a'*x'-a*x=(a'-a)*x'+a*(x'-x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply add_le_add (mul_le_mul hd hx (abs_nonneg _) ((abs_nonneg _).trans hd))
  have h : |x'-x|≤|u'-u|+ε'+ε := by
    rw [show x'-x=(u'-u)+(x'-u')-(x-u) by ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_right he' _)) he)
  exact mul_le_mul ha h (abs_nonneg _) hA

end
end SKSharp.Heat.Cubic
