module
public import SX.Mid.Statements.Width

namespace SKSharp.Mid.Proofs

open SKUpper

private theorem logSize_ge_one_inflation (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : 0 ≤ Real.log (2 + (N : ℝ)) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ))])
  linarith

private theorem comparisonWidth_middle_inflation (D : Trial) (d : ℝ) :
    comparisonWidth D .middle d d = d * logSize D.N ^ d * uninflatedWidth D := rfl

private theorem inflation_core (D : Trial) (d C : ℝ) (hd : 1 ≤ d)
    (hB : MidBudgetData D C) :
    d * logSize D.N ^ d * uninflatedWidth D ≤
      d * C * logSize D.N ^ d * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ)) := by
  have hw := hB.width
  rw [comparisonWidth_middle_inflation] at hw
  simp only [Real.rpow_one, one_mul] at hw
  have hL : 1 ≤ logSize D.N := logSize_ge_one_inflation D.N
  have hL0 : 0 < logSize D.N := by linarith
  have h2 : logSize D.N * uninflatedWidth D ≤
      logSize D.N * (C * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))) := by
    calc logSize D.N * uninflatedWidth D
        ≤ C * logSize D.N * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ)) := hw
      _ = logSize D.N * (C * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))) := by ring
  have h3 : uninflatedWidth D ≤ C * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ)) :=
    le_of_mul_le_mul_left h2 hL0
  have hP : 0 ≤ d * logSize D.N ^ d :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) d)
  calc d * logSize D.N ^ d * uninflatedWidth D
      ≤ d * logSize D.N ^ d * (C * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ))) :=
        mul_le_mul_of_nonneg_left h3 hP
    _ = d * C * logSize D.N ^ d * clockMass D.N D.β D.ρ ^ (-(2/15:ℝ)) := by ring

public theorem Inflation : SKSharp.MidInflationStatement := by
  unfold SKSharp.MidInflationStatement
  intro D d C hd _hC hB
  rw [comparisonWidth_middle_inflation]
  exact inflation_core D d C hd hB

end SKSharp.Mid.Proofs
