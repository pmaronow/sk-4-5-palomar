module
public import SX.Errors.Statements.Current

namespace SKSharp.Errors.Proofs

private theorem errOddCap_eq11 (x : ℝ) :
    SKSharp.errOddCap x 11 =
      ((((11:ℕ):ℝ) * (Real.exp (x^2))^11)^2) * Real.sqrt (8*(3*x^4+x^8)) := rfl

private theorem errOddCap_sqrt (d : ℝ) (hd : 0 ≤ d) :
    SKSharp.errOddCap (Real.sqrt d) 11 =
      ((((11:ℕ):ℝ) * (Real.exp d)^11)^2) * Real.sqrt (8*(3*d^2+d^4)) := by
  have hs2 : (Real.sqrt d)^2 = d := Real.sq_sqrt hd
  have hs4 : (Real.sqrt d)^4 = d^2 := by
    calc (Real.sqrt d)^4 = ((Real.sqrt d)^2)^2 := by ring
      _ = d^2 := by rw [hs2]
  have hs8 : (Real.sqrt d)^8 = d^4 := by
    calc (Real.sqrt d)^8 = ((Real.sqrt d)^4)^2 := by ring
      _ = d^4 := by rw [hs4]; ring
  rw [errOddCap_eq11, hs2, hs4, hs8]

private theorem capLeft_le (d b : ℝ) (h : d ≤ b) :
    ((((11:ℕ):ℝ) * (Real.exp d)^11)^2) ≤ ((((11:ℕ):ℝ) * (Real.exp b)^11)^2) := by
  have he : Real.exp d ≤ Real.exp b := Real.exp_le_exp.mpr h
  have hp : (Real.exp d)^11 ≤ (Real.exp b)^11 :=
    pow_le_pow_left₀ (Real.exp_nonneg d) he 11
  have hA : ((11:ℕ):ℝ) * (Real.exp d)^11 ≤ ((11:ℕ):ℝ) * (Real.exp b)^11 :=
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg 11)
  exact pow_le_pow_left₀ (by positivity) hA 2

private theorem capRight_le (d b : ℝ) (hd : 0 ≤ d) (h : d ≤ b^2) :
    Real.sqrt (8*(3*d^2+d^4)) ≤ Real.sqrt (8*(3*b^4+b^8)) := by
  have h2 : d^2 ≤ b^4 := by
    calc d^2 ≤ (b^2)^2 := pow_le_pow_left₀ hd h 2
      _ = b^4 := by ring
  have h4 : d^4 ≤ b^8 := by
    calc d^4 ≤ (b^2)^4 := pow_le_pow_left₀ hd h 4
      _ = b^8 := by ring
  exact Real.sqrt_le_sqrt (by linarith)

private theorem speedCap_aux (β d : ℝ) (hd : β^2/2 ≤ d ∧ d ≤ β^2) :
    0 ≤ SKSharp.errOddCap (Real.sqrt d) 11 ∧
      SKSharp.errOddCap (Real.sqrt d) 11 ≤ SKSharp.errOddCap β 11 := by
  obtain ⟨hlo, hhi⟩ := hd
  have hb2 : 0 ≤ β^2 := sq_nonneg β
  have hd0 : 0 ≤ d := by linarith
  constructor
  · rw [errOddCap_sqrt d hd0]
    positivity
  · rw [errOddCap_sqrt d hd0, errOddCap_eq11 β]
    exact mul_le_mul (capLeft_le d (β^2) hhi) (capRight_le d β hd0 hhi)
      (Real.sqrt_nonneg _) (by positivity)

public theorem SpeedCap : SKSharp.ErrSpeedCapStatement := by
  unfold SKSharp.ErrSpeedCapStatement
  intro β d _hβ hd
  exact speedCap_aux β d (Set.mem_Icc.mp hd)

end SKSharp.Errors.Proofs
