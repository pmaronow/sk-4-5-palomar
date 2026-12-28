module
public import SX.Normalize.Statements.Physical

namespace SKSharp.Normalize.Proofs

private theorem clock_first (c α p u g v : ℝ) (hd : c + α ≠ 0)
    (hv : v = (c*p + α*u)/(c+α)) :
    v - (p + α/(c+α)*(g-p)) = α/(c+α)*(u-g) := by
  have hk : (c+α)*(c+α)⁻¹ = 1 := mul_inv_cancel₀ hd
  subst hv
  linear_combination p * hk

private theorem clock_leverage (c α : ℝ) (hd : c + α ≠ 0) :
    c/(c+α) + α/(c+α) = 1 := by
  rw [← add_div]
  exact div_self hd

private theorem clock_second (c α p u g y v : ℝ) (hd : c + α ≠ 0)
    (h1 : v - (p + α/(c+α)*(g-p)) = α/(c+α)*(u-g)) :
    y - v - c/(c+α)*(g-p) = y - g - α/(c+α)*(u-g) := by
  have hl := clock_leverage c α hd
  linear_combination (-1 : ℝ) * h1 + (-(g-p)) * hl

public theorem ClockAlgebra : SKSharp.NormClockAlgebraStatement := by
  intro c α p u g y v hpos hv
  have hd : c + α ≠ 0 := ne_of_gt hpos
  have h1 := clock_first c α p u g v hd hv
  exact ⟨h1, clock_second c α p u g y v hd h1⟩

end SKSharp.Normalize.Proofs
