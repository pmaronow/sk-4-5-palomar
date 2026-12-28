module
public import SX.Errors.Statements.Readout

namespace SKSharp.Errors.Proofs

private theorem sq_le_beta_four {β α : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β^2) :
    α^2 ≤ β^4 := by
  have h : α^2 ≤ (β^2)^2 := by nlinarith
  calc α^2 ≤ (β^2)^2 := h
    _ = β^4 := by ring

private theorem diff_factor (α d t k I : ℝ) (hd : 0 < d) :
    α^2/8*t - (α/d)^2/2*k*I = α^2/8 * (t - I*((4/d^2)*k)) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp
  ring

private theorem scale_bound (α β c g v : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β^2)
    (hc : 0 ≤ c) (hg : 0 ≤ g) (hv : 0 ≤ v) :
    α^2/8*(512^4*(c*v)*g) ≤ β^4/8*(512^4*c)*g*v := by
  have h3 : α^2 ≤ β^4 := sq_le_beta_four hα hαβ
  have hK : 0 ≤ 512^4*c*g*v := by positivity
  calc α^2/8*(512^4*(c*v)*g) = (α^2)*(512^4*c*g*v)/8 := by ring
    _ ≤ (β^4)*(512^4*c*g*v)/8 := by gcongr
    _ = β^4/8*(512^4*c)*g*v := by ring

public theorem Prefactor : SKSharp.ErrPrefactorStatement := by
  unfold SKSharp.ErrPrefactorStatement
  intro β α d c g v t k I _hβ hα hαβ hd hc hg hv hT
  rw [diff_factor α d t k I hd, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ α^2/8)]
  have h2 : α^2/8 * |t - I*((4/d^2)*k)| ≤ α^2/8 * (512^4*(c*v)*g) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  exact le_trans h2 (scale_bound α β c g v hα hαβ hc hg hv)

end SKSharp.Errors.Proofs
