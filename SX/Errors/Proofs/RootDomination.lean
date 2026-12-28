module
public import SX.Errors.Statements.Pairing

namespace SKSharp.Errors.Proofs

open MeasureTheory

private theorem pointwise_root_bound (f u v g h : ℝ)
    (hg : 0 ≤ g) (hv0 : 0 ≤ v) (hug : u ≤ g) (hvh : v ≤ h) (hf : f ^ 2 ≤ u * v) :
    |f| ≤ Real.sqrt g * Real.sqrt h := by
  have h1 : u * v ≤ g * h :=
    calc u * v ≤ g * v := mul_le_mul_of_nonneg_right hug hv0
      _ ≤ g * h := mul_le_mul_of_nonneg_left hvh hg
  have h2 : f ^ 2 ≤ g * h := le_trans hf h1
  have h3 : Real.sqrt (f ^ 2) ≤ Real.sqrt (g * h) := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hg] at h3
  exact h3

public theorem RootDomination : SKSharp.ErrRootDominationStatement := by
  intro X _ χ f u v g h hgu hhv hsq
  filter_upwards [hgu, hhv, hsq] with z hz1 hz2 hz3
  exact pointwise_root_bound (f z) (u z) (v z) (g z) (h z)
    hz1.1 hz3.2.1 hz1.2 hz2.2 hz3.2.2

end SKSharp.Errors.Proofs
