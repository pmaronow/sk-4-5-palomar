module
public import SX.Errors.Statements.Scalar

namespace SKSharp.Errors.Proofs

private theorem abs_unit_mul_le {x y H : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ H) :
    |x * y| ≤ H := by
  rw [abs_mul]
  calc |x| * |y| ≤ 1 * H := mul_le_mul hx hy (abs_nonneg _) zero_le_one
    _ = H := one_mul H

private theorem abs_mul_unit_le {x y H : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ 1) :
    |x * y| ≤ H := by
  rw [abs_mul]
  calc |x| * |y| ≤ H * 1 := mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
    _ = H := mul_one H

public theorem ConnectedArithmetic : SKSharp.ErrConnectedArithmeticStatement := by
  intro X A B C f H hf hA hB hC hD
  have hH : 0 ≤ H := le_trans (abs_nonneg _) hA
  have hAB : |f A * f B| ≤ H := abs_mul_unit_le hA (hf B)
  have hABC : |f A * f B * f C| ≤ H := abs_mul_unit_le hAB (hf C)
  have h2 : |(2:ℝ)| = 2 := abs_of_pos (by norm_num)
  have hT1 : |f A * f (fun x => B x || C x)| ≤ H :=
    abs_mul_unit_le hA (hf (fun x => B x || C x))
  have hT2 : |f B * f (fun x => A x || C x)| ≤ H :=
    abs_mul_unit_le hB (hf (fun x => A x || C x))
  have hT3 : |f (fun x => A x || B x) * f C| ≤ H :=
    abs_unit_mul_le (hf (fun x => A x || B x)) hC
  have hT4 : |2 * (f A * f B * f C)| ≤ 2 * H := by
    rw [abs_mul, h2]
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hD
  obtain ⟨a1, a2⟩ := abs_le.mp hT1
  obtain ⟨b1, b2⟩ := abs_le.mp hT2
  obtain ⟨c1, c2⟩ := abs_le.mp hT3
  obtain ⟨e1, e2⟩ := abs_le.mp hT4
  rw [abs_le]
  constructor
  · linarith
  · linarith

end SKSharp.Errors.Proofs
