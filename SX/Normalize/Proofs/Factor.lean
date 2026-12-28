module
public import SX.Normalize.Statements.Correction

namespace SKSharp.Normalize.Proofs

private theorem responseFactor_eq_blend (D : SKUpper.Trial) :
    SKUpper.responseFactor D = (((D.N:ℝ)-1)/(D.N:ℝ)) * SKSharp.blend D := by
  unfold SKUpper.responseFactor SKSharp.blend
  rw [mul_div_assoc]

private theorem blend_sub_responseFactor_eq (D : SKUpper.Trial) :
    SKSharp.blend D - SKUpper.responseFactor D = SKSharp.blend D / (D.N:ℝ) := by
  have hN : (0:ℝ) < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  rw [responseFactor_eq_blend D, sub_div, div_self hN.ne']
  ring

public theorem Factor : SKSharp.NormFactorStatement := by
  unfold SKSharp.NormFactorStatement
  intro D hρ
  exact ⟨responseFactor_eq_blend D,
    blend_sub_responseFactor_eq D,
    SKSharp.blendRange D hρ⟩

end SKSharp.Normalize.Proofs
