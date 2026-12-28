module
public import SX.Short.Statements.MeanRest

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem eighth_ae {p : SKSharp.GrowthSetup} {N : ℕ} (R : SKSharp.GrowthRow p N) (a : ℕ)
    (hR : SKSharp.growthBase R a) :
    ∀ᵐ z ∂(R.χ), SKSharp.Path.replicaMoment R.D (R.mark none z) 1 8 ≤
      (SKSharp.GrowthInput.num (p := p) 8 * R.W) ^ 8 := by
  obtain ⟨⟨hS, -⟩, ⟨hOr, hMom⟩⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, -, -, hH, hHW, -⟩ := hS
  obtain ⟨-, -, -, -, -, -, hroot⟩ := hOr
  have hWpos : 0 < R.W := lt_of_lt_of_le hH hHW
  have hmom8 := le_trans
    (Nat.cast_le.2 (show 2 * 8 ≤ 20 * R.order + 2 * R.tailOrder + 16384 by omega)) hroot
  have hM : 0 ≤ SKSharp.UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7 :=
    mul_nonneg (SKSharp.UpperFlank.momentConstant_pos p.top p.C).le (by positivity)
  have hnum : SKSharp.GrowthInput.num (p := p) 8 =
      4 + 2 * (SKSharp.UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) := by
    unfold SKSharp.GrowthInput.num
    ring
  have hMN : SKSharp.UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7 ≤
      SKSharp.GrowthInput.num (p := p) 8 := by
    rw [hnum]
    linarith
  filter_upwards [hMom none trivial] with z hz
  have hbd : SKSharp.Path.replicaMoment R.D (R.mark none z) R.W 8 ≤
      (SKSharp.UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) ^ 8 :=
    (hz 8 (by norm_num) hmom8).1
  rw [SKSharp.Energy.replicaMoment_scale R.D _ hWpos 8]
  calc R.W ^ 8 * SKSharp.Path.replicaMoment R.D (R.mark none z) R.W 8
      ≤ R.W ^ 8 * (SKSharp.UpperFlank.momentConstant p.top p.C * ((8:ℕ):ℝ) ^ 7) ^ 8 :=
        mul_le_mul_of_nonneg_left hbd (pow_nonneg hWpos.le 8)
    _ ≤ R.W ^ 8 * (SKSharp.GrowthInput.num (p := p) 8) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hMN 8) (pow_nonneg hWpos.le 8)
    _ = (SKSharp.GrowthInput.num (p := p) 8 * R.W) ^ 8 := by ring

public theorem MeanGrowth : SKSharp.Mean.GrowthStatement := by
  intro s n x y h a hR
  exact eighth_ae (SKSharp.Mean.row y h) a hR

end SKSharp.Short.Proofs
