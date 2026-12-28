module
public import SX.Errors.Statements.Growth

namespace SKSharp.Errors.Proofs

open SKSharp.Heat

private theorem growthEnvelope_core (K F : ℝ) (hK0 : 0 ≤ K) (hK3 : K ≤ 3)
    (hF0 : 0 ≤ F) (U : ℕ) :
    ∀ h w : ℕ, w + 2*h ≤ U → compactRunEnvelope K F h w ≤ (3*(U : ℝ)^2)^h * F := by
  intro h
  induction h with
  | zero =>
    intro w _
    simp [compactRunEnvelope]
  | succ h ih =>
    intro w hw
    rw [compactRunEnvelope]
    have hIH : compactRunEnvelope K F h (w+2) ≤ (3*(U : ℝ)^2)^h * F :=
      ih (w+2) (by omega)
    have hnn : 0 ≤ compactRunEnvelope K F h (w+2) :=
      compactRunEnvelope_nonneg hK0 hF0 _ _
    have hwU : (w : ℝ) ≤ (U : ℝ) := by
      have : w ≤ U := by omega
      exact_mod_cast this
    have hw2 : (w : ℝ)^2 ≤ (U : ℝ)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg w) hwU 2
    have hKw : K * (w : ℝ)^2 ≤ 3 * (U : ℝ)^2 :=
      mul_le_mul hK3 hw2 (sq_nonneg _) (by norm_num)
    calc K * (w : ℝ)^2 * compactRunEnvelope K F h (w+2)
        ≤ 3 * (U : ℝ)^2 * ((3*(U : ℝ)^2)^h * F) :=
          mul_le_mul hKw hIH hnn (by positivity)
      _ = (3*(U : ℝ)^2)^(h+1) * F := by ring

public theorem GrowthEnvelope : SKSharp.ErrGrowthEnvelopeStatement := by
  intro K F Z hK hF h w H U hU hhH hwU
  obtain ⟨hK0, hK3⟩ := Set.mem_Icc.mp hK
  obtain ⟨hF0, hFZ⟩ := Set.mem_Icc.mp hF
  have h1 : compactRunEnvelope K F h w ≤ (3*(U : ℝ)^2)^h * F :=
    growthEnvelope_core K F hK0 hK3 hF0 U h w hwU
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hbase : (1 : ℝ) ≤ 3*(U : ℝ)^2 := by nlinarith
  have hpow : (3*(U : ℝ)^2)^h ≤ (3*(U : ℝ)^2)^H :=
    pow_le_pow_right₀ hbase hhH
  calc compactRunEnvelope K F h w ≤ (3*(U : ℝ)^2)^h * F := h1
    _ ≤ (3*(U : ℝ)^2)^H * F := mul_le_mul_of_nonneg_right hpow hF0
    _ ≤ (3*(U : ℝ)^2)^H * Z :=
          mul_le_mul_of_nonneg_left hFZ (by positivity)

end SKSharp.Errors.Proofs
