module
public import LowerChainPolynomial

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section
open SKSharp.Path

def endpointCoefficient (G A Ξ : ℝ) : ℝ :=
  36*(G+768*(1+10*G)^2+307200*A+2*Real.sqrt (4320/Ξ))

theorem endpointCoefficient_pos {G A Ξ : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A) (hΞ : 0 < Ξ) :
    0 < endpointCoefficient G A Ξ := by
  unfold endpointCoefficient
  positivity

theorem endpoint_costs {D : Trial} {W G A Q Ξ : ℝ} {k : ℕ} {q t : Level}
    (hW : 0 < W) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hΞ : 0 < Ξ)
    (hClock : Ξ/W^2 ≤ elapsedClock D q t) (hk : 2 ≤ k)
    (hA : A ≤ Q*(k:ℝ)^7) :
    let B := (endpointCoefficient G Q Ξ/36)*(k:ℝ)^7*W
    0 < B ∧ G*W+6*Flank.Chain.bound W G A 0 ≤ B ∧ 2*riskRadius D q t k ≤ B := by
  let C := endpointCoefficient G Q Ξ
  let B := (C/36)*(k:ℝ)^7*W
  let E := 2*Real.sqrt (4320/Ξ)
  have hC : 0 < C := endpointCoefficient_pos hG hQ hΞ
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkp : 1 ≤ (k:ℝ)^7 := one_le_pow₀ hk₁
  have hk₇ : (k:ℝ) ≤ (k:ℝ)^7 := by
    simpa only [pow_one] using pow_le_pow_right₀ hk₁ (by decide : (1:ℕ) ≤ 7)
  have hR := riskRadius_bound hΞ hW hClock k
  have hE : 0 ≤ E := by unfold E; positivity
  have hRs : Real.sqrt (4320*(k:ℝ)/Ξ) ≤ Real.sqrt (4320/Ξ)*(k:ℝ) := by
    rw [show 4320*(k:ℝ)/Ξ = (4320/Ξ)*k by ring,Real.sqrt_mul (by positivity : 0 ≤ 4320/Ξ)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one.trans hk₁,(by simpa only [pow_one] using
      (pow_le_pow_right₀ hk₁ (by decide : (1:ℕ) ≤ 2)))⟩
  have hBR : 2*riskRadius D q t k ≤ B := by
    refine hR.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRs (by norm_num)) hW.le).trans ?_)
    have he : 2*(Real.sqrt (4320/Ξ)*(k:ℝ)) = E*k := by unfold E; ring
    rw [he]
    unfold B C endpointCoefficient
    rw [mul_div_cancel_left₀ _ (by norm_num : (36:ℝ) ≠ 0)]
    apply mul_le_mul_of_nonneg_right _ hW.le
    have hCoef : E ≤ G+768*(1+10*G)^2+307200*Q+2*Real.sqrt (4320/Ξ) := by
      unfold E
      nlinarith only [hG,hQ,sq_nonneg (1+10*G)]
    exact (mul_le_mul_of_nonneg_left hk₇ hE).trans
      (mul_le_mul_of_nonneg_right hCoef (by positivity))
  have hPW : G*W+6*Flank.Chain.bound W G A 0 ≤ B := by
    unfold B C endpointCoefficient Flank.Chain.bound Flank.Chain.factor
    rw [mul_div_cancel_left₀ _ (by norm_num : (36:ℝ) ≠ 0)]
    norm_num only [pow_zero,mul_one]
    have hbase : G+768*(1+10*G)^2 ≤ (G+768*(1+10*G)^2)*((k:ℝ)^7) :=
      le_mul_of_one_le_right (by positivity) hkp
    have hMul : 307200*A ≤ 307200*(Q*(k:ℝ)^7) := mul_le_mul_of_nonneg_left hA (by norm_num)
    have h₀ : 0 ≤ (2*Real.sqrt (4320/Ξ))*((k:ℝ)^7) := by positivity
    have h := mul_le_mul_of_nonneg_right (add_le_add (add_le_add hbase hMul) h₀) hW.le
    nlinarith only [h]
  have hB : 0 < B := by dsimp [B]; positivity
  exact ⟨hB,hPW,hBR⟩

theorem center_endpoint_poly {D : Trial} {W G A Q Ξ : ℝ} {n k : ℕ} {q : Level}
    {d : Flank.Chain D W G} (h : d.Prices n A) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hΞ : 0 < Ξ)
    (hq : q ∈ Icc (d.l 0) (d.r 0)) (hqt : q < d.r 0)
    (hClock : Ξ/W^2 ≤ elapsedClock D q (d.r 0)) (hk : 2 ≤ k) (hp : 2*k ≤ n+2)
    (hA : A ≤ Q*(k:ℝ)^7) :
    let C := endpointCoefficient G Q Ξ
    MomentBound (law D) k (fun ω => Y D q ω/W) (C*(k:ℝ)^7) ∧
      replicaMoment D q W k ≤ (C*(k:ℝ)^7)^k := by
  let C := endpointCoefficient G Q Ξ
  let B := (C/36)*(k:ℝ)^7*W
  have hW := d.active
  obtain ⟨hB,hPW,hBR⟩ := endpoint_costs hW hG hQ hΞ hClock hk hA
  have hs := h.endpoint 0 hq (right_mem_Icc.mpr (d.frame 0).ordered) hqt hk hp hB hPW hBR W
  have he : |W⁻¹| *(36*B) = C*(k:ℝ)^7 := by
    unfold B
    rw [abs_of_nonneg (inv_nonneg.mpr hW.le)]
    field_simp
  rw [he] at hs
  exact hs

end
end SKSharp.LowerChain
