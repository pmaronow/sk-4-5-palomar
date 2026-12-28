module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

private lemma cube_dq_nonneg (R : ℝ) (hR : 1 ≤ R) :
    0 ≤ ((R+R+2)/Real.log 2+2)*(6*(1+R)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ (R+R+2)/Real.log 2 := div_nonneg (by linarith) hlog.le
  exact mul_nonneg (by linarith) (by linarith)

private lemma cube_coeff_nonneg (R : ℝ) (hR : 1 ≤ R) :
    0 ≤ SKSharp.EL.cubeCoeff R := by
  unfold SKSharp.EL.cubeCoeff
  have h1 : 0 ≤ 1 + R := by linarith
  have h2 : 0 ≤ 1 + 4*R := by linarith
  have h3 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h2) h1
  linarith

private lemma site_L_one_le (s : SKSharp.EL.Site) : 1 ≤ s.L := by
  show (1:ℝ) ≤ 1 + Real.log (2 + (s.D.N : ℝ))
  have h0 : (0:ℝ) ≤ (s.D.N : ℝ) := Nat.cast_nonneg _
  have h2 : (1:ℝ) ≤ 2 + (s.D.N : ℝ) := by linarith
  have := Real.log_nonneg h2
  linarith

private lemma cube_core (β ρ N L K R c d C E k : ℝ)
    (hβ : 0 < β) (hN : 0 < N) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hL : 1 ≤ L)
    (hK : 0 ≤ K) (hR : 1 ≤ R) (hc : 0 < c) (hd : 0 < d) (hC : 0 < C) (hE : 0 < E)
    (hkP : c + d + (R+1)*(3/2) ≤ k)
    (hkQ : 2*(C+E)*(β^2 + c*(K + (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ)) + d) ≤ k) :
    2*(C+E)*(N⁻¹ + (K + (((R+R+2)/Real.log 2+2)*(6*(1+R))*L^(R+1))^(3/2:ℝ))*(c*L^c/(N*(β^2*ρ)))
      + d*L^d/(N*(β^2*ρ))) ≤ k*L^k/(N*(β^2*ρ)) := by
  have hL0 : 0 < L := by linarith
  have hDq : 0 ≤ ((R+R+2)/Real.log 2+2)*(6*(1+R)) := cube_dq_nonneg R hR
  have hLog : (((R+R+2)/Real.log 2+2)*(6*(1+R))*L^(R+1))^(3/2:ℝ)
      = (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ) * L^((R+1)*(3/2)) := by
    rw [Real.mul_rpow hDq (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
  rw [hLog]
  have hG : 0 ≤ (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ) := Real.rpow_nonneg hDq _
  generalize (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ) = G at hG hkQ ⊢
  have hM : 0 < N*(β^2*ρ) := mul_pos hN (mul_pos (pow_pos hβ 2) hρ0)
  have hN0 : N ≠ 0 := hN.ne'
  have hPpos : 0 ≤ c + d + (R+1)*(3/2) := by linarith
  have hp1 : 1 ≤ L^(c + d + (R+1)*(3/2)) := Real.one_le_rpow hL hPpos
  have hp0 : 0 ≤ L^(c + d + (R+1)*(3/2)) := by linarith
  have hLc : L^c ≤ L^(c + d + (R+1)*(3/2)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLd : L^d ≤ L^(c + d + (R+1)*(3/2)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLw : L^((R+1)*(3/2)) * L^c ≤ L^(c + d + (R+1)*(3/2)) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLk : L^(c + d + (R+1)*(3/2)) ≤ L^k := Real.rpow_le_rpow_of_exponent_le hL hkP
  have h1 : c*L^c/(N*(β^2*ρ)) * (N*(β^2*ρ)) = c*L^c := div_mul_cancel₀ _ hM.ne'
  have h2 : d*L^d/(N*(β^2*ρ)) * (N*(β^2*ρ)) = d*L^d := div_mul_cancel₀ _ hM.ne'
  have h3 : N⁻¹ * (N*(β^2*ρ)) = β^2*ρ := inv_mul_cancel_left₀ hN0 _
  have hsimp : (N⁻¹ + (K + G*L^((R+1)*(3/2)))*(c*L^c/(N*(β^2*ρ)))
      + d*L^d/(N*(β^2*ρ))) * (N*(β^2*ρ))
      = β^2*ρ + (K + G*L^((R+1)*(3/2)))*(c*L^c) + d*L^d := by
    calc _ = N⁻¹ * (N*(β^2*ρ))
          + (K + G*L^((R+1)*(3/2))) * (c*L^c/(N*(β^2*ρ)) * (N*(β^2*ρ)))
          + d*L^d/(N*(β^2*ρ)) * (N*(β^2*ρ)) := by ring
      _ = _ := by rw [h1, h2, h3]
  have hT : β^2*ρ + (K + G*L^((R+1)*(3/2)))*(c*L^c) + d*L^d
      ≤ (β^2 + c*(K + G) + d) * L^(c + d + (R+1)*(3/2)) := by
    have ha : 0 ≤ β^2 * (L^(c + d + (R+1)*(3/2)) - 1) :=
      mul_nonneg (sq_nonneg β) (by linarith)
    have hb : 0 ≤ β^2 * (1 - ρ) := mul_nonneg (sq_nonneg β) (by linarith)
    have hc' : 0 ≤ (K*c) * (L^(c + d + (R+1)*(3/2)) - L^c) :=
      mul_nonneg (mul_nonneg hK hc.le) (by linarith)
    have hd' : 0 ≤ (G*c) * (L^(c + d + (R+1)*(3/2)) - L^((R+1)*(3/2)) * L^c) :=
      mul_nonneg (mul_nonneg hG hc.le) (by linarith)
    have he : 0 ≤ d * (L^(c + d + (R+1)*(3/2)) - L^d) :=
      mul_nonneg hd.le (by linarith)
    nlinarith [ha, hb, hc', hd', he]
  have hA : 0 ≤ 2*(C+E) := by linarith
  rw [le_div_iff₀ hM, mul_assoc, hsimp]
  calc 2*(C+E)*(β^2*ρ + (K + G*L^((R+1)*(3/2)))*(c*L^c) + d*L^d)
      ≤ 2*(C+E)*((β^2 + c*(K + G) + d) * L^(c + d + (R+1)*(3/2))) :=
        mul_le_mul_of_nonneg_left hT hA
    _ = (2*(C+E)*(β^2 + c*(K + G) + d)) * L^(c + d + (R+1)*(3/2)) := by ring
    _ ≤ k * L^(c + d + (R+1)*(3/2)) := mul_le_mul_of_nonneg_right hkQ hp0
    _ ≤ k * L^k := mul_le_mul_of_nonneg_left hLk (by linarith)

public theorem CubicScale : SKSharp.EL.CubicScaleStatement := by
  unfold SKSharp.EL.CubicScaleStatement
  intro β R hβ hR c d C E hc hd hC hE
  have hK : 0 ≤ SKSharp.EL.cubeCoeff R := cube_coeff_nonneg R hR
  have hDq := cube_dq_nonneg R hR
  have hG : 0 ≤ (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ) := Real.rpow_nonneg hDq _
  have hQ0 : 0 ≤ β^2 + c*(SKSharp.EL.cubeCoeff R
      + (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ)) + d := by
    have := mul_nonneg hc.le (add_nonneg hK hG)
    nlinarith [sq_nonneg β]
  have hP : 0 ≤ c + d + (R+1)*(3/2) := by linarith
  have hA : 0 ≤ 2*(C+E)*(β^2 + c*(SKSharp.EL.cubeCoeff R
      + (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ)) + d) :=
    mul_nonneg (by linarith) hQ0
  refine ⟨2*(C+E)*(β^2 + c*(SKSharp.EL.cubeCoeff R
      + (((R+R+2)/Real.log 2+2)*(6*(1+R)))^(3/2:ℝ)) + d) + (c + d + (R+1)*(3/2)) + 1,
    by linarith, ?_⟩
  intro s hs
  have hMeq : SKSharp.EL.Site.M s = ((s.D.N : ℕ) : ℝ) * (s.D.β^2 * s.D.ρ) := rfl
  simp only [SKSharp.EL.cubeBudgetAt, SKSharp.EL.cubeLog, SKSharp.EL.rate]
  rw [hMeq, hs]
  have hβ0 : 0 < β := by linarith
  have hNpos : (0:ℝ) < ((s.D.N : ℕ) : ℝ) := by exact_mod_cast s.D.positiveSize
  exact cube_core β s.D.ρ ((s.D.N : ℕ) : ℝ) s.L (SKSharp.EL.cubeCoeff R) R c d C E _
    hβ0 hNpos s.time.1 s.time.2 (site_L_one_le s) hK hR hc hd hC hE
    (by linarith) (by linarith)

end SKSharp.EarlyLong.Proofs
