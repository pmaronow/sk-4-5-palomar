module
public import SX.Short.Statements.Budget

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter

private theorem rpow_nat_mul_aux (x : ℝ) (hx : 0 ≤ x) (c : ℝ) (k : ℕ) :
    (x ^ c) ^ k = x ^ (c * (k : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private theorem cube_inj_aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 3 = y ^ 3) :
    x = y :=
  (pow_left_inj₀ hx hy (by norm_num)).1 h

private theorem cube_neg_third_aux (x : ℝ) (hx : 0 < x) :
    (x ^ (-(1/3 : ℝ))) ^ 3 = x⁻¹ := by
  rw [rpow_nat_mul_aux x hx.le]
  norm_num [Real.rpow_neg_one]

private theorem sq_neg_third_aux (x : ℝ) (hx : 0 < x) :
    (x ^ (-(1/3 : ℝ))) ^ 2 = x ^ (-(2/3 : ℝ)) := by
  rw [rpow_nat_mul_aux x hx.le]
  congr 1
  norm_num

private theorem alg_identity_aux (e n β ρ : ℝ) (he : 0 < e) (hn : 0 < n) (hβ : 0 < β)
    (hρ : 0 < ρ) (h5 : e ^ 5 = n⁻¹) :
    (β⁻¹) ^ 2 * (ρ / e ^ 2)⁻¹ * e ^ 3 = (n * (β ^ 2 * ρ))⁻¹ := by
  have hNe : n = (e ^ 5)⁻¹ := by rw [h5, inv_inv]
  subst hNe
  have he0 : e ≠ 0 := he.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  field_simp

private theorem clock_alg_aux (e n β ρ : ℝ) (he : 0 < e) (hn : 0 < n) (hβ : 0 < β)
    (hρ : 0 < ρ) (h5 : e ^ 5 = n⁻¹) :
    (n * (β ^ 2 * ρ)) ^ (-(2/3 : ℝ)) =
      (β ^ (-(1/3 : ℝ))) ^ 4 * (e * (ρ / e ^ 2) ^ (-(1/3 : ℝ))) ^ 2 := by
  have hM0 : 0 < n * (β ^ 2 * ρ) := mul_pos hn (mul_pos (pow_pos hβ 2) hρ)
  have hA0 : 0 < ρ / e ^ 2 := div_pos hρ (pow_pos he 2)
  have hb0 : 0 < β ^ (-(1/3 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have ha0 : 0 < (ρ / e ^ 2) ^ (-(1/3 : ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hm0 : 0 < (n * (β ^ 2 * ρ)) ^ (-(1/3 : ℝ)) := Real.rpow_pos_of_pos hM0 _
  have hL0 : 0 < (β ^ (-(1/3 : ℝ))) ^ 2 * (ρ / e ^ 2) ^ (-(1/3 : ℝ)) * e :=
    mul_pos (mul_pos (pow_pos hb0 2) ha0) he
  have hmL : (n * (β ^ 2 * ρ)) ^ (-(1/3 : ℝ)) =
      (β ^ (-(1/3 : ℝ))) ^ 2 * (ρ / e ^ 2) ^ (-(1/3 : ℝ)) * e := by
    apply cube_inj_aux _ _ hm0.le hL0.le
    rw [cube_neg_third_aux _ hM0,
      show ((β ^ (-(1/3 : ℝ))) ^ 2 * (ρ / e ^ 2) ^ (-(1/3 : ℝ)) * e) ^ 3
        = ((β ^ (-(1/3 : ℝ))) ^ 3) ^ 2 * ((ρ / e ^ 2) ^ (-(1/3 : ℝ))) ^ 3 * e ^ 3 by ring,
      cube_neg_third_aux β hβ, cube_neg_third_aux _ hA0]
    exact (alg_identity_aux e n β ρ he hn hβ hρ h5).symm
  rw [← sq_neg_third_aux _ hM0, hmL]
  ring

private theorem clock_identity_aux (n : ℕ) (β ρ : ℝ) (hn : 0 < n) (hβ : 0 < β)
    (hρ : 0 < ρ) :
    (SKUpper.clockMass n β ρ) ^ (-(2/3 : ℝ)) =
      (β ^ (-(1/3 : ℝ))) ^ 4 *
        (SKSharp.radius n * (ρ / SKUpper.hardStart n) ^ (-(1/3 : ℝ))) ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : 0 < SKSharp.radius n := SKSharp.radius_pos hn
  have hhs : SKUpper.hardStart n = (SKSharp.radius n) ^ 2 := rfl
  have h5 : (SKSharp.radius n) ^ 5 = (n : ℝ)⁻¹ := by
    unfold SKSharp.radius
    rw [rpow_nat_mul_aux _ hnR.le]
    norm_num [Real.rpow_neg_one]
  have hM : SKUpper.clockMass n β ρ = (n : ℝ) * (β ^ 2 * ρ) := rfl
  rw [hhs, hM]
  exact clock_alg_aux (SKSharp.radius n) (n : ℝ) β ρ he hnR hβ hρ h5

public theorem ShortVarianceScale : SKSharp.ShortVarianceScaleStatement := by
  unfold SKSharp.ShortVarianceScaleStatement SKSharp.ShortDefectStatement
    SKSharp.ShortFrequently
  intro hRate s
  obtain ⟨H, _hH, hev⟩ := hRate s.beta
  have hβpos : 0 < s.β := by linarith [s.beta]
  refine Filter.eventually_atTop.2
    ⟨⌈H * (s.β ^ (-(1/3 : ℝ))) ^ 4⌉₊, fun k hk => ?_⟩
  filter_upwards [hev] with n hn
  intro x _ _
  show SKSharp.ShortCase.global x k
  unfold SKSharp.ShortCase.global
  have hn0 : 0 < n := by
    have := x.size
    omega
  obtain ⟨hNO, hβO, hρO, -⟩ := x.time
  have hN : x.D.N = n := hNO
  have hβD : x.D.β = s.β := hβO
  have hρD : x.D.ρ = x.ρ := hρO
  have hhs : 0 < SKUpper.hardStart n := by
    have hr : SKUpper.hardStart n = (SKSharp.radius n) ^ 2 := rfl
    rw [hr]
    exact pow_pos (SKSharp.radius_pos hn0) 2
  have hρx : 0 < x.ρ := lt_of_lt_of_le hhs x.hρ
  have hρpos : 0 < x.D.ρ := by
    rw [hρD]
    exact hρx
  refine ⟨SKSharp.replicaVariance_integrable x.D hρpos, ?_⟩
  have hb : SKSharp.shortFreeVariance x.D ≤
      H * (SKUpper.clockMass x.D.N x.D.β x.D.ρ) ^ (-(2/3 : ℝ)) :=
    hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
  rw [hN, hβD, hρD] at hb
  have hstar : x.star = SKSharp.radius n * (x.ρ / SKUpper.hardStart n) ^ (-(1/3 : ℝ)) := by
    show SKSharp.radius x.D.N * (x.D.ρ / SKUpper.hardStart x.D.N) ^ (-(1/3 : ℝ)) = _
    rw [hN, hρD]
  have key : (SKUpper.clockMass n s.β x.ρ) ^ (-(2/3 : ℝ)) =
      (s.β ^ (-(1/3 : ℝ))) ^ 4 * x.star ^ 2 := by
    rw [hstar]
    exact clock_identity_aux n s.β x.ρ hn0 hβpos hρx
  have hK : H * (s.β ^ (-(1/3 : ℝ))) ^ 4 ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil (H * (s.β ^ (-(1/3 : ℝ))) ^ 4)) (by exact_mod_cast hk)
  calc SKSharp.shortFreeVariance x.D
      ≤ H * (SKUpper.clockMass n s.β x.ρ) ^ (-(2/3 : ℝ)) := hb
    _ = (H * (s.β ^ (-(1/3 : ℝ))) ^ 4) * x.star ^ 2 := by rw [key]; ring
    _ ≤ (k : ℝ) * x.star ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)

end SKSharp.Short.Proofs
