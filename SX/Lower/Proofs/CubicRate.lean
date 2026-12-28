module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

private theorem cubic_cap_pow (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    (Real.sqrt r)⁻¹ * r ^ 20 ≤ r ^ 3 := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt r := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr h0
  have hsr : r = s ^ 2 := by rw [hs, Real.sq_sqrt h0.le]
  have hs1 : s ≤ 1 := by nlinarith
  rw [← hs, hsr, inv_mul_le_iff₀ hs0]
  have e1 : (s ^ 2) ^ 20 = s ^ 40 := by ring
  have e2 : s * (s ^ 2) ^ 3 = s ^ 7 := by ring
  rw [e1, e2]
  exact pow_le_pow_of_le_one hs0.le hs1 (by norm_num)

private theorem expo_split (M q : ℕ) :
    (2:ℝ) ^ ((3 * M + 8) * q) = (2:ℝ) ^ (8 * q) * ((2:ℝ) ^ (M * q)) ^ 3 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

private theorem final_bound (a k v b p : ℝ) (c : ℕ) (ha : 1 ≤ a)
    (hb0 : 0 ≤ b) (hp0 : 0 ≤ p)
    (hk : k ≤ a) (hv : v ≤ a) (hb : b ≤ a) (hp : p ≤ a) (hc : 8 ≤ c) :
    (84 * k + 3 * v) * b * p + 96 * k ≤ (2:ℝ) ^ c * a ^ 3 := by
  have ha0 : 0 ≤ a := by linarith
  have hbp : b * p ≤ a * a := mul_le_mul hb hp hp0 ha0
  have h1 : (84 * k + 3 * v) * (b * p) ≤ (87 * a) * (a * a) :=
    mul_le_mul (by linarith) hbp (mul_nonneg hb0 hp0) (by linarith)
  have ha3 : a ≤ a ^ 3 := le_self_pow₀ ha (by norm_num)
  have h2 : (2:ℝ) ^ 8 ≤ (2:ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc
  have h3 : 0 ≤ a ^ 3 := pow_nonneg ha0 3
  have h4 : (2:ℝ) ^ 8 * a ^ 3 ≤ (2:ℝ) ^ c * a ^ 3 := mul_le_mul_of_nonneg_right h2 h3
  have e1 : (84 * k + 3 * v) * b * p = (84 * k + 3 * v) * (b * p) := by ring
  have e2 : (87 * a) * (a * a) = 87 * a ^ 3 := by ring
  have h5 : (84 * k + 3 * v) * b * p + 96 * k ≤ 256 * a ^ 3 := by
    linarith [h1, e1, e2, ha3, hk, h3]
  have h6 : (2:ℝ) ^ 8 = 256 := by norm_num
  rw [h6] at h4
  linarith [h4, h5]

private theorem price_bound_aux (q B D K V : ℕ) (hq : 1 ≤ q) :
    (84 * (2:ℝ) ^ (K * q) + 3 * (2:ℝ) ^ (V * q)) * (2:ℝ) ^ B * (2:ℝ) ^ (D * q)
      + 96 * (2:ℝ) ^ (K * q) ≤ (2:ℝ) ^ ((3 * (K + V + D + B) + 8) * q) := by
  have hk : (2:ℝ) ^ (K * q) ≤ (2:ℝ) ^ ((K + V + D + B) * q) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) le_rfl)
  have hv : (2:ℝ) ^ (V * q) ≤ (2:ℝ) ^ ((K + V + D + B) * q) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) le_rfl)
  have hp : (2:ℝ) ^ (D * q) ≤ (2:ℝ) ^ ((K + V + D + B) * q) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) le_rfl)
  have hb : (2:ℝ) ^ B ≤ (2:ℝ) ^ ((K + V + D + B) * q) :=
    pow_le_pow_right₀ (by norm_num)
      (by simpa using Nat.mul_le_mul (show B ≤ K + V + D + B by omega) hq)
  have ha : (1:ℝ) ≤ (2:ℝ) ^ ((K + V + D + B) * q) := one_le_pow₀ (by norm_num)
  have hb0 : (0:ℝ) ≤ (2:ℝ) ^ B := by positivity
  have hp0 : (0:ℝ) ≤ (2:ℝ) ^ (D * q) := by positivity
  have key := final_bound _ _ _ _ _ (8 * q) ha hb0 hp0 hk hv hb hp (by omega)
  rw [expo_split (K + V + D + B) q]
  exact key

private theorem price_bound (j B D K V : ℕ) :
    (84 * SKSharp.Sides.price j K + 3 * SKSharp.Sides.price j V) * (2:ℝ) ^ B
      * SKSharp.Sides.price j D + 96 * SKSharp.Sides.price j K
      ≤ SKSharp.Sides.price j (3 * (K + V + D + B) + 8) := by
  unfold SKSharp.Sides.price
  exact price_bound_aux ((j + 1) ^ 2) B D K V (Nat.one_le_pow _ _ (Nat.succ_pos j))

private theorem cubic_alg (U Y W R e K V pD D0 T b2 Cc : ℝ)
    (hK : 0 ≤ K) (hV : 0 ≤ V) (he : 0 ≤ e) (hT : 0 ≤ T) (hb2 : 0 ≤ b2)
    (hY : U * Y ≤ b2 * D0) (hW : U * W ≤ b2 * D0)
    (hcost : e * D0 ≤ pD * T) (hR : U * R ≤ T)
    (hfin : (84 * K + 3 * V) * b2 * pD + 96 * K ≤ Cc) :
    (e * 6 * (2 * (K * U)) + V * e * U) * (3 * Y) + K * (48 * U * e * W)
      + K * (96 * U * R) ≤ Cc * T := by
  have h1 : (e * 6 * (2 * (K * U)) + V * e * U) * (3 * Y)
      = (3 * (12 * K + V) * e) * (U * Y) := by ring
  have h2 : K * (48 * U * e * W) = (48 * K * e) * (U * W) := by ring
  have h3 : K * (96 * U * R) = (96 * K) * (U * R) := by ring
  have hc1 : 0 ≤ 3 * (12 * K + V) * e := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) he
  have hc2 : 0 ≤ 48 * K * e := mul_nonneg (mul_nonneg (by norm_num) hK) he
  have hc3 : 0 ≤ 96 * K := mul_nonneg (by norm_num) hK
  have hc4 : 0 ≤ (84 * K + 3 * V) * b2 := mul_nonneg (by linarith) hb2
  have hA : (3 * (12 * K + V) * e) * (U * Y) ≤ (3 * (12 * K + V) * e) * (b2 * D0) :=
    mul_le_mul_of_nonneg_left hY hc1
  have hB : (48 * K * e) * (U * W) ≤ (48 * K * e) * (b2 * D0) :=
    mul_le_mul_of_nonneg_left hW hc2
  have hC : (96 * K) * (U * R) ≤ (96 * K) * T := mul_le_mul_of_nonneg_left hR hc3
  have hD : ((84 * K + 3 * V) * b2) * (e * D0) ≤ ((84 * K + 3 * V) * b2) * (pD * T) :=
    mul_le_mul_of_nonneg_left hcost hc4
  have hE : (84 * K + 3 * V) * b2 * pD * T + 96 * K * T ≤ Cc * T := by
    have e3 : (84 * K + 3 * V) * b2 * pD * T + 96 * K * T
        = ((84 * K + 3 * V) * b2 * pD + 96 * K) * T := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right hfin hT
  have e4 : (3 * (12 * K + V) * e) * (b2 * D0) + (48 * K * e) * (b2 * D0)
      = ((84 * K + 3 * V) * b2) * (e * D0) := by ring
  have e5 : ((84 * K + 3 * V) * b2) * (pD * T) = (84 * K + 3 * V) * b2 * pD * T := by ring
  rw [h1, h2, h3]
  linarith [hA, hB, hC, hD, hE, e4, e5]

public theorem CubicRate : SKSharp.Low.CubicRateStatement := by
  intro P B D K V
  refine ⟨3 * (K + V + D + B) + 8, ?_⟩
  intro X H hbud j e he hcost
  have hr : 0 < X.r := SKSharp.radius_pos (n := X.n) (by have := X.hn; omega)
  have hr1 : X.r < 1 := by
    have h1 : X.r ^ 2 < 1 := by
      have h := X.ht.2
      rw [X.hρ] at h
      exact h
    nlinarith
  have hT : 0 ≤ X.r ^ 3 := pow_nonneg hr.le 3
  have hU : X.cubicCap * X.r ^ 20 ≤ X.r ^ 3 := cubic_cap_pow X.r hr hr1
  have hb2 : (0:ℝ) ≤ (2:ℝ) ^ B := by positivity
  have hfin := price_bound j B D K V
  have key := cubic_alg X.cubicCap X.cubicYoung _ (X.r ^ 20) e
    (SKSharp.Sides.price j K) (SKSharp.Sides.price j V) (SKSharp.Sides.price j D) _ (X.r ^ 3) _
    (SKSharp.Sides.price j (3 * (K + V + D + B) + 8))
    (SKSharp.Sides.price_pos j K).le (SKSharp.Sides.price_pos j V).le he hT hb2
    hbud.young hbud.change hcost hU hfin
  unfold SKSharp.Low.Sample.cubicCost
  exact key

end SKSharp.Lower.Proofs
