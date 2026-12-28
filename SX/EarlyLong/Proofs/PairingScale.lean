module
public import SX.EarlyLong.Statements.Pairing

namespace SKSharp.EarlyLong.Proofs

private theorem logSize_one_le' (N : ℕ) : 1 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have : (0:ℝ) ≤ Real.log (2 + (N:ℝ)) := Real.log_nonneg (by linarith)
  linarith

private theorem floor_bound (β : ℝ) (hβ : 1 < β) (s : SKSharp.EL.Site)
    (hs : s.D.s = SKUpper.scheduledFloor s.D.N β) :
    0 ≤ -Real.log s.D.s ∧
      -Real.log s.D.s ≤ (4/25 + Real.log β) * SKUpper.logSize s.D.N := by
  have h1N : 1 ≤ s.D.N := s.D.positiveSize
  have hN1 : (1:ℝ) ≤ (s.D.N : ℝ) := by exact_mod_cast h1N
  have hN0 : (0:ℝ) < (s.D.N : ℝ) := by linarith
  have hβpos : (0:ℝ) < β := by linarith
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hlogN : 0 ≤ Real.log (s.D.N : ℝ) := Real.log_nonneg hN1
  have hlog : Real.log s.D.s = -(4/25) * Real.log (s.D.N : ℝ) - Real.log β := by
    rw [hs]
    unfold SKUpper.scheduledFloor SKUpper.scheduledTilt
    rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' hβpos.ne', Real.log_rpow hN0]
  have hlogN_le : Real.log (s.D.N : ℝ) ≤ Real.log (2 + (s.D.N : ℝ)) :=
    Real.log_le_log hN0 (by linarith)
  have hL1 : 1 ≤ SKUpper.logSize s.D.N := logSize_one_le' s.D.N
  have hLdef : SKUpper.logSize s.D.N = 1 + Real.log (2 + (s.D.N : ℝ)) := rfl
  have hLge : Real.log (s.D.N : ℝ) ≤ SKUpper.logSize s.D.N := by
    rw [hLdef]; linarith
  have hβL : Real.log β * 1 ≤ Real.log β * SKUpper.logSize s.D.N :=
    mul_le_mul_of_nonneg_left hL1 hlogβ.le
  have hsplit : (4/25 + Real.log β) * SKUpper.logSize s.D.N
      = 4/25 * SKUpper.logSize s.D.N + Real.log β * SKUpper.logSize s.D.N := by ring
  have h4 : 4/25 * Real.log (s.D.N : ℝ) ≤ 4/25 * SKUpper.logSize s.D.N := by
    linarith
  constructor
  · linarith
  · linarith

private theorem key_real (A F c k L x M : ℝ) (hA : 0 < A) (hF : 0 ≤ F)
    (hL : 1 ≤ L) (hc1 : 1 ≤ c) (hcAF : A * F ≤ c) (hck : k + 1 ≤ c)
    (hQ : 128 * F + 8 * (A * F) ^ 2 ≤ c * c) (hx0 : 0 ≤ x) (hxF : x ≤ F * L)
    (hM : 0 < M) :
    A * L ^ k * x / Real.sqrt M ≤ c * L ^ c / Real.sqrt M ∧
      2 * (64 * x / M) + 8 * (A * L ^ k * x / Real.sqrt M) ^ 2
        ≤ (c * L ^ c / Real.sqrt M) ^ 2 := by
  have hL0 : (0:ℝ) < L := by linarith
  have hR0 : 0 ≤ L ^ k := Real.rpow_nonneg hL0.le k
  have hP : L ≤ L ^ c := by
    have h := Real.rpow_le_rpow_of_exponent_le hL (show (1:ℝ) ≤ c by linarith)
    rwa [Real.rpow_one] at h
  have hRL : L ^ k * L ≤ L ^ c := by
    rw [← Real.rpow_add_one hL0.ne' k]
    exact Real.rpow_le_rpow_of_exponent_le hL hck
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hAF0 : 0 ≤ A * F := mul_nonneg hA.le hF
  have hP1 : 1 ≤ L ^ c := le_trans hL hP
  have hP0 : 0 ≤ L ^ c := by linarith
  have hy0 : 0 ≤ A * L ^ k * x := mul_nonneg (mul_nonneg hA.le hR0) hx0
  have hy : A * L ^ k * x ≤ (A * F) * L ^ c := by
    calc A * L ^ k * x ≤ A * L ^ k * (F * L) :=
          mul_le_mul_of_nonneg_left hxF (mul_nonneg hA.le hR0)
      _ = (A * F) * (L ^ k * L) := by ring
      _ ≤ (A * F) * L ^ c := mul_le_mul_of_nonneg_left hRL hAF0
  have hyy : (A * L ^ k * x) * (A * L ^ k * x) ≤ ((A * F) * L ^ c) * ((A * F) * L ^ c) :=
    mul_le_mul hy hy hy0 (mul_nonneg hAF0 hP0)
  have hPP : L ^ c ≤ (L ^ c) * (L ^ c) := by nlinarith [hP1, hP0]
  have hxP : x ≤ F * ((L ^ c) * (L ^ c)) := by
    have h1 : F * L ≤ F * L ^ c := mul_le_mul_of_nonneg_left hP hF
    have h2 : F * L ^ c ≤ F * ((L ^ c) * (L ^ c)) := mul_le_mul_of_nonneg_left hPP hF
    linarith
  have hK1 : A * L ^ k * x ≤ c * L ^ c := by
    calc A * L ^ k * x ≤ (A * F) * L ^ c := hy
      _ ≤ c * L ^ c := mul_le_mul_of_nonneg_right hcAF hP0
  have hK2 : 128 * x + 8 * (A * L ^ k * x) ^ 2 ≤ (c * c) * ((L ^ c) * (L ^ c)) := by
    have h1 : 128 * x ≤ 128 * (F * ((L ^ c) * (L ^ c))) := by linarith
    have h2 : (A * L ^ k * x) ^ 2 ≤ ((A * F) * L ^ c) ^ 2 := by
      rw [sq, sq]; exact hyy
    have h2' : 8 * (A * L ^ k * x) ^ 2 ≤ 8 * ((A * F) * L ^ c) ^ 2 := by linarith
    have h3 : (128 * F + 8 * (A * F) ^ 2) * ((L ^ c) * (L ^ c))
        ≤ (c * c) * ((L ^ c) * (L ^ c)) :=
      mul_le_mul_of_nonneg_right hQ (mul_nonneg hP0 hP0)
    have h4 : 8 * ((A * F) * L ^ c) ^ 2 + 128 * (F * ((L ^ c) * (L ^ c)))
        = (128 * F + 8 * (A * F) ^ 2) * ((L ^ c) * (L ^ c)) := by ring
    linarith
  constructor
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hK1 (inv_nonneg.mpr hsM.le)
  · have e1 : 2 * (64 * x / M) + 8 * (A * L ^ k * x / Real.sqrt M) ^ 2
        = (128 * x + 8 * (A * L ^ k * x) ^ 2) / M := by
      rw [div_pow, Real.sq_sqrt hM.le]; ring
    have e2 : (c * L ^ c / Real.sqrt M) ^ 2 = (c * c) * ((L ^ c) * (L ^ c)) / M := by
      rw [div_pow, Real.sq_sqrt hM.le]; ring
    rw [e1, e2, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hK2 (inv_nonneg.mpr hM.le)

public theorem PairingScale : SKSharp.EL.PairingScaleStatement := by
  intro β hβ A k hA hk
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 4/25 + Real.log β := ⟨_, rfl⟩
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hF0 : 0 ≤ F := by rw [hF]; linarith
  have hAF : 0 ≤ A * F := mul_nonneg hA.le hF0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 128 * F + 8 * (A * F) ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have := sq_nonneg (A * F)
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + k + A * F + Real.sqrt Q := ⟨_, rfl⟩
  have hsq0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hcAF : A * F ≤ c := by rw [hc]; linarith
  have hck : k + 1 ≤ c := by rw [hc]; linarith
  have hc0 : 0 ≤ c := by linarith
  have hsqc : Real.sqrt Q ≤ c := by rw [hc]; linarith
  have hQc : 128 * F + 8 * (A * F) ^ 2 ≤ c * c := by
    rw [← hQ]
    have h1 : Real.sqrt Q * Real.sqrt Q ≤ c * c := mul_le_mul hsqc hsqc hsq0 hc0
    rwa [Real.mul_self_sqrt hQ0] at h1
  refine ⟨c, hc1, fun s hs => ?_⟩
  have hM : 0 < s.M := by
    show 0 < SKUpper.clockMass s.D.N s.D.β s.D.ρ
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_pos (Nat.cast_pos.mpr s.D.positiveSize)
      (mul_pos (pow_pos s.D.positiveBeta 2) s.time.1)
  have hL : 1 ≤ s.L := logSize_one_le' s.D.N
  obtain ⟨hx0, hxL⟩ := floor_bound β hβ s hs
  have hxF : -Real.log s.D.s ≤ F * s.L := by
    rw [hF]; exact hxL
  unfold SKSharp.EL.rootCap SKSharp.EL.rate
  exact key_real A F c k s.L (-Real.log s.D.s) s.M hA hF0 hL hc1 hcAF hck hQc hx0 hxF hM

end SKSharp.EarlyLong.Proofs
