module
public import SX.Lower.Statements.Start
public import EnergyThermalSignedMoments

namespace SKSharp.Lower.Proofs

open Filter

private theorem fits_of_le {r η : ℝ} {d j : ℕ}
    (h : SKSharp.Sides.Fits r d η) (hj : j ≤ d) : SKSharp.Sides.Fits r j η :=
  ⟨h.1, fun i hi => h.2 i (hi.trans hj)⟩

private theorem real_le_two_pow {H : ℝ} {K : ℕ} (hK : ⌈H⌉₊ ≤ K) : H ≤ (2:ℝ)^K := by
  have h1 : H ≤ (⌈H⌉₊ : ℝ) := Nat.le_ceil H
  have h2 : (⌈H⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h3 : (K : ℝ) ≤ (2:ℝ)^K := by exact_mod_cast (Nat.lt_two_pow_self).le
  linarith

private theorem moment_le {H : ℝ} {K : ℕ} (hH : 0 < H) (hHK : H ≤ (2:ℝ)^K) (k : ℕ) :
    (H * (k:ℝ)^7)^k ≤ ((2:ℝ)^K * (k:ℝ)^7)^k :=
  pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hHK (by positivity)) k

public theorem Local : SKSharp.Low.LocalStatement := by
  unfold SKSharp.Low.LocalStatement
  intro hD
  unfold SKSharp.Low.Large
  intro P
  have hη : 0 < P.η := by
    have := P.J.width
    unfold SKSharp.Low.Parameters.η
    apply div_pos <;> linarith
  obtain ⟨H, hH, hMom⟩ := SKSharp.Energy.signedStageMoments_eventually P.hβ P.J hη
  refine ⟨⌈H⌉₊, fun K hK => ?_⟩
  have hHK : H ≤ (2:ℝ)^K := real_le_two_pow hK
  have hA := hD P
  unfold SKSharp.Low.Along at hA ⊢
  filter_upwards [hA, eventually_ge_atTop (1:ℝ)] with b hbA hb1
  filter_upwards [hbA, hMom] with n hnA hnM
  intro X hXb hXn
  obtain ⟨-, -, -, hFit, -, B, M, hDes⟩ := hnA X hXb hXn
  have hb : 1 ≤ X.b := by rw [hXb]; exact hb1
  rw [← hXn] at hnM
  intro j hj u w hStage x hx k hk
  have key := hnM X.b hb hDes X.formula X.hN X.hρ X.hs (fits_of_le hFit hj) hx hStage k hk
  exact key.1.trans (moment_le hH hHK k)

end SKSharp.Lower.Proofs
