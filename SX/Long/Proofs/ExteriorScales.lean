module
public import SX.Long.Statements.ExteriorData

namespace SKSharp.Long.Proofs

private lemma le_of_logs {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (h : Real.log X ≤ Real.log Y) : X ≤ Y :=
  (Real.log_le_log_iff hX hY).1 h

private lemma cost_core {H M s v u Δ P F r A β : ℝ}
    (hH0 : 0 < H) (hM0 : 0 < M) (hs0 : 0 < s) (hv0 : 0 < v) (hu0 : 0 < u)
    (hr0 : 0 < r) (hA0 : 0 < A) (hF0 : 0 < F) (hF1 : 1 ≤ F)
    (hPb : P ≤ F * M ^ (-(2/3:ℝ))) (hΔb : Δ ≤ F * M ^ (-(2/15:ℝ)))
    (hlH : Real.log H = Real.log r + 1/250 * Real.log A)
    (hlM : Real.log M = 2 * Real.log β + Real.log A - 3 * Real.log r)
    (hlu : Real.log u = 1/10 * Real.log r)
    (hls : Real.log s = 4/5 * Real.log r - Real.log β)
    (hlv : -(501/500) * Real.log A ≤ Real.log v)
    (hA1 : 0 ≤ Real.log A) (hAr : Real.log A ≤ -(7/6) * Real.log r)
    (hβ1 : 0 < Real.log β) :
    H ^ 2 * P + H ^ 2 / (M * s) + H / M + H / (M * v) * (v + Δ + u + Real.sqrt (H / u))
      ≤ 7 * (F * (r ^ 4 * A ^ (-(3/100:ℝ)))) := by
  have hM2 : 0 < M ^ (-(2/3:ℝ)) := Real.rpow_pos_of_pos hM0 _
  have hM15 : 0 < M ^ (-(2/15:ℝ)) := Real.rpow_pos_of_pos hM0 _
  have hA3 : 0 < A ^ (-(3/100:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hr4 : 0 < r ^ 4 := pow_pos hr0 4
  have hH2 : 0 < H ^ 2 := pow_pos hH0 2
  have hQ0 : 0 < r ^ 4 * A ^ (-(3/100:ℝ)) := mul_pos hr4 hA3
  have hFQ : 0 < F * (r ^ 4 * A ^ (-(3/100:ℝ))) := mul_pos hF0 hQ0
  have hMv : 0 < M * v := mul_pos hM0 hv0
  have hMs : 0 < M * s := mul_pos hM0 hs0
  have hG : 0 < H / (M * v) := div_pos hH0 hMv
  have hHu : 0 < H / u := div_pos hH0 hu0
  have hsq : 0 < Real.sqrt (H / u) := Real.sqrt_pos.2 hHu
  have hlQ : Real.log (r ^ 4 * A ^ (-(3/100:ℝ))) = 4 * Real.log r - 3/100 * Real.log A := by
    rw [Real.log_mul hr4.ne' hA3.ne', Real.log_pow, Real.log_rpow hA0]
    push_cast
    ring
  have hl_H2 : Real.log (H ^ 2) = 2 * Real.log H := by
    simp [Real.log_pow]
  have hl_G : Real.log (H / (M * v)) = Real.log H - (Real.log M + Real.log v) := by
    rw [Real.log_div hH0.ne' hMv.ne', Real.log_mul hM0.ne' hv0.ne']
  have hQF : r ^ 4 * A ^ (-(3/100:ℝ)) ≤ F * (r ^ 4 * A ^ (-(3/100:ℝ))) :=
    le_mul_of_one_le_left hQ0.le hF1
  have b1 : H ^ 2 * (F * M ^ (-(2/3:ℝ))) ≤ F * (r ^ 4 * A ^ (-(3/100:ℝ))) := by
    apply le_of_logs (mul_pos hH2 (mul_pos hF0 hM2)) hFQ
    rw [Real.log_mul hH2.ne' (mul_pos hF0 hM2).ne', hl_H2, Real.log_mul hF0.ne' hM2.ne',
      Real.log_rpow hM0, Real.log_mul hF0.ne' hQ0.ne', hlQ]
    linarith
  have b2 : H ^ 2 / (M * s) ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := by
    apply le_of_logs (div_pos hH2 hMs) hQ0
    rw [Real.log_div hH2.ne' hMs.ne', hl_H2, Real.log_mul hM0.ne' hs0.ne', hlQ]
    linarith
  have b3 : H / M ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := by
    apply le_of_logs (div_pos hH0 hM0) hQ0
    rw [Real.log_div hH0.ne' hM0.ne', hlQ]
    linarith
  have b4 : H / (M * v) * Δ ≤ F * (r ^ 4 * A ^ (-(3/100:ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hΔb hG.le).trans ?_
    apply le_of_logs (mul_pos hG (mul_pos hF0 hM15)) hFQ
    rw [Real.log_mul hG.ne' (mul_pos hF0 hM15).ne', Real.log_mul hF0.ne' hM15.ne',
      Real.log_rpow hM0, hl_G, Real.log_mul hF0.ne' hQ0.ne', hlQ]
    linarith
  have b5 : H / (M * v) * u ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := by
    apply le_of_logs (mul_pos hG hu0) hQ0
    rw [Real.log_mul hG.ne' hu0.ne', hl_G, hlQ, hlu]
    linarith
  have b6 : H / (M * v) * Real.sqrt (H / u) ≤ r ^ 4 * A ^ (-(3/100:ℝ)) := by
    apply le_of_logs (mul_pos hG hsq) hQ0
    rw [Real.log_mul hG.ne' hsq.ne', Real.log_sqrt hHu.le, Real.log_div hH0.ne' hu0.ne',
      hl_G, hlQ]
    linarith
  have ev : H / (M * v) * v = H / M := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hMv.ne' hM0.ne']
    ring
  have hsplit : H / (M * v) * (v + Δ + u + Real.sqrt (H / u))
      = H / M + (H / (M * v) * Δ + H / (M * v) * u + H / (M * v) * Real.sqrt (H / u)) := by
    calc H / (M * v) * (v + Δ + u + Real.sqrt (H / u))
        = H / (M * v) * v + H / (M * v) * Δ + H / (M * v) * u
          + H / (M * v) * Real.sqrt (H / u) := by ring
      _ = H / M + (H / (M * v) * Δ + H / (M * v) * u + H / (M * v) * Real.sqrt (H / u)) := by
          rw [ev]; ring
  have hP' : H ^ 2 * P ≤ H ^ 2 * (F * M ^ (-(2/3:ℝ))) :=
    mul_le_mul_of_nonneg_left hPb hH2.le
  rw [hsplit]
  linarith [hP', b1, b2, b3, b4, b5, b6, hQF]

private lemma log_bound_R {R N : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) :
    (1 + Real.log (2 + N)) ^ R ≤ (80 * R) ^ R * N ^ (1/20:ℝ) := by
  have hR0 : 0 < R := by linarith
  have hRne : R ≠ 0 := hR0.ne'
  have hN0 : 0 < N := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (20 * R) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos one_pos (by linarith)
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by linarith)]
    linarith
  have hεR : ε * R = 1/20 := by
    rw [hε]
    field_simp
  have hinv : ε⁻¹ = 20 * R := by
    rw [hε, one_div, inv_inv]
  have hlog : Real.log (2 + N) ≤ (2 + N) ^ ε / ε :=
    Real.log_le_rpow_div (by linarith) hε0
  have h3 : (3:ℝ) ^ ε ≤ 3 := by
    calc (3:ℝ) ^ ε ≤ (3:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
      _ = 3 := Real.rpow_one 3
  have hNε : 1 ≤ N ^ ε := Real.one_le_rpow hN hε0.le
  have hNε0 : 0 ≤ N ^ ε := by linarith
  have h2N : (2 + N) ^ ε ≤ 3 * N ^ ε := by
    have h1 : (2 + N) ^ ε ≤ (3 * N) ^ ε :=
      Real.rpow_le_rpow (by linarith) (by linarith) hε0.le
    rw [Real.mul_rpow (show (0:ℝ) ≤ 3 by norm_num) hN0.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hNε0)
  have hdiv : (2 + N) ^ ε / ε ≤ 60 * R * N ^ ε := by
    rw [div_eq_mul_inv, hinv]
    have := mul_le_mul_of_nonneg_right h2N (show (0:ℝ) ≤ 20 * R by linarith)
    linarith
  have hRN : 1 ≤ R * N ^ ε := by nlinarith
  have hL : 1 + Real.log (2 + N) ≤ 80 * R * N ^ ε := by linarith
  have hL0 : 0 ≤ 1 + Real.log (2 + N) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + N by linarith)
    linarith
  calc (1 + Real.log (2 + N)) ^ R ≤ (80 * R * N ^ ε) ^ R := Real.rpow_le_rpow hL0 hL hR0.le
    _ = (80 * R) ^ R * N ^ (1/20:ℝ) := by
      rw [Real.mul_rpow (show (0:ℝ) ≤ 80 * R by linarith) hNε0, ← Real.rpow_mul hN0.le, hεR]

private lemma row_setup (d : SKSharp.Long.Row) (hR : 1 ≤ d.R) (hβ : 1 < d.β) :
    0 < d.M ∧ 0 < d.v ∧ 0 < d.H ∧ 0 < SKSharp.Long.Exterior.uScale d ∧
      0 ≤ d.Δ ∧ 0 ≤ SKUpper.paddedDefect d.D ∧ d.H ≤ SKSharp.Long.Exterior.uScale d ∧
      0 ≤ d.H ^ 2 * SKUpper.paddedDefect d.D + d.H ^ 2 / (d.M * d.D.s) + d.H / d.M
        + d.H / (d.M * d.v) * (d.v + d.Δ + SKSharp.Long.Exterior.uScale d
          + Real.sqrt (d.H / SKSharp.Long.Exterior.uScale d)) ∧
      d.H ^ 2 * SKUpper.paddedDefect d.D + d.H ^ 2 / (d.M * d.D.s) + d.H / d.M
        + d.H / (d.M * d.v) * (d.v + d.Δ + SKSharp.Long.Exterior.uScale d
          + Real.sqrt (d.H / SKSharp.Long.Exterior.uScale d))
        ≤ 7 * (d.R * SKUpper.logSize d.D.N ^ d.R * (d.r ^ 4 * d.A ^ (-(3/100:ℝ)))) := by
  have hR0 : 0 < d.R := by linarith
  have hβD : 1 < d.D.β := by rw [d.hDB]; exact hβ
  have hβpos : 0 < d.D.β := by linarith
  have hβd0 : 0 < d.β := by linarith
  have hN1' : 1 ≤ d.D.N := d.D.positiveSize
  have hN1 : (1:ℝ) ≤ (d.D.N : ℝ) := by exact_mod_cast hN1'
  have hN0 : (0:ℝ) < (d.D.N : ℝ) := by linarith
  have hρ : 0 < d.D.ρ := d.ht.1
  have hT1 : SKUpper.hardStart d.D.N ≤ d.D.ρ := d.geo.time.1
  have hT2 : d.D.ρ ≤ SKUpper.stableStart d.D.N := d.geo.time.2.1
  have hfl : d.D.s = SKUpper.scheduledFloor d.D.N d.β := d.geo.floor_eq
  have hv_lb : (d.D.ρ / SKUpper.hardStart d.D.N) ^ (-(501/500:ℝ)) ≤ d.v :=
    d.geo.scales.2.1
  have hcmp : SKUpper.paddedDefect d.D ≤ d.R * SKUpper.logSize d.D.N ^ d.R *
      SKUpper.clockMass d.D.N d.D.β d.D.ρ ^ (-(2/3:ℝ)) := d.geo.comparison.1
  have hΔb : d.Δ ≤ d.R * SKUpper.logSize d.D.N ^ d.R *
      SKUpper.clockMass d.D.N d.D.β d.D.ρ ^ (-(2/15:ℝ)) := d.widthBound
  have hΔm : (d.D.N : ℝ)⁻¹ ≤ d.Δ := d.moment.2.1
  have hr_def : d.r = (d.D.N : ℝ) ^ (-(1/5:ℝ)) := rfl
  have hr0 : 0 < d.r := by
    rw [hr_def]
    exact Real.rpow_pos_of_pos hN0 _
  have hhs_eq : SKUpper.hardStart d.D.N = d.r ^ 2 := rfl
  have hhs : 0 < SKUpper.hardStart d.D.N := by
    rw [hhs_eq]
    exact pow_pos hr0 2
  have hA_def : d.A = d.D.ρ / SKUpper.hardStart d.D.N := rfl
  have hA0 : 0 < d.A := by
    rw [hA_def]
    exact div_pos hρ hhs
  have hA1 : 1 ≤ d.A := by
    rw [hA_def]
    exact (one_le_div hhs).2 hT1

  have hN_log : Real.log (d.D.N : ℝ) = -5 * Real.log d.r := by
    have h := Real.log_rpow hN0 (-(1/5:ℝ))
    rw [← hr_def] at h
    linarith
  have hlr_nonpos : Real.log d.r ≤ 0 := by
    have := Real.log_nonneg hN1
    linarith
  have hlhs : Real.log (SKUpper.hardStart d.D.N) = 2 * Real.log d.r := by
    rw [hhs_eq]
    simp [Real.log_pow]
  have hlA : Real.log d.A = Real.log d.D.ρ - 2 * Real.log d.r := by
    rw [hA_def, Real.log_div hρ.ne' hhs.ne', hlhs]
  have hlst : Real.log (SKUpper.stableStart d.D.N) = -(1/6:ℝ) * Real.log (d.D.N : ℝ) :=
    Real.log_rpow hN0 _
  have hlρ : Real.log d.D.ρ ≤ -(1/6:ℝ) * Real.log (d.D.N : ℝ) := by
    have := Real.log_le_log hρ hT2
    linarith
  have hAr : Real.log d.A ≤ -(7/6:ℝ) * Real.log d.r := by linarith
  have hla0 : 0 ≤ Real.log d.A := Real.log_nonneg hA1
  have hβ1 : 0 < Real.log d.D.β := Real.log_pos hβD
  have hH0 : 0 < d.H := by
    show 0 < d.r * d.A ^ (1/250:ℝ)
    exact mul_pos hr0 (Real.rpow_pos_of_pos hA0 _)
  have hlH : Real.log d.H = Real.log d.r + 1/250 * Real.log d.A := by
    show Real.log (d.r * d.A ^ (1/250:ℝ)) = _
    rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos hA0 _).ne', Real.log_rpow hA0]
  have hu0 : 0 < SKSharp.Long.Exterior.uScale d := Real.rpow_pos_of_pos hr0 _
  have hlu : Real.log (SKSharp.Long.Exterior.uScale d) = 1/10 * Real.log d.r :=
    Real.log_rpow hr0 _
  have hM0 : 0 < d.M := by
    show 0 < (d.D.N : ℝ) * (d.D.β ^ 2 * d.D.ρ)
    exact mul_pos hN0 (mul_pos (pow_pos hβpos 2) hρ)
  have hlM : Real.log d.M = 2 * Real.log d.D.β + Real.log d.A - 3 * Real.log d.r := by
    show Real.log ((d.D.N : ℝ) * (d.D.β ^ 2 * d.D.ρ)) = _
    rw [Real.log_mul hN0.ne' (mul_pos (pow_pos hβpos 2) hρ).ne',
      Real.log_mul (pow_pos hβpos 2).ne' hρ.ne', Real.log_pow]
    push_cast
    linarith
  have hs0 : 0 < d.D.s := by
    rw [hfl]
    show 0 < (d.D.N : ℝ) ^ (-(4/25:ℝ)) / d.β
    exact div_pos (Real.rpow_pos_of_pos hN0 _) hβd0
  have hls : Real.log d.D.s = 4/5 * Real.log d.r - Real.log d.D.β := by
    rw [hfl, d.hDB]
    show Real.log ((d.D.N : ℝ) ^ (-(4/25:ℝ)) / d.β) = _
    rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' hβd0.ne', Real.log_rpow hN0]
    linarith
  have hv0 : 0 < d.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hv_lb
  have hlv : -(501/500:ℝ) * Real.log d.A ≤ Real.log d.v := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hA0 _) hv_lb
    rw [Real.log_rpow hA0] at h
    exact h

  have hL1 : 1 ≤ SKUpper.logSize d.D.N := by
    show 1 ≤ 1 + Real.log (2 + (d.D.N : ℝ))
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (d.D.N : ℝ) by linarith)
    linarith
  have hLR1 : 1 ≤ SKUpper.logSize d.D.N ^ d.R := Real.one_le_rpow hL1 hR0.le
  have hF1 : 1 ≤ d.R * SKUpper.logSize d.D.N ^ d.R := by nlinarith
  have hF0 : 0 < d.R * SKUpper.logSize d.D.N ^ d.R := by linarith
  have hcore := cost_core hH0 hM0 hs0 hv0 hu0 hr0 hA0 hF0 hF1 hcmp hΔb hlH hlM hlu hls hlv
    hla0 hAr hβ1

  have hratio : d.H ≤ SKSharp.Long.Exterior.uScale d := by
    apply le_of_logs hH0 hu0
    rw [hlH, hlu]
    linarith

  have hΔ0 : 0 ≤ d.Δ := le_trans (inv_nonneg.2 hN0.le) hΔm
  have hpad0 : 0 ≤ SKUpper.paddedDefect d.D := by
    have h := QuantitativePaper.vectorInterpolationDefect_nonneg d.D.positiveSize
      d.D.profile.val d.D.s d.D.β (SKUpper.oldTime d.D) (SKUpper.oldTimeBound d.D)
    exact add_nonneg h (sq_nonneg _)
  have hMs : 0 < d.M * d.D.s := mul_pos hM0 hs0
  have hMv : 0 < d.M * d.v := mul_pos hM0 hv0
  have hbr : 0 ≤ d.v + d.Δ + SKSharp.Long.Exterior.uScale d
      + Real.sqrt (d.H / SKSharp.Long.Exterior.uScale d) := by
    have := Real.sqrt_nonneg (d.H / SKSharp.Long.Exterior.uScale d)
    linarith
  have hcost0 : 0 ≤ d.H ^ 2 * SKUpper.paddedDefect d.D + d.H ^ 2 / (d.M * d.D.s)
      + d.H / d.M + d.H / (d.M * d.v) * (d.v + d.Δ + SKSharp.Long.Exterior.uScale d
        + Real.sqrt (d.H / SKSharp.Long.Exterior.uScale d)) :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hH0.le 2) hpad0)
      (div_nonneg (pow_nonneg hH0.le 2) hMs.le)) (div_nonneg hH0.le hM0.le))
      (mul_nonneg (div_nonneg hH0.le hMv.le) hbr)
  exact ⟨hM0, hv0, hH0, hu0, hΔ0, hpad0, hratio, hcost0, hcore⟩

private lemma row_rdelta (d : SKSharp.Long.Row) (hR : 1 ≤ d.R) (hβ : 1 < d.β) :
    d.R * d.Δ ≤ d.R * d.R * (80 * d.R) ^ d.R * (d.D.N : ℝ) ^ (-(3/100:ℝ)) ∧
      SKSharp.Long.Exterior.uScale d = (d.D.N : ℝ) ^ (-(1/50:ℝ)) := by
  have hR0 : 0 < d.R := by linarith
  have hβD : 1 < d.D.β := by rw [d.hDB]; exact hβ
  have hβ2 : 1 ≤ d.D.β ^ 2 := one_le_pow₀ hβD.le
  have hN1' : 1 ≤ d.D.N := d.D.positiveSize
  have hN1 : (1:ℝ) ≤ (d.D.N : ℝ) := by exact_mod_cast hN1'
  have hN0 : (0:ℝ) < (d.D.N : ℝ) := by linarith
  have hρ : 0 < d.D.ρ := d.ht.1
  have hT1 : SKUpper.hardStart d.D.N ≤ d.D.ρ := d.geo.time.1
  have hr_def : d.r = (d.D.N : ℝ) ^ (-(1/5:ℝ)) := rfl
  have hhs_eq : SKUpper.hardStart d.D.N = d.r ^ 2 := rfl
  have hρlow : (d.D.N : ℝ) ^ (-(2/5:ℝ)) ≤ d.D.ρ := by
    have e : SKUpper.hardStart d.D.N = (d.D.N : ℝ) ^ (-(2/5:ℝ)) := by
      rw [hhs_eq, hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    rw [← e]
    exact hT1
  have hNN : (d.D.N : ℝ) ^ (3/5:ℝ) = (d.D.N : ℝ) * (d.D.N : ℝ) ^ (-(2/5:ℝ)) := by
    rw [show (3/5:ℝ) = 1 + -(2/5) by norm_num, Real.rpow_add hN0, Real.rpow_one]
  have hM' : (d.D.N : ℝ) * d.D.ρ ≤ d.M := by
    show (d.D.N : ℝ) * d.D.ρ ≤ (d.D.N : ℝ) * (d.D.β ^ 2 * d.D.ρ)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ.le hβ2) hN0.le
  have hMlow : (d.D.N : ℝ) ^ (3/5:ℝ) ≤ d.M := by
    rw [hNN]
    exact le_trans (mul_le_mul_of_nonneg_left hρlow hN0.le) hM'
  have hM15 : d.M ^ (-(2/15:ℝ)) ≤ (d.D.N : ℝ) ^ (-(2/25:ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN0 _) hMlow
      (show -(2/15:ℝ) ≤ 0 by norm_num)
    have e : ((d.D.N : ℝ) ^ (3/5:ℝ)) ^ (-(2/15:ℝ)) = (d.D.N : ℝ) ^ (-(2/25:ℝ)) := by
      rw [← Real.rpow_mul hN0.le]
      norm_num
    rw [e] at h1
    exact h1
  have hL0 : 0 ≤ SKUpper.logSize d.D.N := by
    show 0 ≤ 1 + Real.log (2 + (d.D.N : ℝ))
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (d.D.N : ℝ) by linarith)
    linarith
  have hLR : SKUpper.logSize d.D.N ^ d.R ≤ (80 * d.R) ^ d.R * (d.D.N : ℝ) ^ (1/20:ℝ) :=
    log_bound_R hR hN1
  have hF0 : 0 ≤ d.R * SKUpper.logSize d.D.N ^ d.R :=
    mul_nonneg hR0.le (Real.rpow_nonneg hL0 _)
  have hΔb : d.Δ ≤ d.R * SKUpper.logSize d.D.N ^ d.R *
      SKUpper.clockMass d.D.N d.D.β d.D.ρ ^ (-(2/15:ℝ)) := d.widthBound
  have hΔ' : d.Δ ≤ d.R * SKUpper.logSize d.D.N ^ d.R * (d.D.N : ℝ) ^ (-(2/25:ℝ)) :=
    hΔb.trans (mul_le_mul_of_nonneg_left hM15 hF0)
  have e2 : (d.D.N : ℝ) ^ (1/20:ℝ) * (d.D.N : ℝ) ^ (-(2/25:ℝ))
      = (d.D.N : ℝ) ^ (-(3/100:ℝ)) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hRΔ : d.R * d.Δ ≤ d.R * d.R * (80 * d.R) ^ d.R * (d.D.N : ℝ) ^ (-(3/100:ℝ)) := by
    calc d.R * d.Δ ≤ d.R * (d.R * SKUpper.logSize d.D.N ^ d.R * (d.D.N : ℝ) ^ (-(2/25:ℝ))) :=
          mul_le_mul_of_nonneg_left hΔ' hR0.le
      _ ≤ d.R * (d.R * ((80 * d.R) ^ d.R * (d.D.N : ℝ) ^ (1/20:ℝ)) *
            (d.D.N : ℝ) ^ (-(2/25:ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hR0.le
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN0.le _)
          exact mul_le_mul_of_nonneg_left hLR hR0.le
      _ = d.R * d.R * (80 * d.R) ^ d.R * (d.D.N : ℝ) ^ (-(3/100:ℝ)) := by
          rw [← e2]
          ring
  have hu_eq : SKSharp.Long.Exterior.uScale d = (d.D.N : ℝ) ^ (-(1/50:ℝ)) := by
    show d.r ^ (1/10:ℝ) = _
    rw [hr_def, ← Real.rpow_mul hN0.le]
    norm_num
  exact ⟨hRΔ, hu_eq⟩

private lemma row_alpha (d : SKSharp.Long.Row) (hβ : 1 < d.D.β) :
    d.Q.alpha ^ 2 ≤ d.D.β ^ 8 := by
  have hρ : 0 < d.D.ρ := d.ht.1
  have hρ1 : d.D.ρ < 1 := d.ht.2
  have hβ2 : 1 ≤ d.D.β ^ 2 := one_le_pow₀ hβ.le
  have hm0 : (0:ℝ) ≤ (d.m : ℝ) := Nat.cast_nonneg _
  have hal : d.Q.alpha = d.D.β ^ 2 * (((d.m : ℝ) / ((d.m : ℝ) + 1)) * (1 - d.D.ρ)) := by
    show (d.m : ℝ) * ((1 - d.D.ρ) * (d.D.β ^ 2 / ((d.m : ℝ) + 1))) = _
    ring
  have hX1 : (d.m : ℝ) / ((d.m : ℝ) + 1) * (1 - d.D.ρ) ≤ 1 := by
    have h1 : (d.m : ℝ) / ((d.m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have h2 : 0 ≤ (d.m : ℝ) / ((d.m : ℝ) + 1) := div_nonneg hm0 (by linarith)
    nlinarith
  have hX0 : 0 ≤ (d.m : ℝ) / ((d.m : ℝ) + 1) * (1 - d.D.ρ) :=
    mul_nonneg (div_nonneg hm0 (by linarith)) (by linarith)
  have halpha0 : 0 ≤ d.Q.alpha := by
    rw [hal]
    exact mul_nonneg (sq_nonneg _) hX0
  have halpha1 : d.Q.alpha ≤ d.D.β ^ 2 := by
    rw [hal]
    calc d.D.β ^ 2 * (((d.m : ℝ) / ((d.m : ℝ) + 1)) * (1 - d.D.ρ))
        ≤ d.D.β ^ 2 * 1 := mul_le_mul_of_nonneg_left hX1 (sq_nonneg _)
      _ = d.D.β ^ 2 := mul_one _
  have h4 : (d.D.β ^ 2) ^ 2 ≤ d.D.β ^ 8 := by
    have e : d.D.β ^ 8 = (d.D.β ^ 2) ^ 2 * (d.D.β ^ 2) ^ 2 := by ring
    rw [e]
    have h1 : 1 ≤ (d.D.β ^ 2) ^ 2 := one_le_pow₀ hβ2
    exact le_mul_of_one_le_right (by positivity) h1
  exact le_trans (pow_le_pow_left₀ halpha0 halpha1 2) h4

set_option maxHeartbeats 1000000 in
public theorem ExteriorScales : SKSharp.Long.Exterior.ScalesStatement := by
  intro β hβ K R hR
  have hfar : 0 ≤ K.far := K.positive.2.2.1.le
  have hβK : 0 ≤ β ^ 2 * K.far := mul_nonneg (sq_nonneg β) hfar
  have hβ8 : 0 ≤ β ^ 8 := by positivity
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  refine ⟨10 ^ 12 + R ^ 2 + β ^ 8 + β ^ 2 * K.far + 7 * R, R + 1, ?_, by linarith, ?_⟩
  · linarith
  · have hev : ∀ᶠ n : ℕ in Filter.atTop,
        R * R * (80 * R) ^ R * (n : ℝ) ^ (-(3/100:ℝ)) + (n : ℝ) ^ (-(1/50:ℝ)) < 3/4 := by
      have ht1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(3/100:ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/100 by norm_num)).comp
          tendsto_natCast_atTop_atTop
      have ht2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1/50:ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/50 by norm_num)).comp
          tendsto_natCast_atTop_atTop
      have ht := (ht1.const_mul (R * R * (80 * R) ^ R)).add ht2
      rw [mul_zero, zero_add] at ht
      have hlt : ∀ᶠ y in nhds (0:ℝ), y < 3/4 := gt_mem_nhds (by norm_num)
      exact ht.eventually hlt
    filter_upwards [hev] with n hn
    intro d hdβ hdK hdR hdN t ht
    subst hdβ
    have hKd : d.K = K := eq_of_heq hdK
    subst hKd
    subst hdR
    subst hdN
    have hR0 : 0 < d.R := by linarith
    have hL1 : 1 ≤ SKUpper.logSize d.D.N := by
      show 1 ≤ 1 + Real.log (2 + (d.D.N : ℝ))
      have hN1' : 1 ≤ d.D.N := d.D.positiveSize
      have hN1 : (1:ℝ) ≤ (d.D.N : ℝ) := by exact_mod_cast hN1'
      have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (d.D.N : ℝ) by linarith)
      linarith
    have hL0 : 0 ≤ SKUpper.logSize d.D.N := by linarith
    have hC0 : (0:ℝ) ≤ 10 ^ 12 + d.R ^ 2 + d.β ^ 8 + d.β ^ 2 * d.K.far + 7 * d.R := by
      have h8 : 0 ≤ d.β ^ 8 := by positivity
      have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
      have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
      linarith
    have hLpow : SKUpper.logSize d.D.N ^ (d.R + 1)
        = SKUpper.logSize d.D.N ^ d.R * SKUpper.logSize d.D.N := by
      rw [Real.rpow_add (by linarith : (0:ℝ) < SKUpper.logSize d.D.N), Real.rpow_one]
    have hLpow1 : 1 ≤ SKUpper.logSize d.D.N ^ (d.R + 1) :=
      Real.one_le_rpow hL1 (by linarith)
    have hCt : 10 ^ 12 + d.R ^ 2 + d.β ^ 8 + d.β ^ 2 * d.K.far + 7 * d.R ≤ t :=
      le_trans (le_mul_of_one_le_right hC0 hLpow1) ht
    have hFt : 7 * (d.R * SKUpper.logSize d.D.N ^ d.R) ≤ t := by
      have hLR0 : 0 ≤ SKUpper.logSize d.D.N ^ d.R := Real.rpow_nonneg hL0 _
      have hC7 : 7 * d.R ≤ 10 ^ 12 + d.R ^ 2 + d.β ^ 8 + d.β ^ 2 * d.K.far + 7 * d.R := by
        have h8 : 0 ≤ d.β ^ 8 := by positivity
        have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
        have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
        linarith
      calc 7 * (d.R * SKUpper.logSize d.D.N ^ d.R)
          = (7 * d.R) * SKUpper.logSize d.D.N ^ d.R := by ring
        _ ≤ (10 ^ 12 + d.R ^ 2 + d.β ^ 8 + d.β ^ 2 * d.K.far + 7 * d.R)
              * SKUpper.logSize d.D.N ^ d.R := mul_le_mul_of_nonneg_right hC7 hLR0
        _ ≤ (10 ^ 12 + d.R ^ 2 + d.β ^ 8 + d.β ^ 2 * d.K.far + 7 * d.R)
              * SKUpper.logSize d.D.N ^ (d.R + 1) := by
            rw [hLpow]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hLR0 hL1) hC0
        _ ≤ t := ht
    have hβ8t : d.β ^ 8 ≤ t := by
      have h8 : 0 ≤ d.β ^ 8 := by positivity
      have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
      have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
      linarith
    have hR2t : d.R ^ 2 ≤ t := by
      have h8 : 0 ≤ d.β ^ 8 := by positivity
      have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
      have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
      linarith
    have hβKt : d.β ^ 2 * d.K.far ≤ t := by
      have h8 : 0 ≤ d.β ^ 8 := by positivity
      have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
      have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
      linarith
    have hlargeT : (10:ℝ) ^ 12 ≤ t := by
      have h8 : 0 ≤ d.β ^ 8 := by positivity
      have hK : 0 ≤ d.β ^ 2 * d.K.far := mul_nonneg (sq_nonneg _) hfar
      have hR2' : 0 ≤ d.R ^ 2 := sq_nonneg _
      linarith

    have hβD : 1 < d.D.β := by rw [d.hDB]; exact hβ
    obtain ⟨hM0, hv0, hH0, hu0, hΔ0, hpad0, hratio, hcost0, hcost⟩ := row_setup d hR hβ
    obtain ⟨hRΔ, hu_eq⟩ := row_rdelta d hR hβ
    have halpha := row_alpha d hβD
    rw [d.hDB] at halpha
    have hpar4 : d.Q.alpha ^ 2 ≤ t := by linarith

    have haway : d.v ≤ 1 / (8 * d.R) →
        2 * d.R * d.v + d.R * d.Δ + SKSharp.Long.Exterior.uScale d < 1 := by
      intro hv
      have hRpos : (0:ℝ) < 8 * d.R := by linarith
      have h2 : 2 * d.R * d.v ≤ 1/4 := by
        have h := mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2 * d.R by linarith)
        have e : 2 * d.R * (1 / (8 * d.R)) = 1/4 := by
          rw [mul_one_div, div_eq_iff hRpos.ne']
          ring
        linarith
      rw [hu_eq]
      linarith [hRΔ, hn]

    have hr0 : 0 < d.r := Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.D.positiveSize) _
    have hA0 : 0 < d.A := div_pos d.ht.1 (pow_pos hr0 2)
    have hQ0 : 0 < d.r ^ 4 * d.A ^ (-(3/100:ℝ)) :=
      mul_pos (pow_pos hr0 4) (Real.rpow_pos_of_pos hA0 _)
    have hmul' : 7 * (d.R * SKUpper.logSize d.D.N ^ d.R * (d.r ^ 4 * d.A ^ (-(3/100:ℝ))))
        ≤ t * (d.r ^ 4 * d.A ^ (-(3/100:ℝ))) := by
      calc 7 * (d.R * SKUpper.logSize d.D.N ^ d.R * (d.r ^ 4 * d.A ^ (-(3/100:ℝ))))
          = 7 * (d.R * SKUpper.logSize d.D.N ^ d.R) * (d.r ^ 4 * d.A ^ (-(3/100:ℝ))) := by
            ring
        _ ≤ t * (d.r ^ 4 * d.A ^ (-(3/100:ℝ))) := mul_le_mul_of_nonneg_right hFt hQ0.le
    have hrate := le_trans hcost hmul'
    exact ⟨hlargeT, ⟨hR2t, hβ8t, hβKt, hpar4⟩, ⟨hM0, hv0, hH0, hu0, hΔ0, hpad0⟩,
      hratio, haway, ⟨hcost0, hrate⟩⟩
