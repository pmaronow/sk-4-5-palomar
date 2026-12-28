module
public import SX.Short.Statements.MovingKernel
public import ExactOrder
public import EnergyThermalRank
public import EnergyRankCost
public import EnergyRoughThermal
public import UWindowScale
public import LowerBudgetScale
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper

private theorem thermal_rho_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.D.ρ := by
  have hO : x.D.ρ = x.ρ := x.time.2.2.1
  have hρ0 : 0 ≤ x.D.ρ := by
    rw [hO]
    exact le_trans (sq_nonneg _) x.hρ
  rcases hρ0.lt_or_eq with h | h
  · exact h
  · have hA : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
    rw [← h, zero_div] at hA
    norm_num at hA

private theorem thermal_moment {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    MomentTrial x.D := by
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  exact ⟨hN, hβ, thermal_rho_pos x, (SKUpper.Marked.trialPenalizedSlopeV4.1 x.D _ x.penalty).2⟩

private theorem thermal_rpow_seven_fifths {R : ℝ} (hR : 0 ≤ R) :
    (R ^ 100) ^ (7/5 : ℝ) = R ^ 140 := by
  rw [← Real.rpow_natCast R 100, ← Real.rpow_mul hR, ← Real.rpow_natCast R 140]
  norm_num

private theorem thermal_key (n : ℕ) (hn : 1 ≤ n) (β C A M : ℝ) (hβ1 : 1 ≤ β) (hC : 0 < C)
    (hA : 40 * C * (1 + |Real.log β|) ≤ β * A)
    (hpoly : A * (SKSharp.BudgetScale.ell n) ^ 2 ≤ (SKSharp.BudgetScale.root n)⁻¹)
    (hM : β ^ 2 / (SKSharp.radius n) ^ 3 ≤ M) :
    C * SKUpper.logSize n * (-Real.log ((n:ℝ) ^ (-(4/25:ℝ)) / β)) / Real.sqrt M
      ≤ (SKSharp.radius n) ^ (7/5:ℝ) / 8 := by
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hn0 : 0 < n := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hR0 : 0 < SKSharp.BudgetScale.root n := SKSharp.BudgetScale.root_pos hn0
  have hR1 : SKSharp.BudgetScale.root n ≤ 1 := SKSharp.BudgetScale.root_le hn0
  have hrad : SKSharp.radius n = (SKSharp.BudgetScale.root n) ^ 100 :=
    (SKSharp.BudgetScale.root_pow n).symm
  have hℓ1 : 1 ≤ SKSharp.BudgetScale.ell n := SKSharp.BudgetScale.ell_ge_one hn0
  have hlogr : Real.log (SKSharp.radius n) = -(1/5) * Real.log n := by
    unfold SKSharp.radius
    rw [Real.log_rpow hnpos]
  have hℓeq : SKSharp.BudgetScale.ell n = 1 + (1/5) * Real.log n := by
    unfold SKSharp.BudgetScale.ell
    rw [hlogr]
    ring
  have hlogn : Real.log n = 5 * (SKSharp.BudgetScale.ell n - 1) := by linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hL0 : 0 ≤ SKUpper.logSize n := by
    unfold SKUpper.logSize
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + n by linarith)
    linarith
  have hL : SKUpper.logSize n ≤ 5 * SKSharp.BudgetScale.ell n := by
    unfold SKUpper.logSize
    have h1 : Real.log (2 + (n:ℝ)) ≤ Real.log 3 + Real.log n := by
      rw [← Real.log_mul (show (3:ℝ) ≠ 0 by norm_num) hnpos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
      linarith
    linarith
  set ℓ := SKSharp.BudgetScale.ell n with hℓdef
  set R := SKSharp.BudgetScale.root n with hRdef
  set D := -Real.log ((n:ℝ) ^ (-(4/25:ℝ)) / β) with hDdef
  have hlogs : D = (4/25) * Real.log n + Real.log β := by
    rw [hDdef, Real.log_div (Real.rpow_pos_of_pos hnpos _).ne' hβ.ne', Real.log_rpow hnpos]
    ring
  have hD0 : 0 ≤ D := by
    rw [hlogs]
    have := Real.log_nonneg hβ1
    linarith
  have hD : D ≤ (1 + |Real.log β|) * ℓ := by
    rw [hlogs]
    have h1 : |Real.log β| ≤ |Real.log β| * ℓ := le_mul_of_one_le_right (abs_nonneg _) hℓ1
    have h2 := le_abs_self (Real.log β)
    nlinarith [hlogn, h1, h2, hℓ1]

  have hRR : (SKSharp.radius n) ^ 3 = (R ^ 150) ^ 2 := by
    rw [hrad]
    ring
  have hsq : (β / R ^ 150) ^ 2 ≤ M := by
    rw [div_pow, ← hRR]
    exact hM
  have hSge : β / R ^ 150 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg hβ.le (pow_nonneg hR0.le _))] at h1
  have hS : 0 < Real.sqrt M := lt_of_lt_of_le (div_pos hβ (pow_pos hR0 _)) hSge
  have hSinv : (Real.sqrt M)⁻¹ ≤ R ^ 150 / β := by
    have hmul : β ≤ Real.sqrt M * R ^ 150 := (div_le_iff₀ (pow_pos hR0 150)).1 hSge
    rw [le_div_iff₀ hβ, inv_mul_eq_div, div_le_iff₀ hS]
    linarith

  have hF0 : 0 ≤ C * (5 * ℓ) * ((1 + |Real.log β|) * ℓ) :=
    mul_nonneg (mul_nonneg hC.le (by linarith)) (mul_nonneg (by positivity) (by linarith))
  have hT : C * SKUpper.logSize n * D ≤ C * (5 * ℓ) * ((1 + |Real.log β|) * ℓ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hL hC.le) hD hD0 (mul_nonneg hC.le (by linarith))

  have hP0 : 0 ≤ ℓ ^ 2 * R ^ 10 := by positivity
  have hR9 : R ^ 9 ≤ 1 := pow_le_one₀ hR0.le hR1
  have hRne : R ≠ 0 := hR0.ne'
  have hAP : A * (ℓ ^ 2 * R ^ 10) ≤ 1 := by
    have h1 : A * ℓ ^ 2 * R ^ 10 ≤ R⁻¹ * R ^ 10 :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    have h2 : R⁻¹ * R ^ 10 = R ^ 9 := by
      rw [inv_mul_eq_div, div_eq_iff hRne]
      ring
    have h3 : A * (ℓ ^ 2 * R ^ 10) = A * ℓ ^ 2 * R ^ 10 := by ring
    linarith
  have hfin : 40 * C * (1 + |Real.log β|) * (ℓ ^ 2 * R ^ 10) ≤ β := by
    calc 40 * C * (1 + |Real.log β|) * (ℓ ^ 2 * R ^ 10)
        ≤ (β * A) * (ℓ ^ 2 * R ^ 10) := mul_le_mul_of_nonneg_right hA hP0
      _ = β * (A * (ℓ ^ 2 * R ^ 10)) := by ring
      _ ≤ β * 1 := mul_le_mul_of_nonneg_left hAP hβ.le
      _ = β := mul_one β
  have hmain : C * (5 * ℓ) * ((1 + |Real.log β|) * ℓ) * (R ^ 150 / β) ≤ R ^ 140 / 8 := by
    have e1 : C * (5 * ℓ) * ((1 + |Real.log β|) * ℓ) * (R ^ 150 / β)
        = (5 * (C * (1 + |Real.log β|) * (ℓ ^ 2 * R ^ 10)) * R ^ 140) / β := by
      ring
    rw [e1, div_le_iff₀ hβ]
    have hR140 : 0 ≤ R ^ 140 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hfin hR140]
  rw [hrad, thermal_rpow_seven_fifths hR0.le]
  calc C * SKUpper.logSize n * D / Real.sqrt M
      = (C * SKUpper.logSize n * D) * (Real.sqrt M)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (C * (5 * ℓ) * ((1 + |Real.log β|) * ℓ)) * (R ^ 150 / β) :=
        mul_le_mul hT hSinv (inv_nonneg.2 hS.le) hF0
    _ ≤ R ^ 140 / 8 := hmain

public theorem MovingThermalPin : SKSharp.MovingThermalPinStatement := by
  intro s
  have hβ0 : 0 < s.β := lt_trans zero_lt_one s.beta
  have hβ1 : 1 ≤ s.β := s.beta.le
  obtain ⟨C, hC, hbd⟩ := SKSharp.Energy.sqrtThermal_rough hβ0
  have hne : s.β ≠ 0 := hβ0.ne'
  have hX : 0 ≤ 40 * C * (1 + |Real.log s.β|) / s.β :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by positivity)) hβ0.le
  have hcancel : s.β * (40 * C * (1 + |Real.log s.β|) / s.β)
      = 40 * C * (1 + |Real.log s.β|) := by
    field_simp
  have hA : 40 * C * (1 + |Real.log s.β|)
      ≤ s.β * (1 + 40 * C * (1 + |Real.log s.β|) / s.β) := by
    have e : s.β * (1 + 40 * C * (1 + |Real.log s.β|) / s.β)
        = s.β + 40 * C * (1 + |Real.log s.β|) := by
      linear_combination hcancel
    rw [e]
    linarith
  have hA1 : 1 ≤ 1 + 40 * C * (1 + |Real.log s.β|) / s.β := by linarith
  filter_upwards [SKSharp.BudgetScale.polylog_to_root hA1 2, eventually_ge_atTop 1]
    with n hpoly hn
  intro x
  have hN : x.D.N = n := by
    show x.O.N = n
    exact x.time.1
  have hβD : x.D.β = s.β := by
    show x.O.β = s.β
    exact x.time.2.1
  have hsD : x.D.s = (n:ℝ) ^ (-(4/25:ℝ)) / s.β := by
    show x.O.s = _
    rw [x.time.2.2.2]
    unfold SKUpper.scheduledFloor SKUpper.scheduledTilt
    rfl
  have hMT := thermal_moment x
  have hpos : 0 < x.D.N := by
    have := hMT.1
    omega
  have hρpos := thermal_rho_pos x
  have : IsFiniteMeasure (freeMeasure x.D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hI : Integrable (fun q => Real.sqrt (physicalThermalSquare x.D q)) (freeMeasure x.D) :=
    SKSharp.Energy.integrable_sqrt
      (SKSharp.Energy.physicalThermalSquare_integrable x.D hMT.1 hρpos (freeMeasure x.D))
      (Filter.Eventually.of_forall fun q => (SKSharp.Energy.physicalThermalSquare_mem x.D q).1)
  have hbound := hbd x.D hβD hMT (freeMeasure x.D) le_rfl
  refine ⟨hI, hbound.trans ?_⟩
  have hcm := SKSharp.UpperFlank.physical_clockMass (D := x.D) (n := x.D.N) hpos rfl
  have hA16 : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
  have hq : (1:ℝ) ≤ x.D.ρ / hardStart x.D.N := by linarith
  have hnum : s.β ^ 2 ≤ s.β ^ 2 * (x.D.ρ / hardStart x.D.N) := by
    nlinarith [sq_nonneg s.β]
  have hMlow : s.β ^ 2 / (SKSharp.radius x.D.N) ^ 3
      ≤ s.β ^ 2 * (x.D.ρ / hardStart x.D.N) / (SKSharp.radius x.D.N) ^ 3 :=
    div_le_div_of_nonneg_right hnum (pow_nonneg (SKSharp.radius_pos hpos).le 3)
  show _ ≤ (SKSharp.radius x.D.N) ^ (7/5:ℝ) / 8
  rw [hN] at hcm hMlow ⊢
  rw [hsD, hcm, hβD]
  exact thermal_key n hn s.β C _ _ hβ1 hC hA hpoly hMlow

end SKSharp.Short.Proofs
