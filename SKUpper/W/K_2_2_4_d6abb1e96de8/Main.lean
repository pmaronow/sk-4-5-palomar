module
public import SKUpper.Statements.I.OrdinaryShell
public import SKUpper.Statements.I.OrdinaryScalarExcess
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Filter
namespace SKUpper

private def logCoeff : ℝ := 4 * (1 + Real.log 2)^2

private theorem logSize_sq_eventually_bound : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    logSize n ^ 2 ≤ logCoeff * (n : ℝ) ^ (1/25 : ℝ) := by
  have hlittle := isLittleO_log_rpow_rpow_atTop (r := 2) (s := (1/25 : ℝ)) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hlittle.eventuallyLE
  obtain ⟨Nraw, hNraw⟩ := exists_nat_gt x₀
  let N₀ := max 2 Nraw
  refine ⟨N₀, ?_⟩
  intro n hn
  have hNrawn : Nraw ≤ n := (le_max_right 2 Nraw).trans hn
  have hnNat2 : 2 ≤ n := (le_max_left 2 Nraw).trans hn
  have hnreal : x₀ ≤ (n : ℝ) := by
    have hcast : (Nraw : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNrawn
    exact hNraw.le.trans hcast
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnNat2
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hpow : Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (1/25 : ℝ) := by
    have hh := hx₀ (n : ℝ) hnreal
    rw [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg _)] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hh
    exact hh
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hq : 0 ≤ 1 + Real.log 2 := by linarith
  have hlog : Real.log (2 + (n : ℝ)) ≤ Real.log 2 + Real.log (n : ℝ) := by
    calc
      Real.log (2 + (n : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (by positivity)
  have hsize : logSize n ≤ (1 + Real.log 2) * (1 + Real.log (n : ℝ)) := by
    unfold logSize
    nlinarith [mul_nonneg hlog2 hlogn]
  have hnPowOne : (1 : ℝ) ≤ (n : ℝ) ^ (1/25 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1/25 : ℝ) := by simp
      _ ≤ (n : ℝ) ^ (1/25 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hsizeSq : logSize n ^ 2 ≤ logCoeff * (n : ℝ)^(1/25 : ℝ) := by
    dsimp [logCoeff]
    have hsize0 : 0 ≤ logSize n := by
      unfold logSize
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      have harg : (1 : ℝ) ≤ 2 + (n : ℝ) := by linarith
      linarith [Real.log_nonneg harg]
    have hbound : 0 ≤ (1 + Real.log 2) * (1 + Real.log (n : ℝ)) := by positivity
    have hsq := (sq_le_sq₀ hsize0 hbound).2 hsize
    have hsum : (1 + Real.log (n : ℝ))^2 ≤ 4 * (n : ℝ)^(1/25 : ℝ) := by
      nlinarith [sq_nonneg (Real.log (n : ℝ) - 1), hpow, hnPowOne]
    calc
      logSize n^2 ≤ ((1 + Real.log 2) * (1 + Real.log (n : ℝ)))^2 := hsq
      _ = (1 + Real.log 2)^2 * (1 + Real.log (n : ℝ))^2 := by ring
      _ ≤ (1 + Real.log 2)^2 * (4 * (n : ℝ)^(1/25 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg (1 + Real.log 2))
      _ = 4 * (1 + Real.log 2)^2 * (n : ℝ)^(1/25 : ℝ) := by ring
  exact hsizeSq

private theorem hardStart_eq_power (n : ℕ) :
    hardStart n = (n : ℝ) ^ (-(2/5 : ℝ)) := by
  unfold hardStart endpointWidth
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n) (-(1/5 : ℝ)) 2]
  congr 1
  norm_num

private theorem scheduledFloor_eq_power (n : ℕ) (β : ℝ) :
    scheduledFloor n β = (n : ℝ) ^ (-(4/25 : ℝ)) / β := by
  rfl

private theorem clockMass_lower_window {n : ℕ} {β ρ : ℝ} (hn : 0 < n)
    (hρ : hardStart n / 2 ≤ ρ) :
    (β^2/2) * (n : ℝ)^(3/5 : ℝ) ≤ clockMass n β ρ := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ)^(3/5 : ℝ) = (n : ℝ) * (n : ℝ)^(-(2/5 : ℝ)) := by
    calc
      (n : ℝ)^(3/5 : ℝ) = (n : ℝ)^(1 + (-(2/5 : ℝ))) := by congr 1 <;> norm_num
      _ = (n : ℝ)^1 * (n : ℝ)^(-(2/5 : ℝ)) := Real.rpow_add hnr _ _
      _ = (n : ℝ) * (n : ℝ)^(-(2/5 : ℝ)) := by rw [Real.rpow_one]
  rw [hardStart_eq_power] at hρ
  unfold clockMass fieldSpeed
  rw [hpow]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg β) (show 0 ≤ (n : ℝ) by positivity))
    (show 0 ≤ ρ - (n : ℝ)^(-(2/5 : ℝ))/2 by linarith)]

private theorem clockMass_upper_trial {n : ℕ} {β ρ : ℝ}
    (hρ : ρ ≤ 1) : clockMass n β ρ ≤ (n : ℝ) * β^2 := by
  unfold clockMass fieldSpeed
  have hinner : β^2 * ρ ≤ β^2 := by
    calc
      β^2 * ρ ≤ β^2 * 1 := mul_le_mul_of_nonneg_left hρ (sq_nonneg β)
      _ = β^2 := by ring
  exact mul_le_mul_of_nonneg_left hinner (by positivity)

private theorem noise_to_base {n : ℕ} {β ρ s M : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hM : 0 < M)
    (hMlow : (β^2/2) * (n : ℝ)^(3/5 : ℝ) ≤ M)
    (hs : s = (n : ℝ)^(-(4/25 : ℝ))/β)
    (hlog : logSize n ^ 2 ≤ logCoeff * (n : ℝ)^(1/25 : ℝ)) :
    logSize n ^ 2 / (M*s) ≤
      (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) * M^(-(2/3 : ℝ)) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hβpos : 0 < β := hβ
  have ha : 0 < β^2/2 := by positivity
  have hroot : ((β^2/2) * (n : ℝ)^(3/5 : ℝ))^(1/3 : ℝ) ≤ M^(1/3 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) hMlow
    norm_num
  have hrootEq : ((β^2/2) * (n : ℝ)^(3/5 : ℝ))^(1/3 : ℝ) =
      (β^2/2)^(1/3 : ℝ) * (n : ℝ)^(1/5 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ))]
    congr 1
    norm_num
  have hpowmul : (n : ℝ)^(1/5 : ℝ) * (n : ℝ)^(-(4/25 : ℝ)) =
      (n : ℝ)^(1/25 : ℝ) := by
    rw [← Real.rpow_add hnreal]
    congr 1
    norm_num
  have hrootS : ((β^2/2)^(1/3 : ℝ) / β) * (n : ℝ)^(1/25 : ℝ) ≤
      M^(1/3 : ℝ) * s := by
    calc
      _ = ((β^2/2)^(1/3 : ℝ) * (n : ℝ)^(1/5 : ℝ)) * s := by
        rw [hs]
        field_simp
        rw [hpowmul]
        <;> ring
      _ ≤ M^(1/3 : ℝ) * s := by
        apply mul_le_mul_of_nonneg_right _ (by rw [hs]; positivity)
        rw [← hrootEq]
        exact hroot
  have hcoeff : 0 < logCoeff * β / ((β^2/2)^(1/3 : ℝ)) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [logCoeff]
    positivity
  have htarget : logSize n^2 ≤
      (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) * (M^(1/3 : ℝ) * s) := by
    calc
      _ ≤ logCoeff * (n : ℝ)^(1/25 : ℝ) := hlog
      _ = (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) *
          (((β^2/2)^(1/3 : ℝ) / β) * (n : ℝ)^(1/25 : ℝ)) := by
            have hrootpos : 0 < (β^2/2)^(1/3 : ℝ) := Real.rpow_pos_of_pos ha _
            field_simp <;> ring
      _ ≤ (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) * (M^(1/3 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hrootS hcoeff.le
  have hbaseMul : M^(-(2/3 : ℝ)) * M = M^(1/3 : ℝ) := by
    calc
      _ = M^(-(2/3 : ℝ)) * M^(1 : ℝ) := by rw [Real.rpow_one]
      _ = M^(-(2/3 : ℝ) + 1) := (Real.rpow_add hM _ _).symm
      _ = _ := by congr 1 <;> norm_num
  have hden : 0 < M*s := by rw [hs]; positivity
  rw [div_le_iff₀ hden]
  calc
    logSize n^2 ≤ (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) * (M^(1/3 : ℝ) * s) := htarget
    _ = (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) * M^(-(2/3 : ℝ)) * (M*s) := by
      calc
        _ = (logCoeff * β / ((β^2/2)^(1/3 : ℝ))) *
            (M^(-(2/3 : ℝ)) * M) * s := by rw [hbaseMul]; ring
        _ = _ := by ring

private theorem cross_to_base {n : ℕ} {β s M : ℝ}
    (hn : 0 < n) (hβ : 0 < β) (hM : 0 < M)
    (hMlow : (β^2/2) * (n : ℝ)^(3/5 : ℝ) ≤ M)
    (hs : s = (n : ℝ)^(-(4/25 : ℝ))/β) :
    M^(-(10/13 : ℝ)) * s^(-(5/13 : ℝ)) ≤
      ((β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ)) * M^(-(2/3 : ℝ)) := by
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hβpos : 0 < β := hβ
  have ha : 0 < β^2/2 := by positivity
  have hpower : M^(-(10/13 : ℝ)) = M^(-(2/3 : ℝ)) * M^(-(4/39 : ℝ)) := by
    calc
      _ = M^(-(2/3 : ℝ) + (-(4/39 : ℝ))) := by congr 1 <;> norm_num
      _ = _ := Real.rpow_add hM _ _
  have hneg : M^(-(4/39 : ℝ)) ≤
      ((β^2/2) * (n : ℝ)^(3/5 : ℝ))^(-(4/39 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) hMlow
    norm_num
  have hnExp : ((n : ℝ)^(3/5 : ℝ))^(-(4/39 : ℝ)) =
      (n : ℝ)^(-(4/65 : ℝ)) := by
    calc
      _ = (n : ℝ)^((3/5 : ℝ) * (-(4/39 : ℝ))) :=
        (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = _ := by congr 1 <;> norm_num
  have hnExp4 : ((n : ℝ)^(-(4/25 : ℝ)))^(-(5/13 : ℝ)) =
      (n : ℝ)^(4/65 : ℝ) := by
    calc
      _ = (n : ℝ)^((-(4/25 : ℝ)) * (-(5/13 : ℝ))) :=
        (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = _ := by congr 1 <;> norm_num
  have hsExp : ((n : ℝ)^(-(4/25 : ℝ)) / β)^(-(5/13 : ℝ)) =
      (n : ℝ)^(4/65 : ℝ) * β^(5/13 : ℝ) := by
    calc
      _ = ((n : ℝ)^(-(4/25 : ℝ)))^(-(5/13 : ℝ)) *
            (β⁻¹)^(-(5/13 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
      _ = (n : ℝ)^(4/65 : ℝ) * (β^(-(5/13 : ℝ)))⁻¹ := by
        rw [hnExp4, Real.inv_rpow hβpos.le]
      _ = _ := by rw [Real.rpow_neg hβpos.le]; simp
  have hnCancel : (n : ℝ)^(-(4/65 : ℝ)) * (n : ℝ)^(4/65 : ℝ) = 1 := by
    rw [← Real.rpow_add hnreal]
    norm_num
  have hconst : ((β^2/2) * (n : ℝ)^(3/5 : ℝ))^(-(4/39 : ℝ)) *
      s^(-(5/13 : ℝ)) = (β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), hnExp, hs]
    rw [hsExp]
    calc
      (β^2/2)^(-(4/39 : ℝ)) * (n : ℝ)^(-(4/65 : ℝ)) *
          ((n : ℝ)^(4/65 : ℝ) * β^(5/13 : ℝ))
          = (β^2/2)^(-(4/39 : ℝ)) *
              (((n : ℝ)^(-(4/65 : ℝ)) * (n : ℝ)^(4/65 : ℝ)) * β^(5/13 : ℝ)) := by ring
      _ = (β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ) := by rw [hnCancel]; ring
  have hfactor : M^(-(4/39 : ℝ)) * s^(-(5/13 : ℝ)) ≤
      (β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ) := by
    have hspos : 0 < s := by rw [hs]; positivity
    calc
      M^(-(4/39 : ℝ)) * s^(-(5/13 : ℝ)) ≤
          ((β^2/2) * (n : ℝ)^(3/5 : ℝ))^(-(4/39 : ℝ)) * s^(-(5/13 : ℝ)) :=
        mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hspos.le _)
      _ = (β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ) := hconst
  rw [hpower]
  calc
    M^(-(2/3 : ℝ)) * M^(-(4/39 : ℝ)) * s^(-(5/13 : ℝ))
        = M^(-(2/3 : ℝ)) * (M^(-(4/39 : ℝ)) * s^(-(5/13 : ℝ))) := by ring
    _ ≤ M^(-(2/3 : ℝ)) * ((β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ)) :=
      mul_le_mul_of_nonneg_left hfactor (Real.rpow_nonneg hM.le _)
    _ = _ := by ring

public theorem W.K_2_2_4_d6abb1e96de8.main :
    OrdinaryShellYoungStatement → OrdinaryScalarExcessStatement → OrdinaryShellWindowStatement := by
  intro hYoung hScalar β hβ
  obtain ⟨Cy, hCy, Ny, hNy, hY⟩ := hYoung β hβ
  obtain ⟨Cs, hCs, Ns, hNs, hS⟩ := hScalar β hβ
  obtain ⟨Nlog, hNlog⟩ := logSize_sq_eventually_bound
  have hpowAtTop : Tendsto (fun n : ℕ => (n : ℝ)^(3/5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/5)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nmass, hNmass⟩ := eventually_atTop.1
    (hpowAtTop.eventually (eventually_ge_atTop (2 : ℝ)))
  let N₀ := max 4 (max Ny (max Ns (max Nlog Nmass)))
  let Kbase : ℝ := β^4
  let Kno : ℝ := logCoeff * β / ((β^2/2)^(1/3 : ℝ))
  let Kcross : ℝ := (β^2/2)^(-(4/39 : ℝ)) * β^(5/13 : ℝ)
  let Kyoung : ℝ := Cy * (Kbase + Kno + Kcross + 1)
  let C : ℝ := (1 + Cs) * Kyoung + Cs
  have hlogCoeff : 0 < logCoeff := by
    dsimp [logCoeff]
    positivity
  have hKno : 0 < Kno := by
    dsimp [Kno]
    positivity
  have hKcross : 0 < Kcross := by
    dsimp [Kcross]
    positivity
  have hKbase : 0 < Kbase := by dsimp [Kbase]; positivity
  have hKyoung : 0 < Kyoung := by
    dsimp [Kyoung]
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, N₀, ?_, ?_⟩
  · dsimp [N₀]
    omega
  · intro D hDβ hN hsched hwindow hOrd
    have hn : 0 < D.N := D.positiveSize
    have hn2 : 2 ≤ D.N := by
      dsimp [N₀] at hN
      omega
    have hNyD : Ny ≤ D.N := by
      dsimp [N₀] at hN
      omega
    have hNsD : Ns ≤ D.N := by
      dsimp [N₀] at hN
      omega
    have hNlogD : Nlog ≤ D.N := by
      dsimp [N₀] at hN
      omega
    have hNmassD : Nmass ≤ D.N := by
      dsimp [N₀] at hN
      omega
    have hβpos : 0 < β := by linarith
    have hρpos : 0 < D.ρ := by
      have hstart : 0 < hardStart D.N := by
        rw [hardStart_eq_power]
        exact Real.rpow_pos_of_pos (by exact_mod_cast D.positiveSize) _
      linarith
    have hMlow : (β^2/2) * (D.N:ℝ)^(3/5:ℝ) ≤ clockMass D.N β D.ρ :=
      clockMass_lower_window (β := β) (ρ := D.ρ) hn hwindow
    have hMpos : 0 < clockMass D.N β D.ρ := by
      have hpow : 0 < (D.N : ℝ)^(3/5 : ℝ) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      have hcoef : 0 < β^2/2 := by positivity
      exact (mul_pos hcoef hpow).trans_le hMlow
    have hMlarge : 1 ≤ clockMass D.N β D.ρ := by
      have hp := hNmass D.N hNmassD
      have hpge : (2 : ℝ) ≤ (D.N : ℝ)^(3/5 : ℝ) := hp
      have hβsq : 1 < β^2 := by nlinarith
      have hcoef : 0 ≤ β^2/2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hpge hcoef
      have hcoefbound : β^2 ≤ (β^2/2) * (D.N : ℝ)^(3/5 : ℝ) := by
        nlinarith
      exact (le_of_lt hβsq).trans (hcoefbound.trans hMlow)
    have hMupper : clockMass D.N β D.ρ ≤ (D.N:ℝ)*β^2 := by
      apply clockMass_upper_trial
      exact D.timeRange.2
    have hlog := hNlog D.N hNlogD
    have hs : D.s = (D.N:ℝ)^(-(4/25:ℝ))/β := by
      rw [hsched, scheduledFloor_eq_power]
    have hpadYoung := hY D hDβ hNyD hsched hρpos hOrd hMlarge
    have hBase : baseDefect D.N β D.ρ =
        (clockMass D.N β D.ρ)^(-(2/3:ℝ)) := rfl
    have hBasePos : 0 < baseDefect D.N β D.ρ := by
      rw [hBase]
      exact Real.rpow_pos_of_pos hMpos _
    have hnreal : 0 < (D.N : ℝ) := by exact_mod_cast hn
    have hNinv : (D.N : ℝ)⁻¹ ^ 2 ≤ Kbase * baseDefect D.N β D.ρ := by
      rw [hBase]
      have hpowBase : (clockMass D.N β D.ρ)^(-(2/3:ℝ)) ≥
          (clockMass D.N β D.ρ)^(-1:ℝ) := by
        exact Real.rpow_le_rpow_of_exponent_le hMlarge (by norm_num)
      have hrecip : (D.N : ℝ)⁻¹ ^ 2 ≤ β^4 * (clockMass D.N β D.ρ)^(-1:ℝ) := by
        have hden : 0 < (D.N : ℝ)^2 := by positivity
        have hn1 : 1 ≤ (D.N : ℝ) := by exact_mod_cast (by omega : 1 ≤ D.N)
        have hβ1 : 1 ≤ β := by linarith
        have hβsq : 1 ≤ β^2 := by nlinarith
        have hβfour : β^2 ≤ β^4 := by nlinarith [sq_nonneg (β^2 - 1)]
        have hnSq : (D.N : ℝ) ≤ (D.N : ℝ)^2 := by nlinarith [sq_nonneg ((D.N:ℝ) - 1)]
        have hbig : (D.N:ℝ) * β^2 ≤ β^4 * (D.N:ℝ)^2 := by
          calc
            (D.N:ℝ) * β^2 ≤ (D.N:ℝ) * β^4 := mul_le_mul_of_nonneg_left hβfour (by positivity)
            _ ≤ (D.N:ℝ)^2 * β^4 := mul_le_mul_of_nonneg_right hnSq (by positivity)
            _ = β^4 * (D.N:ℝ)^2 := by ring
        have hMn : clockMass D.N β D.ρ / (D.N:ℝ)^2 ≤ β^4 := by
          exact (div_le_iff₀ hden).2 (hMupper.trans hbig)
        have hrecip' : 1 / (D.N:ℝ)^2 ≤ β^4 / clockMass D.N β D.ρ := by
          rw [le_div_iff₀ hMpos]
          simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hMn
        have hNinvEq : (D.N:ℝ)⁻¹^2 = 1/(D.N:ℝ)^2 := by field_simp
        simpa [hNinvEq, Real.rpow_neg hMpos.le, Real.rpow_one, div_eq_mul_inv] using hrecip'
      calc
        _ ≤ β^4 * (clockMass D.N β D.ρ)^(-1:ℝ) := hrecip
        _ ≤ β^4 * (clockMass D.N β D.ρ)^(-(2/3:ℝ)) :=
          mul_le_mul_of_nonneg_left hpowBase (by positivity)
    have htermNoise := noise_to_base (ρ := D.ρ) hn hβpos hMpos hMlow hs hlog
    have htermNoise' : logSize D.N^2 / (clockMass D.N β D.ρ * D.s) ≤
        Kno * baseDefect D.N β D.ρ := by
      simpa [hBase, Kno] using htermNoise
    have htermCross := cross_to_base hn hβpos hMpos hMlow hs
    have htermCross' : (clockMass D.N β D.ρ)^(-(10/13:ℝ)) * D.s^(-(5/13:ℝ)) ≤
        Kcross * baseDefect D.N β D.ρ := by
      simpa [hBase, Kcross] using htermCross
    have hsumYoung : (D.N:ℝ)⁻¹^2 + logSize D.N^2 /
          (clockMass D.N β D.ρ * D.s) + baseDefect D.N β D.ρ +
          (clockMass D.N β D.ρ)^(-(10/13:ℝ)) * D.s^(-(5/13:ℝ)) ≤
        (Kbase + Kno + Kcross + 1) * baseDefect D.N β D.ρ := by
      calc
        _ ≤ Kbase * baseDefect D.N β D.ρ + Kno * baseDefect D.N β D.ρ +
            baseDefect D.N β D.ρ + Kcross * baseDefect D.N β D.ρ := by
          exact add_le_add (add_le_add (add_le_add hNinv htermNoise') le_rfl) htermCross'
        _ = _ := by ring
    have hYoungBound : paddedDefect D ≤ Kyoung * baseDefect D.N β D.ρ := by
      calc
        paddedDefect D ≤ Cy * ((D.N:ℝ)⁻¹^2 + logSize D.N^2 /
            (clockMass D.N β D.ρ * D.s) + baseDefect D.N β D.ρ +
            (clockMass D.N β D.ρ)^(-(10/13:ℝ)) * D.s^(-(5/13:ℝ))) := hpadYoung
        _ ≤ Cy * ((Kbase + Kno + Kcross + 1) * baseDefect D.N β D.ρ) :=
          mul_le_mul_of_nonneg_left hsumYoung hCy.le
        _ = Kyoung * baseDefect D.N β D.ρ := by
          dsimp [Kyoung]
          ring
    have hExcess := (hS D hDβ hNsD hsched hρpos hOrd).1
    have hpadNonneg : 0 ≤ paddedDefect D := by
      unfold paddedDefect
      have hdef : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
        D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
      positivity
    have hs5 : 0 ≤ D.s^5 := pow_nonneg D.floorRange.1.le 5
    have hSum : paddedDefect D + scalarExcess β D.profile.val ≤
        C * (baseDefect D.N β D.ρ + D.s^5) := by
      have hstep : paddedDefect D + scalarExcess β D.profile.val ≤
          (1 + Cs) * paddedDefect D + Cs * D.s^5 := by
        calc
          _ ≤ paddedDefect D + Cs * (paddedDefect D + D.s^5) :=
            add_le_add le_rfl hExcess
          _ = _ := by ring
      have hA : 0 ≤ 1 + Cs := by linarith
      have hYoungStep : (1 + Cs) * paddedDefect D + Cs * D.s^5 ≤
          (1 + Cs) * (Kyoung * baseDefect D.N β D.ρ) + Cs * D.s^5 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hYoungBound hA) le_rfl
      have hlast : (1 + Cs) * (Kyoung * baseDefect D.N β D.ρ) + Cs * D.s^5 ≤
          ((1 + Cs) * Kyoung + Cs) * (baseDefect D.N β D.ρ + D.s^5) := by
        have hpos : 0 ≤ (1 + Cs) * Kyoung * D.s^5 + Cs * baseDefect D.N β D.ρ :=
          add_nonneg (mul_nonneg (mul_nonneg hA hKyoung.le) hs5)
            (mul_nonneg hCs.le hBasePos.le)
        calc
          _ ≤ _ + ((1 + Cs) * Kyoung * D.s^5 + Cs * baseDefect D.N β D.ρ) :=
            le_add_of_nonneg_right hpos
          _ = _ := by ring
      calc
        _ ≤ (1 + Cs) * paddedDefect D + Cs * D.s^5 := hstep
        _ ≤ (1 + Cs) * (Kyoung * baseDefect D.N β D.ρ) + Cs * D.s^5 := hYoungStep
        _ ≤ C * (baseDefect D.N β D.ρ + D.s^5) := by simpa [C] using hlast
    have hPadBase : paddedDefect D ≤ C * baseDefect D.N β D.ρ := by
      have hKleC : Kyoung ≤ C := by
        dsimp [C]
        calc
          Kyoung ≤ Kyoung + Cs * Kyoung := le_add_of_nonneg_right (mul_nonneg hCs.le hKyoung.le)
          _ ≤ Kyoung + Cs * Kyoung + Cs := le_add_of_nonneg_right hCs.le
          _ = (1 + Cs) * Kyoung + Cs := by ring
      exact hYoungBound.trans (mul_le_mul_of_nonneg_right hKleC hBasePos.le)
    exact ⟨hSum, hPadBase⟩

end SKUpper
