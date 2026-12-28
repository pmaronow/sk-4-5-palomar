module
public import SKPortable.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Filter
open scoped Topology

public theorem SKPortable.W.K_P_VI_8_2_logDecay_247330b6dd3c.main :
    SKPortable.LogPowerDecayStatement := by
  intro d margin tolerance hd hmargin htolerance
  let eps : ℝ := tolerance / (3 : ℝ) ^ d
  have hthree : 0 < (3 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) d
  have heps : 0 < eps := div_pos htolerance hthree
  have hLittle : (fun x : ℝ => Real.log x ^ d) =o[atTop] fun x : ℝ => x ^ margin :=
    isLittleO_log_rpow_rpow_atTop d hmargin
  have hBound : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ d‖ ≤ eps * ‖x ^ margin‖ :=
    Asymptotics.isLittleO_iff.mp hLittle heps
  have hBoundNat : ∀ᶠ N : ℕ in atTop,
      ‖Real.log (N : ℝ) ^ d‖ ≤ eps * ‖(N : ℝ) ^ margin‖ := by
    exact tendsto_natCast_atTop_atTop.eventually hBound
  have hLogNat : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) := by
    have hTendsto : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hTendsto.eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hBoundNat.and hLogNat).and (eventually_ge_atTop (2 : ℕ)))
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨⟨hB, hL⟩, hN2⟩ := hN₀ N hN
  refine ⟨hN2, ?_⟩
  have hx : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hxpos : 0 < (N : ℝ) := by linarith
  have hlogtwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hlogarg : Real.log (2 + (N : ℝ)) ≤ Real.log 2 + Real.log (N : ℝ) := by
    calc
      Real.log (2 + (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) := by
        apply Real.log_le_log (by positivity)
        nlinarith
      _ = Real.log 2 + Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hxpos)]
  have hsize : SKPortable.logSize N ≤ 3 * Real.log (N : ℝ) := by
    dsimp [SKPortable.logSize]
    linarith
  have harg : 1 ≤ 2 + (N : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := le_trans (by norm_num) hL
  have hsize_nonneg : 0 ≤ SKPortable.logSize N := by
    dsimp [SKPortable.logSize]
    exact add_nonneg (by norm_num) (Real.log_nonneg harg)
  have hpow : SKPortable.logSize N ^ d ≤
      (3 : ℝ) ^ d * Real.log (N : ℝ) ^ d := by
    calc
      SKPortable.logSize N ^ d ≤ (3 * Real.log (N : ℝ)) ^ d :=
        Real.rpow_le_rpow hsize_nonneg hsize hd
      _ = (3 : ℝ) ^ d * Real.log (N : ℝ) ^ d :=
        Real.mul_rpow (by norm_num) hlog_nonneg
  have hBound' : Real.log (N : ℝ) ^ d ≤ eps * (N : ℝ) ^ margin := by
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog_nonneg d),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le margin)] using hB
  have hsmall : Real.log (N : ℝ) ^ d * ((N : ℝ) ^ margin)⁻¹ ≤ eps := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hxpos margin)).2 hBound'
  calc
    SKPortable.logSize N ^ d * (N : ℝ) ^ (-margin) ≤
        ((3 : ℝ) ^ d * Real.log (N : ℝ) ^ d) * (N : ℝ) ^ (-margin) :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hxpos.le _)
    _ = (3 : ℝ) ^ d *
        (Real.log (N : ℝ) ^ d * ((N : ℝ) ^ margin)⁻¹) := by
      rw [Real.rpow_neg hxpos.le margin]
      ring
    _ ≤ (3 : ℝ) ^ d * eps :=
      mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg (by norm_num) d)
    _ = tolerance := by
      dsimp [eps]
      field_simp [ne_of_gt hthree]

end
