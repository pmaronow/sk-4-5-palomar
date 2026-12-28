module
public import SX.Long.Statements.PathBase
import UActualMoments
import KPlacementRectangleWeight
import SKUpper.Assemblies.VI.HardPhysicalTraceV3

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper

private theorem one_le_logSize' (N : ℕ) : 1 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h1 : 0 ≤ Real.log (2 + (N:ℝ)) := Real.log_nonneg (by linarith)
  linarith

private theorem depth_le_logSize' (N : ℕ) :
    (SKSharp.Long.depth N : ℝ) ≤ 31 * SKUpper.logSize N := by
  have hL := one_le_logSize' N
  have h : (SKSharp.Long.depth N : ℝ) < 30 * SKUpper.logSize N + 1 := by
    unfold SKSharp.Long.depth
    exact Nat.ceil_lt_add_one (by linarith)
  linarith

private theorem sq_le_two_pow_depth' (N : ℕ) (hN : 1 ≤ N) :
    (N:ℝ)^2 ≤ (2:ℝ)^(SKSharp.Long.depth N) := by
  have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlogN : Real.log (N:ℝ) ≤ Real.log (2 + (N:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogN0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg h1
  have hd : 30 * SKUpper.logSize N ≤ (SKSharp.Long.depth N : ℝ) := by
    unfold SKSharp.Long.depth
    exact Nat.le_ceil _
  have hL : SKUpper.logSize N = 1 + Real.log (2 + (N:ℝ)) := rfl
  rw [hL] at hd
  have hlog2 : (69/100:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hd0 : (0:ℝ) ≤ (SKSharp.Long.depth N : ℝ) := by linarith
  have hA : (69/100:ℝ) * (SKSharp.Long.depth N : ℝ) ≤ (SKSharp.Long.depth N : ℝ) * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2.le hd0]
  have key : Real.log ((N:ℝ)^2) ≤ Real.log ((2:ℝ)^(SKSharp.Long.depth N)) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hpos : (0:ℝ) < (N:ℝ)^2 := by positivity
  exact (Real.log_le_log_iff hpos (by positivity)).1 key

private theorem neg_log_scheduledFloor' (n : ℕ) (β : ℝ) (hn : 1 ≤ n) (hβ : 0 < β) :
    -Real.log (SKUpper.scheduledFloor n β) = (4/25) * Real.log (n:ℝ) + Real.log β := by
  have hn' : (0:ℝ) < (n:ℝ) := by
    have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  unfold SKUpper.scheduledFloor SKUpper.scheduledTilt
  rw [Real.log_div (Real.rpow_pos_of_pos hn' _).ne' hβ.ne', Real.log_rpow hn']
  ring

private theorem longitudinal_nonneg' (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.longitudinal D q := by
  unfold SKUpper.longitudinal
  exact integral_nonneg (fun z => sq_nonneg _)

private theorem thermalSquare_nonneg' (D : SKUpper.Trial) (q : SKUpper.Level) :
    0 ≤ SKUpper.physicalThermalSquare D q := by
  unfold SKUpper.physicalThermalSquare
  exact integral_nonneg (fun z => sq_nonneg _)

public theorem Budget : SKSharp.Long.BudgetStatement := by
  unfold SKSharp.Long.BudgetStatement
  intro β hβ
  have hth : SKUpper.BandThermalTraceStatement := SKSharp.closedMomentInputs.thermal
  unfold SKUpper.BandThermalTraceStatement at hth
  obtain ⟨-, hT0⟩ := hth
  obtain ⟨CT, hCT, hT⟩ := hT0 β (by linarith)
  obtain ⟨C, hC64, hCCT, hClog⟩ : ∃ C : ℝ, 64 ≤ C ∧ CT ≤ C ∧ |Real.log β| + 1 ≤ C :=
    ⟨max 64 (max CT (|Real.log β| + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨k, hk1, hkCT⟩ : ∃ k : ℝ, 1 ≤ k ∧ CT ≤ k :=
    ⟨max 1 CT, le_max_left _ _, le_max_right _ _⟩
  refine ⟨C, k, by linarith, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈2 * β^2⌉₊ + 2)] with n hn
  have hn1 : 2 * β^2 ≤ (n:ℝ) := by
    have h1 := Nat.le_ceil (2 * β^2)
    have h2 : (⌈2 * β^2⌉₊ : ℝ) ≤ (n:ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ 2) hn)
    linarith
  intro D hDN hDβ hDs hMom hGeo hMass i hi t ht
  subst hDN
  have hM := hMom
  unfold MomentTrial at hM
  obtain ⟨hN2, hβ1, hρ0, -⟩ := hM
  have hGeo' := hGeo
  unfold VarianceClockGeometry at hGeo'
  have hφ := hGeo'.2.2.2.2.1
  have hD0 : (0:ℝ) < (D.N:ℝ) := by exact_mod_cast (by omega : 0 < D.N)
  have hD1 : (1:ℝ) ≤ (D.N:ℝ) := by exact_mod_cast (by omega : 1 ≤ D.N)
  have hβ0 : 0 < D.β := by linarith
  have hs0 : 0 < D.s := D.floorRange.1
  have hρ1 : D.ρ ≤ 1 := D.timeRange.2
  have hNR : 2 * D.β^2 ≤ (D.N:ℝ) := by rw [hDβ]; exact hn1
  have hL1 := one_le_logSize' D.N
  have hL0 : 0 ≤ SKUpper.logSize D.N := by linarith
  have hC0 : (0:ℝ) ≤ C := by linarith
  have hP : 1 ≤ SKUpper.logSize D.N ^ k := Real.one_le_rpow hL1 (by linarith)
  have hLk : SKUpper.logSize D.N ≤ SKUpper.logSize D.N ^ k := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hk1
    rwa [Real.rpow_one] at this
  have hLCT : SKUpper.logSize D.N ^ CT ≤ SKUpper.logSize D.N ^ k :=
    Real.rpow_le_rpow_of_exponent_le hL1 hkCT
  have hCt : C * SKUpper.logSize D.N ^ k ≤ t := ht
  have hCL : C * SKUpper.logSize D.N ≤ C * SKUpper.logSize D.N ^ k :=
    mul_le_mul_of_nonneg_left hLk hC0
  have hCP : C ≤ C * SKUpper.logSize D.N ^ k := le_mul_of_one_le_right hC0 hP
  have hCP1 : 1 ≤ C * SKUpper.logSize D.N ^ k := by linarith
  have hT64 : 64 ≤ t := by linarith
  have hX : CT * SKUpper.logSize D.N ^ CT ≤ t^2 := by
    have hCTP : CT * SKUpper.logSize D.N ^ CT ≤ C * SKUpper.logSize D.N ^ k := by
      have h1 : CT * SKUpper.logSize D.N ^ CT ≤ CT * SKUpper.logSize D.N ^ k :=
        mul_le_mul_of_nonneg_left hLCT hCT.le
      have h2 : CT * SKUpper.logSize D.N ^ k ≤ C * SKUpper.logSize D.N ^ k :=
        mul_le_mul_of_nonneg_right hCCT (by linarith)
      linarith
    have hsq : (C * SKUpper.logSize D.N ^ k) * (C * SKUpper.logSize D.N ^ k) ≤ t * t :=
      mul_self_le_mul_self (by linarith) hCt
    have h3 : C * SKUpper.logSize D.N ^ k ≤
        (C * SKUpper.logSize D.N ^ k) * (C * SKUpper.logSize D.N ^ k) :=
      le_mul_of_one_le_right (by linarith) hCP1
    nlinarith
  have hM0 : 0 ≤ SKUpper.clockMass D.N D.β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_nonneg hD0.le (mul_nonneg (sq_nonneg _) hρ0.le)
  have hv : 0 < SKUpper.bandValue D.s i :=
    mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) i) hs0
  refine ⟨hMom, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro q
    exact SKSharp.Heat.Placement.trialFree_atomless D hφ hMass q
  ·
    exact hT64
  ·
    exact ⟨hv, hi⟩
  ·
    show (0:ℝ) < (D.N:ℝ) * (D.β^2 * D.ρ)
    exact mul_pos hD0 (mul_pos (pow_pos hβ0 2) hρ0)
  ·
    show (SKSharp.Long.depth D.N : ℝ) ≤ t
    have h31 : 31 * SKUpper.logSize D.N ≤ C * SKUpper.logSize D.N :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    have := depth_le_logSize' D.N
    linarith
  ·
    show 2 * ((D.N:ℝ) * (D.β^2 * D.ρ)) ≤ (2:ℝ)^(SKSharp.Long.depth D.N)
    have hsq := sq_le_two_pow_depth' D.N (by omega)
    have h1 : D.β^2 * D.ρ ≤ D.β^2 := mul_le_of_le_one_right (sq_nonneg _) hρ1
    have h3 : (D.N:ℝ) * (2 * D.β^2) ≤ (D.N:ℝ) * (D.N:ℝ) :=
      mul_le_mul_of_nonneg_left hNR hD0.le
    have h4 : (D.N:ℝ) * (D.β^2 * D.ρ) ≤ (D.N:ℝ) * D.β^2 :=
      mul_le_mul_of_nonneg_left h1 hD0.le
    nlinarith
  ·
    rw [hDs, neg_log_scheduledFloor' D.N β (by omega) (by linarith)]
    have hlogN : Real.log (D.N:ℝ) ≤ Real.log (2 + (D.N:ℝ)) :=
      Real.log_le_log hD0 (by linarith)
    have hlogN0 : 0 ≤ Real.log (D.N:ℝ) := Real.log_nonneg hD1
    have hLdef : SKUpper.logSize D.N = 1 + Real.log (2 + (D.N:ℝ)) := rfl
    have h6 : Real.log (D.N:ℝ) ≤ SKUpper.logSize D.N := by linarith
    have hb : Real.log β ≤ |Real.log β| * SKUpper.logSize D.N := by
      have h5 := le_abs_self (Real.log β)
      have h7 : |Real.log β| ≤ |Real.log β| * SKUpper.logSize D.N :=
        le_mul_of_one_le_right (abs_nonneg _) hL1
      linarith
    have hcl : (|Real.log β| + 1) * SKUpper.logSize D.N ≤ C * SKUpper.logSize D.N :=
      mul_le_mul_of_nonneg_right hClog hL0
    nlinarith
  ·
    obtain ⟨-, hint⟩ := hT D hDβ hMom
    have hint' := hint (SKUpper.bandValue D.s i) hv
    have hI := (SKUpper.physicalTraceDecompositionV3 D hρ0).combinedThermalIntegrable
    have hmono : (∫ q in {q : Level | SKUpper.bandValue D.s i ≤ SKUpper.cdf D q},
        SKUpper.longitudinal D q ∂SKUpper.freeMeasure D) ≤
        ∫ q in {q : Level | SKUpper.bandValue D.s i ≤ SKUpper.cdf D q},
          (SKUpper.longitudinal D q + SKUpper.physicalThermalSquare D q) ∂SKUpper.freeMeasure D := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun q => longitudinal_nonneg' D q)
      · exact hI.integrableOn
      · exact ae_of_all _ (fun q => le_add_of_nonneg_right (thermalSquare_nonneg' D q))
    have hMv : 0 ≤ SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s i :=
      mul_nonneg hM0 hv.le
    have hdiv : CT * SKUpper.logSize D.N ^ CT /
        (SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s i) ≤
        t^2 / (SKUpper.clockMass D.N D.β D.ρ * SKUpper.bandValue D.s i) :=
      div_le_div_of_nonneg_right hX hMv
    exact hmono.trans (hint'.trans hdiv)
  ·
    intro q hq
    obtain ⟨hpt, -⟩ := hT D hDβ hMom
    have h1 := hpt q hq
    have h2 : SKUpper.longitudinal D q ≤
        SKUpper.longitudinal D q + SKUpper.physicalThermalSquare D q :=
      le_add_of_nonneg_right (thermalSquare_nonneg' D q)
    have hMc : 0 ≤ SKUpper.clockMass D.N D.β D.ρ * SKUpper.cdf D q ^ 2 :=
      mul_nonneg hM0 (sq_nonneg _)
    have h3 : CT * SKUpper.logSize D.N ^ CT /
        (SKUpper.clockMass D.N D.β D.ρ * SKUpper.cdf D q ^ 2) ≤
        t^2 / (SKUpper.clockMass D.N D.β D.ρ * SKUpper.cdf D q ^ 2) :=
      div_le_div_of_nonneg_right hX hMc
    exact h2.trans (h1.trans h3)

end SKSharp.Long.Proofs
