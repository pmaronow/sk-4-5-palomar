module
public import SX.Short.Statements.ShellBounds

namespace SKSharp.Short.Proofs

open MeasureTheory

private lemma logSize_nonneg' (N : ℕ) : 0 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h2 : (1:ℝ) ≤ 2 + (N:ℝ) := by linarith
  have := Real.log_nonneg h2
  linarith

private lemma sq_le_shift (d L : ℝ) (hd : 0 ≤ d) (hL : 0 ≤ L) :
    L^2 ≤ (d + L + 1)^2 := by
  nlinarith [mul_nonneg hd hL, mul_nonneg hd hd, mul_nonneg hL hL]

private lemma nu_moment_bound {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (j : ℕ) (p : ℝ)
    (hB : SKSharp.Shell.Base x)
    (hr : SKSharp.Shell.rates x j)
    (hc : SKSharp.Shell.comparison x j)
    (hs : SKSharp.Shell.selfPaid x j)
    (ht : SKSharp.Shell.thermal x j)
    (hp : p ∈ SKSharp.Shell.low) :
    Integrable (x.rMoment p) (SKSharp.Shell.ν x) ∧
      ∫ q, |x.rMoment p q| ∂(SKSharp.Shell.ν x) ≤ 16 * ((j:ℝ) * x.v * x.radiusV ^ p) := by
  obtain ⟨hr1, -, -⟩ := hr
  obtain ⟨hint, hpair⟩ := hc
  have hI : Integrable (x.rMoment p) (SKSharp.Shell.ν x) :=
    hint p (Finset.mem_insert_of_mem hp)
  obtain ⟨hpi, hle⟩ := hpair p hp
  obtain ⟨_, hsL⟩ := hs p hp
  obtain ⟨hTi, hTL⟩ := ht
  have hsL' : ∫ q, |SKSharp.Shell.predictor x p q| ∂(SKSharp.Shell.ν x)
      ≤ (j:ℝ) * x.v * x.radiusV ^ p := hsL
  have hTL' : ∫ q, |SKUpper.physicalThermalSquare x.D q| ∂(SKSharp.Shell.ν x)
      ≤ (j:ℝ) * (SKUpper.logSize x.D.N) ^ 2 * x.radiusV ^ 3 := hTL
  have hR0 := hr1 p hp
  have hL0 : 0 ≤ SKUpper.logSize x.D.N := logSize_nonneg' _
  have hD0 : (0:ℝ) ≤ ((SKSharp.Shell.depth x : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrad : 0 < x.radiusV := hB.rad.1
  have hr3 : 0 ≤ x.radiusV ^ 3 := pow_nonneg (le_of_lt hrad) 3
  have hsq : (SKUpper.logSize x.D.N) ^ 2 * x.radiusV ^ 3 ≤ x.v * x.radiusV ^ p :=
    (mul_le_mul_of_nonneg_right (sq_le_shift _ _ hD0 hL0) hr3).trans hR0
  have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg _
  have hth : ∫ q, SKUpper.physicalThermalSquare x.D q ∂(SKSharp.Shell.ν x)
      ≤ (j:ℝ) * x.v * x.radiusV ^ p := by
    have h1 := (integral_mono hTi hTi.abs (fun q => le_abs_self _)).trans hTL'
    have h2 : (j:ℝ) * (SKUpper.logSize x.D.N) ^ 2 * x.radiusV ^ 3
        ≤ (j:ℝ) * (x.v * x.radiusV ^ p) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq hj
    have h3 : (j:ℝ) * (x.v * x.radiusV ^ p) = (j:ℝ) * x.v * x.radiusV ^ p := by ring
    linarith
  have hpred : ∫ q, SKSharp.Shell.predictor x p q ∂(SKSharp.Shell.ν x)
      ≤ (j:ℝ) * x.v * x.radiusV ^ p :=
    (integral_mono hpi hpi.abs (fun q => le_abs_self _)).trans hsL'
  have hgi : Integrable
      (fun q => 8 * (SKSharp.Shell.predictor x p q + SKUpper.physicalThermalSquare x.D q))
      (SKSharp.Shell.ν x) :=
    (hpi.add hTi).const_mul 8
  have hmono : ∫ q, x.rMoment p q ∂(SKSharp.Shell.ν x)
      ≤ ∫ q, 8 * (SKSharp.Shell.predictor x p q + SKUpper.physicalThermalSquare x.D q)
          ∂(SKSharp.Shell.ν x) :=
    integral_mono hI hgi (fun q => hle q)
  have hsum : ∫ q, 8 * (SKSharp.Shell.predictor x p q + SKUpper.physicalThermalSquare x.D q)
        ∂(SKSharp.Shell.ν x)
      = 8 * ∫ q, SKSharp.Shell.predictor x p q ∂(SKSharp.Shell.ν x)
        + 8 * ∫ q, SKUpper.physicalThermalSquare x.D q ∂(SKSharp.Shell.ν x) := by
    rw [integral_const_mul, integral_add hpi hTi, mul_add]
  have hnn : ∀ q, 0 ≤ x.rMoment p q := by
    intro q
    unfold SKSharp.ShortCase.rMoment
    exact integral_nonneg fun z => Real.rpow_nonneg (abs_nonneg _) _
  have habs' : ∫ q, |x.rMoment p q| ∂(SKSharp.Shell.ν x)
      = ∫ q, x.rMoment p q ∂(SKSharp.Shell.ν x) := by
    congr 1
    funext q
    exact abs_of_nonneg (hnn q)
  refine ⟨hI, ?_⟩
  rw [habs']
  linarith [hmono, hsum, hpred, hth]

public theorem ShellTransfer : SKSharp.Shell.ShellTransferStatement := by
  unfold SKSharp.Shell.ShellTransferStatement SKSharp.Shell.Step
  intro s j
  refine Filter.eventually_atTop.2 ⟨16 * j + 1, fun k hk =>
    Filter.eventually_atTop.2 ⟨0, fun n _ x hA _ hP => ?_⟩⟩
  obtain ⟨⟨⟨hB0, hr⟩, hc⟩, ⟨hs, ht⟩⟩ := hP
  have hB : SKSharp.Shell.Base x := hB0
  have hk16 : (16:ℝ) * (j:ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (show 16 * j ≤ k by omega)
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (show 1 ≤ k by omega)
  have hA1 : (1:ℝ) ≤ x.A := le_trans hk1 hA
  have hAfac : (1:ℝ) ≤ x.A ^ (1/20:ℝ) := Real.one_le_rpow hA1 (by norm_num)
  have hpos : 0 < x.v := hB.pos
  have hrad : 0 < x.radiusV := hB.rad.1
  have hcov : x.η₀ ≤ SKSharp.Shell.ν x := hB.cover
  have key : ∀ p ∈ SKSharp.Shell.low, Integrable (x.rMoment p) (SKSharp.Shell.ν x) ∧
      ∫ q, |x.rMoment p q| ∂(SKSharp.Shell.ν x)
        ≤ (k:ℝ) * x.v * x.radiusV ^ p * x.A ^ (1/20:ℝ) := by
    intro p hp
    obtain ⟨hI, hL⟩ := nu_moment_bound x j p hB0 hr hc hs ht hp
    refine ⟨hI, hL.trans ?_⟩
    have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg _
    have hvr : 0 ≤ x.v * x.radiusV ^ p := mul_nonneg (le_of_lt hpos) (Real.rpow_nonneg (le_of_lt hrad) _)
    have hkv : 0 ≤ (k:ℝ) * x.v * x.radiusV ^ p :=
      mul_nonneg (mul_nonneg hk0 (le_of_lt hpos)) (Real.rpow_nonneg (le_of_lt hrad) _)
    have h1 : 16 * ((j:ℝ) * x.v * x.radiusV ^ p) ≤ (k:ℝ) * x.v * x.radiusV ^ p := by
      have e1 : 16 * ((j:ℝ) * x.v * x.radiusV ^ p) = (16 * (j:ℝ)) * (x.v * x.radiusV ^ p) := by
        ring
      have e2 : (k:ℝ) * x.v * x.radiusV ^ p = (k:ℝ) * (x.v * x.radiusV ^ p) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hk16 hvr
    have h2 : (k:ℝ) * x.v * x.radiusV ^ p
        ≤ (k:ℝ) * x.v * x.radiusV ^ p * x.A ^ (1/20:ℝ) :=
      le_mul_of_one_le_right hkv hAfac
    linarith
  show x.lowShell x.η₀ k ∧ x.lowShell (SKSharp.Shell.ν x) k
  refine ⟨?_, ?_⟩
  · unfold SKSharp.ShortCase.lowShell
    intro p hp
    obtain ⟨hI, hL⟩ := key p hp
    unfold SKSharp.ShortBill
    refine ⟨hI.mono_measure hcov, ?_⟩
    show ∫ q, |x.rMoment p q| ∂x.η₀ ≤ _
    exact (integral_mono_measure hcov (ae_of_all _ (fun q => abs_nonneg (x.rMoment p q)))
      hI.abs).trans hL
  · unfold SKSharp.ShortCase.lowShell
    intro p hp
    obtain ⟨hI, hL⟩ := key p hp
    unfold SKSharp.ShortBill
    refine ⟨hI, ?_⟩
    show ∫ q, |x.rMoment p q| ∂(SKSharp.Shell.ν x) ≤ _
    exact hL

end SKSharp.Short.Proofs
