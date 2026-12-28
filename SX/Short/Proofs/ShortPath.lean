module
public import SX.Short.Statements.Mixed
public import SX.Short.Statements.MovingKernel
public import EnergyMinkowski
public import UShortLinearPin
public import UClippedPhysical
public import ShortThermalTrace
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper
open scoped ENNReal

noncomputable section

private def dGap (D : Trial) (z : Sample D × Level) : ℝ :=
  SKSharp.UpperFlank.rawPlanted D z.2 z.1 - centeredSelf D z.2 z.1

private theorem rawPlanted_joint_lam (D : Trial) :
    Measurable (fun z : Level × Sample D => SKSharp.UpperFlank.rawPlanted D z.1 z.2) := by
  have h := SKSharp.UpperFlank.rawPlanted_joint D
  rw [Function.uncurry_def] at h
  exact h

private theorem pair_measurable {S : Type*} [MeasurableSpace S] (Y B : Level → S → ℝ)
    (hY : Measurable (fun z : Level × S => Y z.1 z.2))
    (hB : Measurable (fun z : Level × S => B z.1 z.2)) :
    Measurable (fun z : S × Level => Y z.2 z.1 - B z.2 z.1) :=
  (hY.comp measurable_swap).sub (hB.comp measurable_swap)

private theorem slice_measurable {S : Type*} [MeasurableSpace S] (Y : Level → S → ℝ)
    (hY : Measurable (fun z : Level × S => Y z.1 z.2)) (p : S) :
    Measurable (fun q : Level => Y q p) :=
  hY.comp measurable_prodMk_right

private theorem dGap_measurable (D : Trial) : Measurable (dGap D) :=
  pair_measurable (SKSharp.UpperFlank.rawPlanted D) (centeredSelf D)
    (rawPlanted_joint_lam D) (SKSharp.actualCenteredSelf_joint D)

private theorem rawPlanted_slice (D : Trial) (p : Sample D) :
    Measurable (fun q : Level => SKSharp.UpperFlank.rawPlanted D q p) :=
  slice_measurable (SKSharp.UpperFlank.rawPlanted D) (rawPlanted_joint_lam D) p

private theorem centeredSelf_slice (D : Trial) (p : Sample D) :
    Measurable (fun q : Level => centeredSelf D q p) :=
  slice_measurable (centeredSelf D) (SKSharp.actualCenteredSelf_joint D) p

private theorem dGap_abs_le (D : Trial) (z : Sample D × Level) : |dGap D z| ≤ 5 := by
  have h1 := abs_le.mp (SKSharp.UpperFlank.rawPlanted_bound D z.2 z.1)
  have h2 := abs_le.mp (SKSharp.actualCenteredSelf_abs_le D z.2 z.1)
  unfold dGap
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem dev_sq_le_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    ∫ z, (SKSharp.UpperFlank.rawPlanted D q z - centeredSelf D q z) ^ 2 ∂physicalLaw D ≤
      2 * physicalThermalSquare D q := by
  have hq : ∫ z, (SKSharp.UpperFlank.rawPlanted D q z - centeredSelf D q z) ^ 2
      ∂physicalLaw D = 4 * longitudinal D q := by
    simp_rw [SKSharp.UpperFlank.rawPlanted_minus_prefix, mul_pow,
      show (2:ℝ) ^ 2 = 4 by norm_num, integral_const_mul]
    rfl
  rw [hq, (SKSharp.native.thermal.1 D hN hρ).2]
  have h := (SKSharp.Thermal.traceChain D hN hρ q).2.1
  linarith only [h]

private theorem integrable_of_bdd {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [IsFiniteMeasure ν] {f : T → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)

private theorem sq_integral_le_of_lpNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (L : Ω → ℝ) (hL : Measurable L) (hL0 : ∀ x, 0 ≤ L x) (M : ℝ)
    (hM : lpNorm L ((2:ℕ):ℝ≥0∞) P ≤ M) :
    ∫ x, L x ^ 2 ∂P ≤ M ^ 2 := by
  have h := lpNorm_eq_integral_norm_rpow_toReal (μ := P) (f := L) (p := ((2:ℕ):ℝ≥0∞))
    (by norm_num) (by simp) hL.aestronglyMeasurable
  have e : ((2:ℕ):ℝ≥0∞).toReal = 2 := by simp
  have hn : ∀ x, ‖L x‖ ^ (2:ℝ) = L x ^ 2 := fun x => by
    rw [Real.norm_of_nonneg (hL0 x), Real.rpow_two]
  simp only [e, hn] at h
  have hX : 0 ≤ ∫ x, L x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  have hsq : lpNorm L ((2:ℕ):ℝ≥0∞) P ^ 2 = ∫ x, L x ^ 2 ∂P := by
    rw [h]
    have := Real.rpow_inv_natCast_pow hX (n := 2) two_ne_zero
    simpa using this
  rw [← hsq]
  exact pow_le_pow_left₀ lpNorm_nonneg hM 2

private theorem weighted_L2_le {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {ν : Measure T} [IsProbabilityMeasure P] [IsFiniteMeasure ν]
    (d : Ω × T → ℝ) (hd : Measurable d) (C : ℝ) (hdC : ∀ z, |d z| ≤ C)
    (a : T → ℝ) (ha : Measurable a) (ha1 : ∀ y, |a y| ≤ 1)
    (A : T → ℝ) (hA : Integrable A ν) (hA0 : ∀ y, 0 ≤ A y)
    (hM : ∀ y, ∫ x, d (x, y) ^ 2 ∂P ≤ A y ^ 2) :
    Measurable (fun x => ∫ y, a y * d (x, y) ∂ν) ∧
    (∀ x, |∫ y, a y * d (x, y) ∂ν| ≤ C * ν.real univ) ∧
    ∫ x, (∫ y, a y * d (x, y) ∂ν) ^ 2 ∂P ≤ (∫ y, A y ∂ν) ^ 2 := by
  have hFm : Measurable (fun z : Ω × T => |a z.2| * |d z|) :=
    (continuous_abs.measurable.comp (ha.comp measurable_snd)).mul
      (continuous_abs.measurable.comp hd)
  have hFB : ∀ z : Ω × T, |a z.2| * |d z| ∈ Icc (0:ℝ) C := fun z =>
    ⟨mul_nonneg (abs_nonneg _) (abs_nonneg _), by
      have := mul_le_mul (ha1 z.2) (hdC z) (abs_nonneg _) zero_le_one
      linarith⟩
  have hdsq : ∀ y, Integrable (fun x => d (x, y) ^ 2) P := fun y =>
    Integrable.of_bound ((hd.comp measurable_prodMk_right).pow_const 2).aestronglyMeasurable
      (C ^ 2) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdC _) 2)
  have hFsq : ∀ z : Ω × T, (|a z.2| * |d z|) ^ 2 ≤ d z ^ 2 := fun z => by
    have h1 : |a z.2| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (ha1 z.2)
    rw [mul_pow, ← sq_abs (d z)]
    exact mul_le_of_le_one_left (sq_nonneg _) h1
  have hM' : ∀ᵐ y ∂ν, ∫ x, (|a y| * |d (x, y)|) ^ 2 ∂P ≤ A y ^ 2 :=
    ae_of_all _ fun y =>
      (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hdsq y)
        (ae_of_all _ fun x => hFsq (x, y))).trans (hM y)
  have hEnv := SKSharp.Energy.integral_lpNorm_le_envelope (P := P) (ν := ν)
    (fun z : Ω × T => |a z.2| * |d z|) hFm C hFB 2 (by norm_num) A hA (ae_of_all _ hA0) hM'
  have hLm : Measurable (fun x => ∫ y, |a y| * |d (x, y)| ∂ν) :=
    hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hL0 : ∀ x, 0 ≤ ∫ y, |a y| * |d (x, y)| ∂ν := fun x =>
    integral_nonneg fun y => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hLB : ∀ x, ∫ y, |a y| * |d (x, y)| ∂ν ≤ C * ν.real univ := fun x => by
    have h : ‖∫ y, |a y| * |d (x, y)| ∂ν‖ ≤ C * ν.real univ :=
      norm_integral_le_of_norm_le_const (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact (hFB (x, y)).2)
    rwa [Real.norm_of_nonneg (hL0 x)] at h
  have hsqL := sq_integral_le_of_lpNorm P (fun x => ∫ y, |a y| * |d (x, y)| ∂ν) hLm hL0
    (∫ y, A y ∂ν) hEnv
  have hGm : Measurable (fun x => ∫ y, a y * d (x, y) ∂ν) :=
    ((ha.comp measurable_snd).mul hd).stronglyMeasurable.integral_prod_right'.measurable
  have hGabs : ∀ x, |∫ y, a y * d (x, y) ∂ν| ≤ ∫ y, |a y| * |d (x, y)| ∂ν := fun x =>
    abs_integral_le_integral_abs.trans
      (le_of_eq (integral_congr_ae (ae_of_all _ fun y => abs_mul _ _)))
  have hGsq : ∀ x, (∫ y, a y * d (x, y) ∂ν) ^ 2 ≤ (∫ y, |a y| * |d (x, y)| ∂ν) ^ 2 :=
    fun x => by
      have h := abs_le.mp (hGabs x)
      exact sq_le_sq' h.1 h.2
  have hLint : Integrable (fun x => (∫ y, |a y| * |d (x, y)| ∂ν) ^ 2) P :=
    Integrable.of_bound (hLm.pow_const 2).aestronglyMeasurable ((C * ν.real univ) ^ 2)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [hL0 x, hLB x]) (hLB x))
  have hGsq_int : ∫ x, (∫ y, a y * d (x, y) ∂ν) ^ 2 ∂P ≤
      ∫ x, (∫ y, |a y| * |d (x, y)| ∂ν) ^ 2 ∂P :=
    integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hLint (ae_of_all _ hGsq)
  exact ⟨hGm, fun x => (hGabs x).trans (hLB x), hGsq_int.trans hsqL⟩

private theorem gap_transfer (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (T R : ℝ)
    (hTi : Integrable (fun q => Real.sqrt (physicalThermalSquare D q)) ν)
    (hTs : ∫ q, Real.sqrt (physicalThermalSquare D q) ∂ν ≤ T)
    (a : Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1)
    (hFr : MemLp (fun p => ∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) 2
      (physicalLaw D))
    (hFr2 : ∫ p, (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) ^ 2
      ∂physicalLaw D ≤ R) :
    Integrable (fun p => (∫ q, a q * centeredSelf D q p ∂ν) ^ 2) (physicalLaw D) ∧
    ∫ p, (∫ q, a q * centeredSelf D q p ∂ν) ^ 2 ∂physicalLaw D ≤ 2 * R + 8 * T ^ 2 := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hT0 : ∀ y, 0 ≤ physicalThermalSquare D y := fun y =>
    integral_nonneg fun _ => sq_nonneg _
  have hM : ∀ y, ∫ x, dGap D (x, y) ^ 2 ∂physicalLaw D ≤
      (2 * Real.sqrt (physicalThermalSquare D y)) ^ 2 := fun y => by
    have h1 : ∫ x, dGap D (x, y) ^ 2 ∂physicalLaw D ≤ 2 * physicalThermalSquare D y :=
      dev_sq_le_thermal D hN hρ y
    have h2 : (2 * Real.sqrt (physicalThermalSquare D y)) ^ 2 =
        4 * physicalThermalSquare D y := by
      rw [mul_pow, Real.sq_sqrt (hT0 y)]
      norm_num
    rw [h2]
    linarith [hT0 y]
  obtain ⟨hGm, hGB, hGsq⟩ := weighted_L2_le (P := physicalLaw D) (ν := ν)
    (dGap D) (dGap_measurable D) 5 (dGap_abs_le D)
    a ha ha1 (fun y => 2 * Real.sqrt (physicalThermalSquare D y)) (hTi.const_mul 2)
    (fun y => by have := Real.sqrt_nonneg (physicalThermalSquare D y); linarith) hM
  have hGsq' : ∫ x, (∫ y, a y * dGap D (x, y) ∂ν) ^ 2 ∂physicalLaw D ≤
      (∫ y, 2 * Real.sqrt (physicalThermalSquare D y) ∂ν) ^ 2 := hGsq
  have hMeq : ∫ y, 2 * Real.sqrt (physicalThermalSquare D y) ∂ν ≤ 2 * T := by
    rw [integral_const_mul]
    linarith [hTs]
  have hM0 : 0 ≤ ∫ y, 2 * Real.sqrt (physicalThermalSquare D y) ∂ν :=
    integral_nonneg fun y => by positivity
  have hMsq : (∫ y, 2 * Real.sqrt (physicalThermalSquare D y) ∂ν) ^ 2 ≤ (2 * T) ^ 2 :=
    pow_le_pow_left₀ hM0 hMeq 2
  have hFc : ∀ p, (∫ q, a q * centeredSelf D q p ∂ν) =
      (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) -
        ∫ q, a q * dGap D (p, q) ∂ν := by
    intro p
    have hi1 : Integrable (fun q => a q * SKSharp.UpperFlank.rawPlanted D q p) ν :=
      integrable_of_bdd (ha.mul (rawPlanted_slice D p)) 4 fun q => by
        rw [abs_mul]
        exact (mul_le_mul (ha1 q) (SKSharp.UpperFlank.rawPlanted_bound D q p) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 4)
    have hi2 : Integrable (fun q => a q * dGap D (p, q)) ν :=
      integrable_of_bdd (ha.mul ((dGap_measurable D).comp measurable_prodMk_left))
        5 fun q => by
        rw [abs_mul]
        exact (mul_le_mul (ha1 q) (dGap_abs_le D (p, q)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 5)
    rw [← integral_sub hi1 hi2]
    congr 1
    funext q
    simp only [dGap]
    ring
  have hGmem : MemLp (fun p => ∫ q, a q * dGap D (p, q) ∂ν) 2 (physicalLaw D) :=
    MemLp.of_bound hGm.aestronglyMeasurable (5 * ν.real univ)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact hGB p)
  have hFc' : (fun p => ∫ q, a q * centeredSelf D q p ∂ν) =
      fun p => (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) -
        ∫ q, a q * dGap D (p, q) ∂ν := funext hFc
  have hFmem : MemLp (fun p => ∫ q, a q * centeredSelf D q p ∂ν) 2 (physicalLaw D) := by
    rw [hFc']
    exact hFr.sub hGmem
  refine ⟨hFmem.integrable_sq, ?_⟩
  have hpt : ∀ p, (∫ q, a q * centeredSelf D q p ∂ν) ^ 2 ≤
      2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) ^ 2 +
        2 * (∫ q, a q * dGap D (p, q) ∂ν) ^ 2 := fun p => by
    rw [hFc p]
    nlinarith [sq_nonneg ((∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂ν) +
      ∫ q, a q * dGap D (p, q) ∂ν)]
  have hI1 : Integrable (fun p => 2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
      ∂ν) ^ 2) (physicalLaw D) :=
    hFr.integrable_sq.const_mul 2
  have hI2 : Integrable (fun p => 2 * (∫ q, a q * dGap D (p, q) ∂ν) ^ 2) (physicalLaw D) :=
    hGmem.integrable_sq.const_mul 2
  have hIR : Integrable (fun p => 2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
      ∂ν) ^ 2 + 2 * (∫ q, a q * dGap D (p, q) ∂ν) ^ 2) (physicalLaw D) := hI1.add hI2
  have hint := integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hIR
    (ae_of_all _ hpt)
  rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hint
  nlinarith [hint, hFr2, hGsq', hMsq]

private theorem raw_bound (D : Trial) (hD : MomentTrial D) {v : ℝ} (hv : 0 < v)
    (η : Measure Level) [IsFiniteMeasure η] (hη : η ≤ freeMeasure D)
    (hC : ∀ᵐ q : Level ∂η, v ≤ cdf D q)
    (g : Level → ℝ) (hg : Measurable g) (hgb : ∀ q, |g q| ≤ 1) :
    MemLp (fun z => ∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z ∂η) 2 (physicalLaw D) ∧
    ∫ z, (∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z ∂η) ^ 2 ∂physicalLaw D ≤
      16 / (clockMass D.N D.β D.ρ * v) * η.real univ := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hmem : MemLp (fun z => ∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z ∂η) 2
      (physicalLaw D) :=
    (SKSharp.UpperFlank.planted_weightedAverage_bdd D η hg zero_le_one hgb).mono_exponent
      le_top
  have hvar : variance (fun z => ∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z ∂η)
      (physicalLaw D) ≤ 16 / (clockMass D.N D.β D.ρ * v) * η.real univ :=
    SKSharp.UpperFlank.anchored_planted_submeasure_variance D hD hv hη hC hg hgb
      (φ := id) LipschitzWith.id rfl
  have hProdMeas : Measurable (fun z : Level × Sample D =>
      g z.1 * SKSharp.UpperFlank.rawPlanted D z.1 z.2) :=
    (hg.comp measurable_fst).mul (rawPlanted_joint_lam D)
  have hProdInt : Integrable (fun z : Level × Sample D =>
      g z.1 * SKSharp.UpperFlank.rawPlanted D z.1 z.2) (η.prod (physicalLaw D)) :=
    integrable_of_bdd hProdMeas 4 fun z => by
      rw [abs_mul]
      exact (mul_le_mul (hgb z.1) (SKSharp.UpperFlank.rawPlanted_bound D z.1 z.2)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 4)
  have hzero : ∫ z, (∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z ∂η) ∂physicalLaw D
      = 0 := by
    rw [← integral_integral_swap hProdInt]
    have h0 : ∀ q, ∫ z, g q * SKSharp.UpperFlank.rawPlanted D q z ∂physicalLaw D = 0 := by
      intro q
      rw [integral_const_mul, SKSharp.UpperFlank.rawPlanted_mean D hD.1 hD.2.2.1, mul_zero]
    simp only [h0, integral_zero]
  have e := variance_eq_integral (μ := physicalLaw D) hmem.aestronglyMeasurable.aemeasurable
  simp only [hzero, sub_zero] at e
  exact ⟨hmem, le_of_eq_of_le e.symm hvar⟩

private theorem free_mass_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  have hs : 0 ≤ 1-D.s := by linarith [D.floorRange.2]
  rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal hs]
  linarith [D.floorRange.1]

private theorem later_path (D : Trial) (hD : MomentTrial D) {v : ℝ} (hv : 0 < v)
    (p : Level) (hC : ∀ᵐ q : Level ∂(freeMeasure D).restrict (Ioi p), v ≤ cdf D q) (T L : ℝ)
    (hTi : IntegrableOn (fun z => Real.sqrt (physicalThermalSquare D z)) (Ioi p)
      (freeMeasure D))
    (hTs : ∫ z in Ioi p, Real.sqrt (physicalThermalSquare D z) ∂freeMeasure D ≤ T)
    (hL : 2 * (16 / (clockMass D.N D.β D.ρ * v)) + 8 * T ^ 2 ≤ L) :
    ShortLaterPath D p L := by
  have : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hηle : (freeMeasure D).restrict (Ioi p) ≤ freeMeasure D := Measure.restrict_le_self
  intro g hg hgb
  have hR := raw_bound D hD hv ((freeMeasure D).restrict (Ioi p)) hηle hC g hg hgb
  have hmass : ((freeMeasure D).restrict (Ioi p)).real univ ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (hηle univ)).trans (free_mass_le_one D)
  have hMv : 0 ≤ 16 / (clockMass D.N D.β D.ρ * v) := by
    have hM : 0 ≤ clockMass D.N D.β D.ρ := by
      unfold clockMass fieldSpeed
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hD.2.2.1.le)
    exact div_nonneg (by norm_num) (mul_nonneg hM hv.le)
  have hR2 : ∫ z, (∫ q, g q * SKSharp.UpperFlank.rawPlanted D q z
      ∂(freeMeasure D).restrict (Ioi p)) ^ 2 ∂physicalLaw D ≤
      16 / (clockMass D.N D.β D.ρ * v) :=
    hR.2.trans (by simpa using mul_le_mul_of_nonneg_left hmass hMv)
  obtain ⟨hI, hB⟩ := gap_transfer D hD.1 hD.2.2.1 ((freeMeasure D).restrict (Ioi p)) T _
    hTi hTs g hg hgb hR.1 hR2
  refine ⟨ae_of_all _ fun ω => ?_, hI, hB.trans (by linarith)⟩
  exact integrable_of_bdd (hg.mul (centeredSelf_slice D ω)) 1 fun q => by
    rw [abs_mul]
    exact (mul_le_mul (hgb q) (SKSharp.actualCenteredSelf_abs_le D q ω) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

private theorem case_moment {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    MomentTrial x.D := by
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  have hρeq : x.D.ρ = x.ρ := x.time.2.2.1
  have hρ0 : 0 < x.D.ρ := by
    have hρ0' : 0 ≤ x.D.ρ := by
      rw [hρeq]
      exact le_trans (sq_nonneg _) x.hρ
    rcases hρ0'.lt_or_eq with h | h
    · exact h
    · have hA : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
      rw [← h, zero_div] at hA
      norm_num at hA
  exact ⟨hN, hβ, hρ0, (SKUpper.Marked.trialPenalizedSlopeV4.1 x.D _ x.penalty).2⟩

private theorem case_band {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    ∀ᵐ p ∂x.η₀, p ∈ cdfBand x.D x.i := by
  have hsub : x.η₀ ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    x.geometry.2.2.2.2.2.1.trans
      (Measure.restrict_mono (fun q hq => hq.1.1) le_rfl)
  have hmeas : MeasurableSet (cdfBand x.D x.i) :=
    Set.OrdConnected.measurableSet ⟨Geometry.cdfBand_interval x.D x.i⟩
  exact ae_mono hsub (ae_restrict_mem hmeas)

private theorem band_later {D : Trial} {i : ℕ} {p : Level} (hp : p ∈ cdfBand D i) :
    ∀ᵐ q : Level ∂(freeMeasure D).restrict (Ioi p), bandValue D.s i ≤ cdf D q := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  exact hp.2.1.trans (Paper.parisiCDF_monotone D.profile.val (le_of_lt hq))

private theorem scale_num (M v A a k : ℝ) (hM : 0 < M) (hX : 0 ≤ A) (hden : v⁻¹ ≤ A)
    (hv : 0 < v) (_ha : 0 ≤ a) (hk : 8 * a + 32 ≤ k) :
    2 * (16 / (M * v)) + 8 * (a * A / M) ≤ k * A / M := by
  have e1 : 2 * (16 / (M * v)) + 8 * (a * A / M) = (32 * v⁻¹ + 8 * a * A) / M := by
    field_simp
    ring
  rw [e1]
  apply div_le_div_of_nonneg_right _ hM.le
  nlinarith

private theorem case_scale {s : ShortScope} {n : ℕ} (x : ShortCase s n) (a k : ℕ)
    (hk : 8 * a + 32 ≤ k) :
    0 < x.v ∧
    2 * (16 / (x.M * x.v)) + 8 * Real.sqrt (x.pathScale a) ^ 2 ≤ x.pathScale k := by
  have hD := case_moment x
  have hA1 : 1 ≤ x.A := x.one
  have hApos : 0 < x.A := lt_of_lt_of_le (by norm_num) hA1
  have hhi : x.A ^ (-(501/500:ℝ)) ≤ x.v := x.high
  have hv : 0 < x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hApos _) hhi
  have hMpos : 0 < x.M := Energy.clockMass_pos x.D hD.2.2.1
  have hden : x.v⁻¹ ≤ x.A ^ (6/5:ℝ) := by
    have hh := inv_anti₀ (Real.rpow_pos_of_pos hApos _) hhi
    rw [Real.rpow_neg hApos.le, inv_inv] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num))
  refine ⟨hv, ?_⟩
  have hP : 0 ≤ x.pathScale a := by
    unfold ShortCase.pathScale
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hApos.le _)) hMpos.le
  rw [Real.sq_sqrt hP]
  unfold ShortCase.pathScale
  have hkR : 8 * (a:ℝ) + 32 ≤ (k:ℝ) := by exact_mod_cast hk
  exact scale_num x.M x.v (x.A ^ (6/5:ℝ)) a k hMpos (Real.rpow_nonneg hApos.le _) hden hv
    (Nat.cast_nonneg _) hkR

public theorem ShortPath : SKSharp.ShortPathStatement := by
  intro s a
  refine Filter.eventually_atTop.2 ⟨8 * a + 32, fun k hk => ?_⟩
  refine Filter.Eventually.of_forall fun n x _ hAfter => ?_
  have hD := case_moment x
  obtain ⟨hv, hsc⟩ := case_scale x a k hk
  filter_upwards [hAfter, case_band x] with p hp hpb
  exact later_path x.D hD hv p (band_later hpb) _ _ hp.1 hp.2 hsc

end

end SKSharp.Short.Proofs
