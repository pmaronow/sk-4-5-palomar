module
public import SX.Short.Statements.MovingKernel
public import EnergyMinkowski

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

private def dGap (D : SKUpper.Trial) (z : SKUpper.Sample D × SKUpper.Level) : ℝ :=
  SKSharp.UpperFlank.rawPlanted D z.2 z.1 - SKUpper.centeredSelf D z.2 z.1

private theorem rawPlanted_joint_lam (D : SKUpper.Trial) :
    Measurable (fun z : SKUpper.Level × SKUpper.Sample D =>
      SKSharp.UpperFlank.rawPlanted D z.1 z.2) := by
  have h := SKSharp.UpperFlank.rawPlanted_joint D
  rw [Function.uncurry_def] at h
  exact h

private theorem pair_measurable {S : Type*} [MeasurableSpace S] (Y B : SKUpper.Level → S → ℝ)
    (hY : Measurable (fun z : SKUpper.Level × S => Y z.1 z.2))
    (hB : Measurable (fun z : SKUpper.Level × S => B z.1 z.2)) :
    Measurable (fun z : S × SKUpper.Level => Y z.2 z.1 - B z.2 z.1) :=
  (hY.comp measurable_swap).sub (hB.comp measurable_swap)

private theorem slice_measurable {S : Type*} [MeasurableSpace S] (Y : SKUpper.Level → S → ℝ)
    (hY : Measurable (fun z : SKUpper.Level × S => Y z.1 z.2)) (p : S) :
    Measurable (fun q : SKUpper.Level => Y q p) :=
  hY.comp measurable_prodMk_right

private theorem dGap_measurable (D : SKUpper.Trial) : Measurable (dGap D) :=
  pair_measurable (SKSharp.UpperFlank.rawPlanted D) (SKUpper.centeredSelf D)
    (rawPlanted_joint_lam D) (SKSharp.actualCenteredSelf_joint D)

private theorem measurable_rawPlanted_slice (D : SKUpper.Trial) (p : SKUpper.Sample D) :
    Measurable (fun q : SKUpper.Level => SKSharp.UpperFlank.rawPlanted D q p) :=
  slice_measurable (SKSharp.UpperFlank.rawPlanted D) (rawPlanted_joint_lam D) p

private theorem dGap_abs_le (D : SKUpper.Trial) (z : SKUpper.Sample D × SKUpper.Level) :
    |dGap D z| ≤ 5 := by
  have h1 := abs_le.mp (SKSharp.UpperFlank.rawPlanted_bound D z.2 z.1)
  have h2 := abs_le.mp (SKSharp.actualCenteredSelf_abs_le D z.2 z.1)
  unfold dGap
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem dev_sq_le_thermal (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) :
    ∫ z, (SKSharp.UpperFlank.rawPlanted D q z - SKUpper.centeredSelf D q z) ^ 2
      ∂SKUpper.physicalLaw D ≤ 2 * SKUpper.physicalThermalSquare D q := by
  have hq : ∫ z, (SKSharp.UpperFlank.rawPlanted D q z - SKUpper.centeredSelf D q z) ^ 2
      ∂SKUpper.physicalLaw D = 4 * SKUpper.longitudinal D q := by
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

private theorem planted_transfer (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (b : ℝ)
    (hTi : Integrable (fun q => Real.sqrt (SKUpper.physicalThermalSquare D q))
      (SKUpper.freeMeasure D))
    (hTs : ∫ q, Real.sqrt (SKUpper.physicalThermalSquare D q) ∂SKUpper.freeMeasure D ≤ b / 8)
    (a : SKUpper.Level → ℝ) (ha : Measurable a) (ha1 : ∀ q, |a q| ≤ 1)
    (hFr : MemLp (fun p => ∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
      ∂SKUpper.freeMeasure D) 2 (SKUpper.physicalLaw D))
    (hFr2 : ∫ p, (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂SKUpper.freeMeasure D) ^ 2
      ∂SKUpper.physicalLaw D ≤ (b / 2) ^ 2) :
    MemLp (fun p => ∫ q, a q * SKUpper.centeredSelf D q p ∂SKUpper.freeMeasure D) 2
      (SKUpper.physicalLaw D) ∧
    ∫ p, (∫ q, a q * SKUpper.centeredSelf D q p ∂SKUpper.freeMeasure D) ^ 2
      ∂SKUpper.physicalLaw D ≤ b ^ 2 := by
  have : IsProbabilityMeasure (SKUpper.physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have : IsFiniteMeasure (SKUpper.freeMeasure D) := SKUpper.freeMeasure_finite_reserve D
  have hT0 : ∀ y, 0 ≤ SKUpper.physicalThermalSquare D y := fun y =>
    integral_nonneg fun _ => sq_nonneg _
  have hM : ∀ y, ∫ x, dGap D (x, y) ^ 2 ∂SKUpper.physicalLaw D ≤
      (2 * Real.sqrt (SKUpper.physicalThermalSquare D y)) ^ 2 := fun y => by
    have h1 : ∫ x, dGap D (x, y) ^ 2 ∂SKUpper.physicalLaw D ≤
        2 * SKUpper.physicalThermalSquare D y :=
      dev_sq_le_thermal D hN hρ y
    have h2 : (2 * Real.sqrt (SKUpper.physicalThermalSquare D y)) ^ 2 =
        4 * SKUpper.physicalThermalSquare D y := by
      rw [mul_pow, Real.sq_sqrt (hT0 y)]
      norm_num
    rw [h2]
    linarith [hT0 y]
  obtain ⟨hGm, hGB, hGsq⟩ := weighted_L2_le (P := SKUpper.physicalLaw D)
    (ν := SKUpper.freeMeasure D) (dGap D) (dGap_measurable D) 5 (dGap_abs_le D)
    a ha ha1 (fun y => 2 * Real.sqrt (SKUpper.physicalThermalSquare D y)) (hTi.const_mul 2)
    (fun y => by have := Real.sqrt_nonneg (SKUpper.physicalThermalSquare D y); linarith) hM
  have hGsq' : ∫ x, (∫ y, a y * dGap D (x, y) ∂SKUpper.freeMeasure D) ^ 2
      ∂SKUpper.physicalLaw D ≤
      (∫ y, 2 * Real.sqrt (SKUpper.physicalThermalSquare D y) ∂SKUpper.freeMeasure D) ^ 2 :=
    hGsq
  have hMeq : ∫ y, 2 * Real.sqrt (SKUpper.physicalThermalSquare D y) ∂SKUpper.freeMeasure D
      ≤ b / 4 := by
    rw [integral_const_mul]
    linarith [hTs]
  have hM0 : 0 ≤ ∫ y, 2 * Real.sqrt (SKUpper.physicalThermalSquare D y)
      ∂SKUpper.freeMeasure D :=
    integral_nonneg fun y => by positivity
  have hMsq : (∫ y, 2 * Real.sqrt (SKUpper.physicalThermalSquare D y)
      ∂SKUpper.freeMeasure D) ^ 2 ≤ (b / 4) ^ 2 :=
    pow_le_pow_left₀ hM0 hMeq 2
  have hFc : ∀ p, (∫ q, a q * SKUpper.centeredSelf D q p ∂SKUpper.freeMeasure D) =
      (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂SKUpper.freeMeasure D) -
        ∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D := by
    intro p
    have hYp : Measurable (fun q => SKSharp.UpperFlank.rawPlanted D q p) :=
      measurable_rawPlanted_slice D p
    have hi1 : Integrable (fun q => a q * SKSharp.UpperFlank.rawPlanted D q p)
        (SKUpper.freeMeasure D) :=
      integrable_of_bdd (ha.mul hYp) 4 fun q => by
        rw [abs_mul]
        exact (mul_le_mul (ha1 q) (SKSharp.UpperFlank.rawPlanted_bound D q p) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul 4)
    have hi2 : Integrable (fun q => a q * dGap D (p, q)) (SKUpper.freeMeasure D) :=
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
  have hGmem : MemLp (fun p => ∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D) 2
      (SKUpper.physicalLaw D) :=
    MemLp.of_bound hGm.aestronglyMeasurable (5 * (SKUpper.freeMeasure D).real univ)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact hGB p)
  refine ⟨?_, ?_⟩
  · have hFc' : (fun p => ∫ q, a q * SKUpper.centeredSelf D q p ∂SKUpper.freeMeasure D) =
        fun p => (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂SKUpper.freeMeasure D) -
          ∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D :=
      funext hFc
    rw [hFc']
    exact hFr.sub hGmem
  · have hpt : ∀ p, (∫ q, a q * SKUpper.centeredSelf D q p ∂SKUpper.freeMeasure D) ^ 2 ≤
        2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p ∂SKUpper.freeMeasure D) ^ 2 +
          2 * (∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D) ^ 2 := fun p => by
      rw [hFc p]
      nlinarith [sq_nonneg ((∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
        ∂SKUpper.freeMeasure D) + ∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D)]
    have hGI : Integrable (fun p => (∫ q, a q * dGap D (p, q) ∂SKUpper.freeMeasure D) ^ 2)
        (SKUpper.physicalLaw D) :=
      Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable
        ((5 * (SKUpper.freeMeasure D).real univ) ^ 2)
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq' (abs_le.mp (hGB p)).1 (abs_le.mp (hGB p)).2)
    have hI1 : Integrable (fun p => 2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
        ∂SKUpper.freeMeasure D) ^ 2) (SKUpper.physicalLaw D) :=
      hFr.integrable_sq.const_mul 2
    have hI2 : Integrable (fun p => 2 * (∫ q, a q * dGap D (p, q)
        ∂SKUpper.freeMeasure D) ^ 2) (SKUpper.physicalLaw D) :=
      hGI.const_mul 2
    have hIR : Integrable (fun p => 2 * (∫ q, a q * SKSharp.UpperFlank.rawPlanted D q p
        ∂SKUpper.freeMeasure D) ^ 2 + 2 * (∫ q, a q * dGap D (p, q)
        ∂SKUpper.freeMeasure D) ^ 2) (SKUpper.physicalLaw D) :=
      hI1.add hI2
    have hint := integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hIR (ae_of_all _ hpt)
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hint
    have hb2 : 2 * (b / 2) ^ 2 + 2 * (b / 4) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
    linarith [hint, hFr2, hGsq', hMsq, hb2]

public theorem MovingPinTransfer : SKSharp.MovingPinTransferStatement := by
  unfold SKSharp.MovingPinTransferStatement
  intro hT hP
  unfold SKSharp.MovingUniform
  intro s
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [hT s, hP s] with n hTn hPn
  intro x f h d
  show SKSharp.MovingPin x.D (x.r ^ (7/5:ℝ))
  have hn : 0 < n := by
    have := x.size
    omega
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hρpos : 0 < x.D.ρ := by
    show 0 < x.O.ρ
    rw [x.time.2.2.1]
    have hpos : 0 < SKUpper.hardStart n := by
      unfold SKUpper.hardStart SKUpper.endpointWidth
      exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) 2
    exact lt_of_lt_of_le hpos x.hρ
  have hr : 0 ≤ x.r := by
    show 0 ≤ SKSharp.radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb : 0 ≤ x.r ^ (7/5:ℝ) := Real.rpow_nonneg hr _
  unfold SKSharp.MovingPin
  refine ⟨(hTn x).1, (hTn x).2.trans (by linarith), fun a ha ha1 => ?_⟩
  exact planted_transfer x.D hN hρpos (x.r ^ (7/5:ℝ)) (hTn x).1 (hTn x).2 a ha ha1
    (hPn x a ha ha1).1 (hPn x a ha ha1).2

end

end SKSharp.Short.Proofs
