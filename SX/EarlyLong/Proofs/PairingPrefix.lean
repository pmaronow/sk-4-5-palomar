module
public import SX.EarlyLong.Statements.Pairing
public import MovingResidual
public import ShortThermalPath
public import EnergyMinkowski

open MeasureTheory Set Filter
open SKUpper

namespace SKSharp.EarlyLong.Proofs

private instance instFiniteFreeMeasure (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s

private lemma measurable_slice {D : Trial} (ω : SKSharp.Path.Point D) :
    Measurable (fun z : Level => (z, ω)) :=
  measurable_id.prodMk measurable_const

private lemma xi_measurable {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Measurable (Function.uncurry (SKSharp.Path.xi D)) :=
  SKSharp.Moving.xi_meas hN ht

private lemma meas_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) :=
  continuous_abs.measurable.comp hf

private lemma meas_abs_uncurry {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun a b => |g a b|) := by
  show Measurable (fun p : α × β => |g p.1 p.2|)
  exact meas_abs hg

private lemma measurable_pair_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (b : β) : Measurable (fun a : α => (a, b)) :=
  measurable_id.prodMk measurable_const

private lemma sec_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) (b : β) :
    Measurable (fun a => g a b) :=
  hg.comp (measurable_pair_right b)

private lemma swap_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : β × α => g p.2 p.1) :=
  hg.comp measurable_swap

private lemma meas_integral {D : Trial} {g : Level → SKSharp.Path.Point D → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun ω => ∫ z, g z ω ∂freeMeasure D) := by
  have h := (hg.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    (ν := freeMeasure D)
  exact h.measurable

private lemma integrable_section {D : Trial} (a : Level → ℝ) (ha : Measurable a)
    (ha1 : ∀ z, |a z| ≤ 1) {g : Level → SKSharp.Path.Point D → ℝ}
    (hg : Measurable (Function.uncurry g)) {B : ℝ} (hB : ∀ z ω, |g z ω| ≤ B)
    (ω : SKSharp.Path.Point D) :
    Integrable (fun z => a z * g z ω) (freeMeasure D) := by
  have hm : Measurable (fun z => a z * g z ω) := ha.mul (hg.comp (measurable_slice ω))
  refine Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (ha1 z) (hB z ω) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)

private lemma integrable_abs_xi {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (ω : SKSharp.Path.Point D) :
    Integrable (fun z => |SKSharp.Path.xi D z ω|) (freeMeasure D) := by
  have hm : Measurable (fun z => |SKSharp.Path.xi D z ω|) :=
    meas_abs (sec_meas (xi_measurable hN ht) ω)
  refine Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact SKSharp.Path.xi_bound D z ω

private lemma planted_eq_Y {D : Trial} (a : Level → ℝ) (ω : SKSharp.Path.Point D) :
    (∫ z, a z * (2 * spinScore D z ω - expectedSelfOverlap D z) ∂freeMeasure D) =
      ∫ z, a z * SKSharp.Path.Y D z ω ∂freeMeasure D := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show a z * (2 * spinScore D z ω - expectedSelfOverlap D z) = a z * SKSharp.Path.Y D z ω
  rw [SKSharp.Path.Y_eq]

private lemma prefix_decomp {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (a : Level → ℝ)
    (ha : Measurable a) (ha1 : ∀ z, |a z| ≤ 1) (ω : SKSharp.Path.Point D) :
    (∫ z, a z * centeredSelf D z ω ∂freeMeasure D) =
      (∫ z, a z * SKSharp.Path.Y D z ω ∂freeMeasure D) -
        2 * ∫ z, a z * SKSharp.Path.xi D z ω ∂freeMeasure D := by
  have hY := integrable_section (g := SKSharp.Path.Y D) a ha ha1 (SKSharp.Path.Y_meas D)
    (B := 4) (fun z ω => SKSharp.Path.Y_bound D z ω) ω
  have hX := integrable_section (g := SKSharp.Path.xi D) a ha ha1 (xi_measurable hN ht)
    (B := 2) (fun z ω => SKSharp.Path.xi_bound D z ω) ω
  have hpt : ∀ z, a z * centeredSelf D z ω =
      a z * SKSharp.Path.Y D z ω - 2 * (a z * SKSharp.Path.xi D z ω) := by
    intro z
    have h : centeredSelf D z ω = SKSharp.Path.Y D z ω - 2 * SKSharp.Path.xi D z ω :=
      SKSharp.Moving.fluctuation_eq D z ω
    rw [h]
    ring
  have e : (∫ z, a z * centeredSelf D z ω ∂freeMeasure D) =
      ∫ z, (a z * SKSharp.Path.Y D z ω - 2 * (a z * SKSharp.Path.xi D z ω)) ∂freeMeasure D :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [e, integral_sub hY (hX.const_mul 2), integral_const_mul]

private lemma minkowski_sq {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hA : Integrable (fun q => Real.sqrt (longitudinal D q)) (freeMeasure D)) :
    (∫ ω, (∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D) ^ 2 ∂SKSharp.Path.law D) ≤
      (∫ z, Real.sqrt (longitudinal D z) ∂freeMeasure D) ^ 2 := by
  have hF : Measurable (fun p : SKSharp.Path.Point D × Level => |SKSharp.Path.xi D p.2 p.1|) :=
    meas_abs (swap_meas (xi_measurable hN ht))
  have hB : ∀ p : SKSharp.Path.Point D × Level, |SKSharp.Path.xi D p.2 p.1| ∈ Icc (0:ℝ) 2 :=
    fun p => ⟨abs_nonneg _, SKSharp.Path.xi_bound D p.2 p.1⟩
  have hM : ∀ᵐ y ∂freeMeasure D,
      (∫ x, |SKSharp.Path.xi D y x| ^ 2 ∂SKSharp.Path.law D) ≤
        (Real.sqrt (longitudinal D y)) ^ 2 := by
    refine Eventually.of_forall fun y => ?_
    have hnn : 0 ≤ longitudinal D y := by
      rw [← SKSharp.Thermal.longitudinal_eq_native D y]
      exact integral_nonneg fun ω => sq_nonneg _
    calc (∫ x, |SKSharp.Path.xi D y x| ^ 2 ∂SKSharp.Path.law D)
        = ∫ x, (SKSharp.Path.xi D y x) ^ 2 ∂SKSharp.Path.law D :=
          integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
      _ = SKSharp.Thermal.residualVariance D y y := rfl
      _ = longitudinal D y := SKSharp.Thermal.longitudinal_eq_native D y
      _ ≤ (Real.sqrt (longitudinal D y)) ^ 2 := (Real.sq_sqrt hnn).symm.le
  have key : lpNorm (fun ω => ∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D) ((2:ℕ) : ENNReal)
      (SKSharp.Path.law D) ≤ ∫ z, Real.sqrt (longitudinal D z) ∂freeMeasure D :=
    SKSharp.Energy.integral_lpNorm_le_envelope (P := SKSharp.Path.law D) (ν := freeMeasure D)
      (fun p : SKSharp.Path.Point D × Level => |SKSharp.Path.xi D p.2 p.1|) hF 2 hB 2
      (by norm_num) (fun y => Real.sqrt (longitudinal D y)) hA
      (Eventually.of_forall fun y => Real.sqrt_nonneg _) hM
  have hGm : Measurable (fun ω => ∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D) :=
    meas_integral (g := fun z ω => |SKSharp.Path.xi D z ω|)
      (meas_abs_uncurry (xi_measurable hN ht))
  have hGnn : ∀ ω, 0 ≤ ∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D :=
    fun ω => integral_nonneg fun z => abs_nonneg _
  have hMnn : 0 ≤ ∫ ω, (∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D) ^ 2 ∂SKSharp.Path.law D :=
    integral_nonneg fun ω => sq_nonneg _
  have hpow : ∀ ω, ‖∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D‖ ^ (((2:ℕ) : ENNReal).toReal) =
      (∫ z, |SKSharp.Path.xi D z ω| ∂freeMeasure D) ^ 2 := by
    intro ω
    rw [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_of_nonneg (hGnn ω)]
  have hsq : ∀ M : ℝ, 0 ≤ M → M ^ ((((2:ℕ) : ENNReal).toReal)⁻¹) = Real.sqrt M := by
    intro M _
    rw [Real.sqrt_eq_rpow, ENNReal.toReal_natCast]
    norm_num
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hGm.aestronglyMeasurable]
    at key
  simp only [hpow] at key
  rw [hsq _ hMnn] at key
  exact (Real.sq_sqrt hMnn).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2)

private lemma prefix_core (s : SKSharp.EL.Site) (a : Level → ℝ) (ha : Measurable a)
    (ha1 : ∀ z, |a z| ≤ 1) (u : ℝ)
    (hu : SKSharp.EL.Paid (freeMeasure s.D) (fun q => Real.sqrt (longitudinal s.D q)) u)
    (hY : Integrable (fun ω => (SKSharp.EL.plantedIntegral s a ω) ^ 2) (SKSharp.Path.law s.D)) :
    Integrable (fun ω => (SKSharp.EL.prefixIntegral s a ω) ^ 2) (SKSharp.Path.law s.D) ∧
      (∫ ω, (SKSharp.EL.prefixIntegral s a ω) ^ 2 ∂SKSharp.Path.law s.D) ≤
        2 * (∫ ω, (SKSharp.EL.plantedIntegral s a ω) ^ 2 ∂SKSharp.Path.law s.D) + 8 * u ^ 2 := by
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have ht : 0 < s.D.ρ := s.time.1
  have hu' : Integrable (fun q => Real.sqrt (longitudinal s.D q)) (freeMeasure s.D) ∧
      (∫ q, |Real.sqrt (longitudinal s.D q)| ∂freeMeasure s.D) ≤ u := hu

  have hYm : Measurable (fun ω => ∫ z, a z * SKSharp.Path.Y s.D z ω ∂freeMeasure s.D) :=
    meas_integral (g := fun z ω => a z * SKSharp.Path.Y s.D z ω)
      ((ha.comp measurable_fst).mul (SKSharp.Path.Y_meas s.D))
  have hXm : Measurable (fun ω => ∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) :=
    meas_integral (g := fun z ω => a z * SKSharp.Path.xi s.D z ω)
      ((ha.comp measurable_fst).mul (xi_measurable hN ht))
  have hPlanted : (fun ω => SKSharp.EL.plantedIntegral s a ω) =
      fun ω => ∫ z, a z * SKSharp.Path.Y s.D z ω ∂freeMeasure s.D := by
    funext ω
    exact planted_eq_Y a ω
  have hPm : Measurable (fun ω => SKSharp.EL.plantedIntegral s a ω) := by
    rw [hPlanted]
    exact hYm
  have hdec : ∀ ω, SKSharp.EL.prefixIntegral s a ω =
      SKSharp.EL.plantedIntegral s a ω -
        2 * ∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D := by
    intro ω
    rw [show SKSharp.EL.plantedIntegral s a ω =
        ∫ z, a z * SKSharp.Path.Y s.D z ω ∂freeMeasure s.D from planted_eq_Y a ω]
    exact prefix_decomp hN ht a ha ha1 ω
  have hPrefm : Measurable (fun ω => SKSharp.EL.prefixIntegral s a ω) := by
    have e : (fun ω => SKSharp.EL.prefixIntegral s a ω) =
        fun ω => SKSharp.EL.plantedIntegral s a ω -
          2 * ∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D := funext hdec
    rw [e]
    exact hPm.sub (hXm.const_mul 2)

  have hXb : ∀ ω, |∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D| ≤
      2 * (freeMeasure s.D).real Set.univ := by
    intro ω
    have hb : ∀ z, ‖a z * SKSharp.Path.xi s.D z ω‖ ≤ 2 := fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (ha1 z) (SKSharp.Path.xi_bound s.D z ω) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 2)
    have h := norm_integral_le_of_norm_le_const (μ := freeMeasure s.D)
      (f := fun z => a z * SKSharp.Path.xi s.D z ω) (C := 2) (Eventually.of_forall hb)
    rw [Real.norm_eq_abs] at h
    exact h
  have hGm : Measurable (fun ω => ∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D) :=
    meas_integral (g := fun z ω => |SKSharp.Path.xi s.D z ω|)
      (meas_abs_uncurry (xi_measurable hN ht))
  have hGb : ∀ ω, |∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D| ≤
      2 * (freeMeasure s.D).real Set.univ := by
    intro ω
    have hb : ∀ z, ‖|SKSharp.Path.xi s.D z ω|‖ ≤ 2 := fun z => by
      rw [Real.norm_eq_abs, abs_abs]
      exact SKSharp.Path.xi_bound s.D z ω
    have h := norm_integral_le_of_norm_le_const (μ := freeMeasure s.D)
      (f := fun z => |SKSharp.Path.xi s.D z ω|) (C := 2) (Eventually.of_forall hb)
    rw [Real.norm_eq_abs] at h
    exact h
  have hX2 : Integrable (fun ω => (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2)
      (SKSharp.Path.law s.D) := by
    refine Integrable.of_bound (hXm.pow_const 2).aestronglyMeasurable
      ((2 * (freeMeasure s.D).real Set.univ) ^ 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hXb ω) 2
    rwa [sq_abs] at h
  have hG2 : Integrable (fun ω => (∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D) ^ 2)
      (SKSharp.Path.law s.D) := by
    refine Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable
      ((2 * (freeMeasure s.D).real Set.univ) ^ 2) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg _) (hGb ω) 2
    rwa [sq_abs] at h

  have hXG : ∀ ω, |∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D| ≤
      ∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D := by
    intro ω
    calc |∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D|
        ≤ ∫ z, |a z * SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D := abs_integral_le_integral_abs
      _ ≤ ∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D := by
          refine integral_mono
            (integrable_section a ha ha1 (xi_measurable hN ht)
              (B := 2) (fun z ω => SKSharp.Path.xi_bound s.D z ω) ω).abs
            (integrable_abs_xi hN ht ω) (fun z => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (ha1 z)
  have hXG2 : ∀ ω, (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2 ≤
      (∫ z, |SKSharp.Path.xi s.D z ω| ∂freeMeasure s.D) ^ 2 := by
    intro ω
    have h := pow_le_pow_left₀ (abs_nonneg _) (hXG ω) 2
    rwa [sq_abs] at h
  have hMink := minkowski_sq hN ht hu'.1
  have hsqrt_le : (∫ z, Real.sqrt (longitudinal s.D z) ∂freeMeasure s.D) ≤ u := by
    calc (∫ z, Real.sqrt (longitudinal s.D z) ∂freeMeasure s.D)
        = ∫ z, |Real.sqrt (longitudinal s.D z)| ∂freeMeasure s.D :=
          integral_congr_ae (Eventually.of_forall fun z => (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
      _ ≤ u := hu'.2
  have hsqrt_nonneg : 0 ≤ ∫ z, Real.sqrt (longitudinal s.D z) ∂freeMeasure s.D :=
    integral_nonneg fun z => Real.sqrt_nonneg _
  have hX2le : (∫ ω, (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2
      ∂SKSharp.Path.law s.D) ≤ u ^ 2 :=
    le_trans (integral_mono hX2 hG2 hXG2)
      (le_trans hMink (pow_le_pow_left₀ hsqrt_nonneg hsqrt_le 2))

  have hpt : ∀ ω, (SKSharp.EL.prefixIntegral s a ω) ^ 2 ≤
      2 * (SKSharp.EL.plantedIntegral s a ω) ^ 2 +
        8 * (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2 := by
    intro ω
    rw [hdec ω]
    nlinarith [sq_nonneg (SKSharp.EL.plantedIntegral s a ω +
      2 * ∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D)]
  have hfin : Integrable (fun ω => (SKSharp.EL.prefixIntegral s a ω) ^ 2)
      (SKSharp.Path.law s.D) := by
    refine Integrable.mono' ((hY.const_mul 2).add (hX2.const_mul 8))
      (hPrefm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    show ‖(SKSharp.EL.prefixIntegral s a ω) ^ 2‖ ≤
      2 * (SKSharp.EL.plantedIntegral s a ω) ^ 2 +
        8 * (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hfin, ?_⟩
  calc (∫ ω, (SKSharp.EL.prefixIntegral s a ω) ^ 2 ∂SKSharp.Path.law s.D)
      ≤ ∫ ω, (2 * (SKSharp.EL.plantedIntegral s a ω) ^ 2 +
          8 * (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2)
          ∂SKSharp.Path.law s.D :=
        integral_mono hfin ((hY.const_mul 2).add (hX2.const_mul 8)) hpt
    _ = 2 * (∫ ω, (SKSharp.EL.plantedIntegral s a ω) ^ 2 ∂SKSharp.Path.law s.D) +
          8 * (∫ ω, (∫ z, a z * SKSharp.Path.xi s.D z ω ∂freeMeasure s.D) ^ 2
            ∂SKSharp.Path.law s.D) := by
        rw [integral_add (hY.const_mul 2) (hX2.const_mul 8), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (∫ ω, (SKSharp.EL.plantedIntegral s a ω) ^ 2 ∂SKSharp.Path.law s.D) + 8 * u ^ 2 := by
        linarith [hX2le]

public theorem PairingPrefix : SKSharp.EL.PairingPrefixStatement := by
  intro s a ha ha1 u hu hY
  exact prefix_core s a ha ha1 u hu hY

end SKSharp.EarlyLong.Proofs
