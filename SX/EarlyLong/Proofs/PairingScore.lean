module
public import SX.EarlyLong.Statements.Pairing
public import UShortLinearPin
public import ShortThermalF2
public import ShortThermalPath
public import EnergyRoughThermal
public import EnergyThermalSupportSlope
public import UNearMaskReceipts
public import EnergyTailClock

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology

namespace SKSharp.EarlyLong.Proofs

private theorem planted_measurable (D : Trial) {f : Level → ℝ} (hf : Measurable f) :
    Measurable (weightedPlantedScore D f) := by
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let F : Level × Sample D → ℝ := fun p => f p.1 * UpperFlank.rawPlanted D p.1 p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (UpperFlank.rawPlanted_joint D)
  exact (hF.stronglyMeasurable.integral_prod_left' (μ := freeMeasure D)).measurable

private theorem planted_mean_zero (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {f : Level → ℝ} (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    ∫ z, weightedPlantedScore D f z ∂physicalLaw D = 0 := by
  have :IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have :IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let F : Level × Sample D → ℝ := fun p => f p.1 * UpperFlank.rawPlanted D p.1 p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (UpperFlank.rawPlanted_joint D)
  have hFI : Integrable F ((freeMeasure D).prod (physicalLaw D)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun p => ?_)
    show ‖f p.1 * UpperFlank.rawPlanted D p.1 p.2‖ ≤ 4
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := mul_le_mul (hb p.1) (UpperFlank.rawPlanted_bound D p.1 p.2) (abs_nonneg _) zero_le_one
    linarith
  change (∫ z, ∫ q, F (q, z) ∂freeMeasure D ∂physicalLaw D) = 0
  rw [← integral_integral_swap hFI]
  change (∫ q, ∫ z, f q * UpperFlank.rawPlanted D q z ∂physicalLaw D ∂freeMeasure D) = 0
  simp_rw [integral_const_mul, UpperFlank.rawPlanted_mean D hN ht, mul_zero]
  simp

private theorem scoreEnergy_ae_le (D : Trial) (ht : 0 < D.ρ) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    ∀ᵐ q ∂freeMeasure D, Thermal.scoreEnergy D q ≤ (16 / clockMass D.N D.β D.ρ) * (cdf D q)⁻¹ := by
  have h := Thermal.meanHessianSquare_ae_le_of_clock D ht clock
    (fun q => SKSharp.actualFree_atomless clock mass q)
  filter_upwards [h] with q hq
  show meanHessianSquare D q / cdf D q ≤ _
  rw [div_eq_mul_inv (meanHessianSquare D q) (cdf D q)]
  exact mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr (Thermal.cdf_positive D q).le)

set_option maxHeartbeats 600000 in

private theorem planted_moment (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {f : Level → ℝ} (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    (∫ z, (weightedPlantedScore D f z)^2 ∂physicalLaw D) ≤
      64 * (-Real.log D.s) / clockMass D.N D.β D.ρ := by
  have :IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hfI : Integrable f (freeMeasure D) :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hb q)
  have hGm := planted_measurable D hf
  have hG0 := planted_mean_zero D hN ht hf hb
  have hm : Measurable (Thermal.freeScore D f) :=
    measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
      (oldTimeBound D) f hf
  have hVarEq : variance (weightedPlantedScore D f) (physicalLaw D) =
      ∫ z, (weightedPlantedScore D f z)^2 ∂physicalLaw D := by
    rw [variance_eq_integral hGm.aemeasurable, hG0]
    simp
  have hV : variance (weightedPlantedScore D f) (physicalLaw D) ≤
      4 * ∫ q, f q^2 * Thermal.scoreEnergy D q ∂freeMeasure D := by
    rw [Thermal.weightedPlantedScore_affine D hN ht hfI,
      variance_sub_const (hm.const_mul 2).aestronglyMeasurable, variance_const_mul]
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      mul_le_mul_of_nonneg_left
        (Thermal.freeScore_variance D hN ht hf (by norm_num : (0:ℝ) ≤ 1) hb)
        (by norm_num : (0:ℝ) ≤ 4)
  have hM : 0 < clockMass D.N D.β D.ρ := Energy.clockMass_pos D ht
  have hEi : Integrable (fun q => f q^2 * Thermal.scoreEnergy D q) (freeMeasure D) :=
    (Thermal.scoreEnergy_integrable D hN ht).bdd_mul (c := 1)
      (hf.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hb q))
  have hPrice : (∫ q, f q^2 * Thermal.scoreEnergy D q ∂freeMeasure D) ≤
      (16 / clockMass D.N D.β D.ρ) * ∫ q, (cdf D q)⁻¹ ∂freeMeasure D := by
    rw [← integral_const_mul]
    refine integral_mono_ae hEi ((Energy.freeCDF_inv_integral D).1.const_mul _) ?_
    filter_upwards [scoreEnergy_ae_le D ht clock mass] with q hq
    have h2 : f q^2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hb q)
    exact (mul_le_mul_of_nonneg_right h2 (Thermal.scoreEnergy_nonneg D q)).trans
      (by rw [one_mul]; exact hq)
  have hL := (Energy.freeCDF_inv_integral D).2
  have hcalc : (16 / clockMass D.N D.β D.ρ) * ∫ q, (cdf D q)⁻¹ ∂freeMeasure D ≤
      (16 / clockMass D.N D.β D.ρ) * (-Real.log D.s) :=
    mul_le_mul_of_nonneg_left hL (div_nonneg (by norm_num) hM.le)
  rw [← hVarEq]
  calc variance (weightedPlantedScore D f) (physicalLaw D)
      ≤ 4 * ∫ q, f q^2 * Thermal.scoreEnergy D q ∂freeMeasure D := hV
    _ ≤ 4 * ((16 / clockMass D.N D.β D.ρ) * (-Real.log D.s)) :=
        mul_le_mul_of_nonneg_left (hPrice.trans hcalc) (by norm_num)
    _ = 64 * (-Real.log D.s) / clockMass D.N D.β D.ρ := by ring

private theorem planted_path_integrable (D : Trial)
    {f : Level → ℝ} (hf : Measurable f) (hb : ∀ q, |f q| ≤ 1) :
    Integrable (fun ω : SKSharp.Path.Point D => (weightedPlantedScore D f (show Sample D from ω))^2)
      (SKSharp.Path.law D) := by
  have :IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hcoe : Measurable (fun ω : SKSharp.Path.Point D => (show Sample D from ω)) :=
    fun _ h => h.nullMeasurableSet
  have hm : Measurable
      (fun ω : SKSharp.Path.Point D => (weightedPlantedScore D f (show Sample D from ω))^2) :=
    ((planted_measurable D hf).pow_const 2).comp hcoe
  have hB : ∀ z : Sample D, |weightedPlantedScore D f z| ≤ 4 * (freeMeasure D).real univ := by
    intro z
    have h := norm_integral_le_of_norm_le_const (μ := freeMeasure D)
      (f := fun q => f q * UpperFlank.rawPlanted D q z) (C := 4)
      (Filter.Eventually.of_forall fun q => by
        show ‖f q * UpperFlank.rawPlanted D q z‖ ≤ 4
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := mul_le_mul (hb q) (UpperFlank.rawPlanted_bound D q z) (abs_nonneg _) zero_le_one
        linarith)
    rw [Real.norm_eq_abs] at h
    exact h
  refine Integrable.of_bound hm.aestronglyMeasurable ((4 * (freeMeasure D).real univ)^2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2

public theorem PairingScore : SKSharp.EL.PairingScoreStatement := by
  intro s a ha hb
  have hN : 2 ≤ s.D.N := by
    have h1 := s.size
    have h2 := s.hm
    omega
  have ht : 0 < s.D.ρ := s.time.1
  refine ⟨planted_path_integrable s.D ha hb, ?_⟩
  have hc : (∫ ω, (SKSharp.EL.plantedIntegral s a ω)^2 ∂SKSharp.Path.law s.D) =
      ∫ z, (weightedPlantedScore s.D a z)^2 ∂physicalLaw s.D :=
    Thermal.integralCompletion (Ω := Sample s.D) (physicalLaw s.D)
      (f := fun z => (weightedPlantedScore s.D a z)^2) ((planted_measurable s.D ha).pow_const 2)
  rw [hc]
  exact planted_moment s.D hN ht s.clock s.transport ha hb

end SKSharp.EarlyLong.Proofs
