module
public import SX.Long.Statements.ExteriorData
public import ShortThermalF2
public import EnergyRoughThermal
public import EnergyThermalWeightedNumbers
public import MovingSecond
public import UShortUnaryPin
public import SKUpper.Assemblies.II.SupportTrace
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Assemblies.II.SpinMeanEvolution
public import SKUpper.W.K_II_4_slope_206324a1540e.Main
public import SKUpper.W.K_II_4_trace_8eac066918e0.Main
public import SKUpper.Assemblies.Native

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Long.Proofs

private theorem support_trace : SKUpper.SupportTraceStatement :=
  SKUpper.supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main SKUpper.spinMomentsBracketsMeanEvolution_of_base)
    (SKUpper.W.K_II_4_trace_8eac066918e0.main native.spin.2.1)

private theorem logSize_nonneg_aux (N : ℕ) : 0 ≤ SKUpper.logSize N := by
  unfold SKUpper.logSize
  have h0 : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ 2 + (N:ℝ) by linarith)
  linarith

private theorem neg_log_floor_aux (D : SKUpper.Trial) (Δ R : ℝ) (hN : 2 ≤ D.N)
    (hΔ : (D.N : ℝ)⁻¹ ≤ Δ) (hfl : Δ ^ 2 / D.s ≤ R * SKUpper.logSize D.N ^ R) (hR : 1 ≤ R) :
    -Real.log D.s ≤ (2 + R + Real.log R) * SKUpper.logSize D.N := by
  have hs : 0 < D.s := D.floorRange.1
  have hNpos : (0:ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hN0 : (0:ℝ) ≤ D.N := hNpos.le
  have hNne : (D.N:ℝ) ≠ 0 := hNpos.ne'
  have hlogPos : 0 ≤ Real.log (2 + (D.N:ℝ)) := Real.log_nonneg (by linarith)
  have hL1 : 1 ≤ SKUpper.logSize D.N := by unfold SKUpper.logSize; linarith
  have hL0 : 0 < SKUpper.logSize D.N := by linarith
  have hlogNle : Real.log (D.N:ℝ) ≤ Real.log (2 + (D.N:ℝ)) :=
    Real.log_le_log hNpos (by linarith)
  have hlogNL : Real.log (D.N:ℝ) ≤ SKUpper.logSize D.N := by
    unfold SKUpper.logSize; linarith
  have h1 : ((D.N:ℝ)⁻¹) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hN0) hΔ 2
  have h2 : ((D.N:ℝ)⁻¹) ^ 2 / D.s ≤ R * SKUpper.logSize D.N ^ R :=
    (div_le_div_of_nonneg_right h1 hs.le).trans hfl
  have h3 : (D.N:ℝ) ^ 2 * (((D.N:ℝ)⁻¹) ^ 2 / D.s) = D.s⁻¹ := by
    have hNN : (D.N:ℝ) * (D.N:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNne
    calc (D.N:ℝ) ^ 2 * (((D.N:ℝ)⁻¹) ^ 2 / D.s)
        = ((D.N:ℝ) * (D.N:ℝ)⁻¹) ^ 2 * D.s⁻¹ := by ring
      _ = D.s⁻¹ := by rw [hNN]; ring
  have hinv : D.s⁻¹ ≤ (D.N:ℝ) ^ 2 * (R * SKUpper.logSize D.N ^ R) := by
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hRpos : 0 < R := by linarith
  have hLR : 0 < SKUpper.logSize D.N ^ R := Real.rpow_pos_of_pos hL0 R
  have hlogle : Real.log D.s⁻¹ ≤ Real.log ((D.N:ℝ) ^ 2 * (R * SKUpper.logSize D.N ^ R)) :=
    Real.log_le_log (inv_pos.mpr hs) hinv
  have hA := Real.log_mul (pow_pos hNpos 2).ne' (mul_pos hRpos hLR).ne'
  have hB := Real.log_mul hRpos.ne' hLR.ne'
  have hC := Real.log_rpow hL0 R
  have hD2 : Real.log ((D.N:ℝ) ^ 2) = 2 * Real.log D.N := by simp [Real.log_pow]
  have hR0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLlog : Real.log (SKUpper.logSize D.N) ≤ SKUpper.logSize D.N := by
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hLR' : R * Real.log (SKUpper.logSize D.N) ≤ R * SKUpper.logSize D.N :=
    mul_le_mul_of_nonneg_left hLlog hRpos.le
  have hRL : Real.log R ≤ Real.log R * SKUpper.logSize D.N := le_mul_of_one_le_right hR0 hL1
  have key : (2 + R + Real.log R) * SKUpper.logSize D.N
      = 2 * SKUpper.logSize D.N + R * SKUpper.logSize D.N + Real.log R * SKUpper.logSize D.N := by
    ring
  rw [← Real.log_inv, key]
  linarith

private theorem score_of_trial (D : SKUpper.Trial) (hD : SKUpper.MomentTrial D) {K0 t : ℝ}
    (hK0 : 0 ≤ K0) (hlog : -Real.log D.s ≤ K0 * SKUpper.logSize D.N)
    (ht : 32 * K0 * SKUpper.logSize D.N ≤ t) :
    Integrable (SKSharp.Thermal.scoreEnergy D) (SKUpper.freeMeasure D) ∧
    SKSharp.Thermal.bandScoreEnergy D 0 ≤ t / SKUpper.clockMass D.N D.β D.ρ ∧
    Integrable (SKSharp.Moving.scoreRate D) (SKUpper.freeMeasure D) ∧
    (∫ q, SKSharp.Moving.scoreRate D q ∂SKUpper.freeMeasure D) ≤
      t / SKUpper.clockMass D.N D.β D.ρ := by
  have hN : 2 ≤ D.N := hD.1
  have hβ : 1 < D.β := hD.2.1
  have hρ : 0 < D.ρ := hD.2.2.1
  have hβpos : 0 < D.β := by linarith
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hNpos : (0:ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hM : 0 < SKUpper.clockMass D.N D.β D.ρ := by
    unfold SKUpper.clockMass SKUpper.fieldSpeed
    exact mul_pos hNpos (mul_pos (pow_pos hβpos 2) hρ)
  have hL0 : 0 ≤ SKUpper.logSize D.N := logSize_nonneg_aux D.N
  have hKL : 0 ≤ K0 * SKUpper.logSize D.N := mul_nonneg hK0 hL0
  have hsupp : ∀ᵐ q ∂SKUpper.freeMeasure D, q ∈ SKUpper.freeSupport D :=
    Measure.support_mem_ae

  have hpt : ∀ᵐ q ∂SKUpper.freeMeasure D,
      SKSharp.Thermal.scoreEnergy D q ≤
        (4 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹ := by
    filter_upwards [hsupp] with q hq
    have hH := (support_trace D hD q hq).2.2.2.1
    have hc := SKSharp.Thermal.cdf_positive D q
    show SKUpper.meanHessianSquare D q / SKUpper.cdf D q ≤ _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hH (inv_nonneg.mpr hc.le)
  have hI : Integrable (SKSharp.Thermal.scoreEnergy D) (SKUpper.freeMeasure D) :=
    SKSharp.Thermal.scoreEnergy_integrable D hN hρ
  have hE : (∫ q, SKSharp.Thermal.scoreEnergy D q ∂SKUpper.freeMeasure D) ≤
      (4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N) := by
    have hC := SKSharp.Energy.freeCDF_inv_integral D
    have hc4 : 0 ≤ 4 / SKUpper.clockMass D.N D.β D.ρ := div_nonneg (by norm_num) hM.le
    calc (∫ q, SKSharp.Thermal.scoreEnergy D q ∂SKUpper.freeMeasure D)
        ≤ ∫ q, (4 / SKUpper.clockMass D.N D.β D.ρ) * (SKUpper.cdf D q)⁻¹ ∂SKUpper.freeMeasure D :=
          integral_mono_ae hI (hC.1.const_mul _) hpt
      _ = (4 / SKUpper.clockMass D.N D.β D.ρ) * ∫ q, (SKUpper.cdf D q)⁻¹ ∂SKUpper.freeMeasure D :=
          integral_const_mul _ _
      _ ≤ (4 / SKUpper.clockMass D.N D.β D.ρ) * (-Real.log D.s) :=
          mul_le_mul_of_nonneg_left hC.2 hc4
      _ ≤ (4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N) :=
          mul_le_mul_of_nonneg_left hlog hc4

  have hcut : ∀ᵐ q ∂SKUpper.freeMeasure D, q ∈ SKSharp.Thermal.cutoffBand 0 :=
    Filter.Eventually.of_forall fun q => show (0:ℝ) ≤ (q:ℝ) from q.property.1
  have hrestr : (SKUpper.freeMeasure D).restrict (SKSharp.Thermal.cutoffBand 0) =
      SKUpper.freeMeasure D :=
    Measure.restrict_eq_self_of_ae_mem hcut
  have hband : SKSharp.Thermal.bandScoreEnergy D 0 ≤
      (4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N) := by
    unfold SKSharp.Thermal.bandScoreEnergy
    rw [hrestr]
    exact hE
  have hI2 : Integrable (SKSharp.Moving.scoreRate D) (SKUpper.freeMeasure D) := by
    have := hfin
    exact (SKSharp.Moving.energy_integrable D (SKUpper.freeMeasure D)).const_mul 8
  have hcutRate := SKSharp.Energy.thermalScoreRate_le_bandEnergy D hN hρ 0
  have hrate : (∫ q, SKSharp.Moving.scoreRate D q ∂SKUpper.freeMeasure D) ≤
      8 * ((4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N)) := by
    have e : (∫ q, SKSharp.Moving.scoreRate D q ∂SKUpper.freeMeasure D) =
        ∫ q in SKSharp.Thermal.cutoffBand 0, SKSharp.Moving.scoreRate D q ∂SKUpper.freeMeasure D := by
      rw [hrestr]
    rw [e]
    exact hcutRate.trans (mul_le_mul_of_nonneg_left hband (by norm_num))
  have h32 : 32 * K0 * SKUpper.logSize D.N = 32 * (K0 * SKUpper.logSize D.N) := by ring
  rw [h32] at ht
  refine ⟨hI, ?_, hI2, ?_⟩
  · refine hband.trans ?_
    calc (4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N)
        = (4 * (K0 * SKUpper.logSize D.N)) / SKUpper.clockMass D.N D.β D.ρ := by ring
      _ ≤ t / SKUpper.clockMass D.N D.β D.ρ :=
          div_le_div_of_nonneg_right (by linarith) hM.le
  · refine hrate.trans ?_
    calc 8 * ((4 / SKUpper.clockMass D.N D.β D.ρ) * (K0 * SKUpper.logSize D.N))
        = (32 * (K0 * SKUpper.logSize D.N)) / SKUpper.clockMass D.N D.β D.ρ := by ring
      _ ≤ t / SKUpper.clockMass D.N D.β D.ρ :=
          div_le_div_of_nonneg_right ht hM.le

public theorem ExteriorScore : SKSharp.Long.Exterior.ScoreStatement := by
  unfold SKSharp.Long.Exterior.ScoreStatement SKSharp.Long.Across
  intro β hβ K R hR
  refine ⟨32 * (2 + R + Real.log R) + 1, 1, ?_, zero_le_one, Filter.Eventually.of_forall ?_⟩
  · have := Real.log_nonneg hR
    linarith
  · intro n d hβd hKd hRd hN t ht
    subst hN
    rw [Real.rpow_one] at ht
    have hMT : SKUpper.MomentTrial d.D := d.moment.1
    have hΔ : (d.D.N : ℝ)⁻¹ ≤ d.Δ := d.moment.2.1
    have hfl : d.Δ ^ 2 / d.D.s ≤ R * SKUpper.logSize d.D.N ^ R := by
      have h := d.floorBound
      rw [hRd] at h
      exact h
    have hlog := neg_log_floor_aux d.D d.Δ R hMT.1 hΔ hfl hR
    have hK0 : 0 ≤ 2 + R + Real.log R := by
      have := Real.log_nonneg hR
      linarith
    have hL0 : 0 ≤ SKUpper.logSize d.D.N := logSize_nonneg_aux d.D.N
    have ht' : 32 * (2 + R + Real.log R) * SKUpper.logSize d.D.N ≤ t := by
      have e : (32 * (2 + R + Real.log R) + 1) * SKUpper.logSize d.D.N
          = 32 * (2 + R + Real.log R) * SKUpper.logSize d.D.N + SKUpper.logSize d.D.N := by ring
      linarith
    exact score_of_trial d.D hMT hK0 hlog ht'

end SKSharp.Long.Proofs
