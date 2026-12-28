module
public import ShortThermalIntegrate

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal InnerProductSpace

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

theorem native_longitudinal_continuous (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    Continuous (longitudinal D) := by
  rw [show longitudinal D = fun q => residualVariance D q q from
    funext fun q => (longitudinal_eq_native D q).symm]
  apply continuous_of_dominated (bound := fun _ => (4 : ℝ))
  · intro z
    exact ((directionMeasurable hN ht z z).pow_const 2).aestronglyMeasurable
  · intro z
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (directionBound D z z ω) 2).trans_eq (by norm_num)
  · exact integrable_const _
  · filter_upwards with ω
    exact ((Path.xCont hN ht ω).inner
      (continuous_const (y := Path.spin D ω) |>.sub (Path.xCont hN ht ω))).pow 2

theorem native_longitudinal_nonneg (q : Level) : 0 ≤ longitudinal D q := by
  rw [← longitudinal_eq_native D q]
  exact residualVariance_nonneg D q q

theorem native_longitudinal_le_four (q : Level) : longitudinal D q ≤ 4 := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  rw [← longitudinal_eq_native D q, residualVariance]
  calc
    _ ≤ ∫ _ in (univ : Set (Path.Point D)), (4 : ℝ) ∂Path.law D := by
      rw [setIntegral_univ]
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      filter_upwards with ω
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (directionBound D q q ω) 2).trans_eq (by norm_num)
    _ = _ := by simp [integral_const]

def cutoffAmplitude (v : ℝ) (q : Level) : ℝ :=
  taper v q * Real.sqrt (longitudinal D q)

def cutoffEnergy (ν : Measure Level) (v : ℝ) : ℝ :=
  ∫ q, cutoffAmplitude D v q ^ 2 ∂ν

theorem taper_continuous {v : ℝ} (hv : 0 < v) : Continuous (taper v) := by
  unfold taper
  exact continuous_const.sub
    (continuous_const.div (continuous_id.max continuous_const)
      (fun q => (hv.trans_le (le_max_right q v)).ne'))

theorem cutoffAmplitude_nonneg {v : ℝ} (hv : 0 < v) (q : Level) :
    0 ≤ cutoffAmplitude D v q :=
  mul_nonneg (taperBounds hv (le_refl (q : ℝ))).1 (Real.sqrt_nonneg _)

theorem cutoffAmplitudeMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) (r : ℝ≥0∞) :
    MemLp (cutoffAmplitude D v) r ν := by
  have hc : Continuous (cutoffAmplitude D v) :=
    ((taper_continuous hv).comp continuous_subtype_val).mul
      (Real.continuous_sqrt.comp (native_longitudinal_continuous D hN ht))
  apply MemLp.of_bound hc.measurable.aestronglyMeasurable 2
  refine .of_forall fun q => ?_
  rw [Real.norm_of_nonneg (cutoffAmplitude_nonneg D hv q), cutoffAmplitude]
  exact (mul_le_mul (taperBounds hv (le_refl (q : ℝ))).2.2
    (Real.sqrt_le_sqrt (native_longitudinal_le_four D q)) (Real.sqrt_nonneg _)
    zero_le_one).trans_eq (by norm_num)

theorem cutoffAmplitude_zero {v : ℝ} (hv : 0 < v) {q : Level} (hq : (q : ℝ) ≤ v) :
    cutoffAmplitude D v q = 0 := by
  simp [cutoffAmplitude, taper, max_eq_right hq, hv.ne']

theorem cutoffEnergy_eq_band (ν : Measure Level) {v : ℝ} (hv : 0 < v) :
    cutoffEnergy D ν v = ∫ q in cutoffBand v, cutoffAmplitude D v q ^ 2 ∂ν := by
  rw [cutoffEnergy, ← integral_indicator (cutoffBand_measurable _)]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : q ∈ cutoffBand v
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq, cutoffAmplitude_zero D hv (le_of_not_ge hq), zero_pow (by decide)]

theorem longitudinalTail_le_cutoffEnergy {ν : Measure Level} [IsFiniteMeasure ν]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) :
    (∫ q in cutoffBand (2*v), longitudinal D q ∂ν) ≤ 4*cutoffEnergy D ν v := by
  have hI : Integrable (fun q => (cutoffAmplitude D v q)^2) ν :=
    (cutoffAmplitudeMemLp D hN ht hv 2).integrable_sq
  calc
    _ ≤ ∫ q in cutoffBand (2*v), 4 * (cutoffAmplitude D v q)^2 ∂ν := by
      apply setIntegral_mono_of_nonneg (fun q _ => native_longitudinal_nonneg D q) _
        (hI.const_mul 4).integrableOn
      intro q hq
      have hp : 0 < (q : ℝ) := (by positivity : 0 < 2*v).trans_le hq
      have hvq : v ≤ (q : ℝ) := by linarith [show 2*v ≤ (q : ℝ) from hq]
      have hθ : 1/2 ≤ taper v q := by
        rw [taper, max_eq_left hvq]
        refine (le_sub_comm.mp ?_)
        apply (div_le_iff₀ hp).mpr
        linarith [show 2*v ≤ (q : ℝ) from hq]
      change longitudinal D q ≤ 4 * (taper v q * √(longitudinal D q)) ^ 2
      rw [mul_pow, Real.sq_sqrt (native_longitudinal_nonneg D q)]
      have hθ' : 1 ≤ 4*(taper v q)^2 := by nlinarith [sq_nonneg (taper v q - 1/2)]
      have hJ := mul_le_mul_of_nonneg_right hθ' (native_longitudinal_nonneg D q)
      nlinarith only [hJ]
    _ ≤ ∫ q, 4 * (cutoffAmplitude D v q)^2 ∂ν :=
      setIntegral_le_integral (hI.const_mul 4) (.of_forall fun _ => by positivity)
    _ = _ := integral_const_mul _ _

theorem thermalTail_le_cutoffEnergy {ν : Measure Level} [IsFiniteMeasure ν]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v T : ℝ} (hv : 0 < v)
    (hTraceInt : IntegrableOn (meanCovarianceSquare D) (cutoffBand (2*v)) ν)
    (hTrace : (∫ q in cutoffBand (2*v), meanCovarianceSquare D q ∂ν) ≤ T) :
    (∫ q in cutoffBand (2*v), physicalThermalSquare D q ∂ν) ≤ T + 8*cutoffEnergy D ν v := by
  have hj : Integrable (longitudinal D) ν := Integrable.of_bound
    (native_longitudinal_continuous D hN ht).measurable.aestronglyMeasurable 4
    (.of_forall fun q => by
      rw [Real.norm_of_nonneg (native_longitudinal_nonneg D q)]
      exact native_longitudinal_le_four D q)
  simp_rw [(native.thermal.1 D hN ht).2]
  rw [integral_add hTraceInt (hj.integrableOn.const_mul 2), integral_const_mul]
  linarith only [hTrace, longitudinalTail_le_cutoffEnergy D hN ht hv (ν := ν)]

end
end SKSharp.Thermal
