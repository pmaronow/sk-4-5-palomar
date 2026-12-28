module
public import EnergyThermalCutoffTail
public import SitesRankIntegrated
public import HeatRankCutoff
public import LowerReplicaJoint

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

open SKSharp.Heat.Sites
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def thermalCutoffMeasure (D : Trial) (v : ℝ) : Measure Level :=
  ((freeMeasure D).restrict (cutoffBand v)).withDensity (fun p : Level => ENNReal.ofReal (weight v p))

theorem thermalCutoffMeasure_finite (D : Trial) {v : ℝ} (hv : 0 < v) :
    IsFiniteMeasure (thermalCutoffMeasure D v) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hh : IntegrableOn (fun p : Level => weight v p) (cutoffBand v) (freeMeasure D) :=
    integrableOn_of_abs_bound (K:=1/v^2) (cutoffBand_measurable _) (thermalWeight_continuous hv).measurable
      (fun p _ => (abs_of_nonneg (thermalWeight_bound hv p).1).trans_le (thermalWeight_bound hv p).2)
  exact isFiniteMeasure_withDensity_ofReal hh.hasFiniteIntegral

theorem thermalCutoffMeasure_integral (D : Trial) {v : ℝ} (hv : 0 < v) (f : Level → ℝ) :
    (∫ p, f p ∂thermalCutoffMeasure D v) =
      ∫ p in cutoffBand v, weight v p*f p ∂freeMeasure D := by
  let ν := (freeMeasure D).restrict (cutoffBand v)
  let a := fun p : Level => ENNReal.ofReal (weight v p)
  have ha : Measurable a := ENNReal.measurable_ofReal.comp (thermalWeight_continuous hv).measurable
  have ha' : ∀ᵐ p ∂ν, a p < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hZ (p : Level) : (a p).toReal = weight v p := ENNReal.toReal_ofReal (thermalWeight_bound hv p).1
  have h := integral_withDensity_eq_integral_toReal_smul ha ha' f
  change (∫ p, f p ∂ν.withDensity a) = ∫ p, weight v p*f p ∂ν
  simpa only [hZ,smul_eq_mul] using h

theorem cutoffMeasure_ae_of_band (D : Trial) {v : ℝ} (hv : 0 < v) {f : Level → Prop}
    (h : ∀ᵐ p ∂(freeMeasure D).restrict (cutoffBand v), f p) :
    ∀ᵐ p ∂thermalCutoffMeasure D v, f p := by
  unfold thermalCutoffMeasure
  exact (ae_withDensity_iff (ENNReal.measurable_ofReal.comp (thermalWeight_continuous hv).measurable)).mpr
    (h.mono fun _ hp _ => hp)

theorem cutoffMeasure_bound (D : Trial) {v B : ℝ} (hv : 0 < v)
    {f : Level → ℝ} (hF : IntegrableOn f (cutoffBand v) (freeMeasure D))
    (hFn : ∀ᵐ p ∂(freeMeasure D).restrict (cutoffBand v), 0 ≤ f p)
    (hB : (∫ p in cutoffBand v, f p ∂freeMeasure D) ≤ B) :
    (∫ p, f p ∂thermalCutoffMeasure D v) ≤ B/v^2 := by
  rw [thermalCutoffMeasure_integral D hv]
  calc
    _ ≤ ∫ p in cutoffBand v, (1/v^2)*f p ∂freeMeasure D :=
      integral_mono_of_nonneg (hFn.mono fun p hp => mul_nonneg (thermalWeight_bound hv p).1 hp)
        (hF.const_mul (1/v^2)) (hFn.mono fun p hp => mul_le_mul_of_nonneg_right (thermalWeight_bound hv p).2 hp)
    _ ≤ _ := (integral_const_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1/v^2)).trans_eq (by ring))

theorem cutoffMeasure_longitudinal_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) :
    (∫ p, longitudinal D p ∂thermalCutoffMeasure D v) ≤ cutoffEnergy D (freeMeasure D) v/v^2 := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hi : IntegrableOn (fun p : Level => (1/v^2)*(cutoffAmplitude D v p)^2) (cutoffBand v) ν :=
    ((cutoffAmplitudeMemLp D hN ht hv 2 (ν:=ν)).integrable_sq.const_mul (1/v^2)).integrableOn
  rw [thermalCutoffMeasure_integral D hv,cutoffEnergy_eq_band D ν hv]
  calc
    _ ≤ ∫ p in cutoffBand v, (1/v^2)*(cutoffAmplitude D v p)^2 ∂ν := by
      refine setIntegral_mono_of_nonneg (fun p _ => mul_nonneg (thermalWeight_bound hv p).1
        (native_longitudinal_nonneg D p)) (fun p hp => ?_) hi
      have hJ := native_longitudinal_nonneg D p
      have hp' : v ≤ (p:ℝ) := hp
      rw [cutoffAmplitude,mul_pow,Real.sq_sqrt hJ,weight,max_eq_left hp']
      have hvm := div_le_div_of_nonneg_left (sq_nonneg (taper v p)) (sq_pos_of_pos hv)
        (pow_le_pow_left₀ hv.le hp' 2)
      exact (mul_le_mul_of_nonneg_right hvm hJ).trans_eq (by ring)
    _ = _ := (integral_const_mul _ _).trans (by ring)

end
end SKSharp.Thermal
