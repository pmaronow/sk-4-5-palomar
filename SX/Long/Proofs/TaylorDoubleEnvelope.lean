module
public import SX.Long.Statements.TaylorBasic
import UCoarseBand

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper
open scoped Classical ENNReal Topology
set_option maxHeartbeats 1000000

private noncomputable def pointCost (d : SKSharp.Long.Row) (p : SKUpper.Level) : ℝ :=
  d.H * (|SKSharp.Long.Taylor.curv d p| * SKSharp.Long.Taylor.variance d p +
    SKSharp.Long.Taylor.gain d p * SKSharp.Long.Taylor.therm d p)

private theorem at_measurable (d : SKSharp.Long.Row) :
    MeasurableSet (Set.ofPred (SKSharp.Long.Taylor.At d)) := by
  change MeasurableSet (Ioo (0 : SKUpper.Level) 1 ∩ SKUpper.freeSupport d.D)
  have hs : IsClosed (SKUpper.freeSupport d.D) := Measure.isClosed_support
  exact measurableSet_Ioo.inter hs.measurableSet

private theorem point_variance_nonneg (d : SKSharp.Long.Row) (p : SKUpper.Level) :
    0 ≤ SKSharp.Long.Taylor.variance d p := by
  unfold SKSharp.Long.Taylor.variance
  exact integral_nonneg fun _ => sq_nonneg _

private theorem point_thermal_nonneg (d : SKSharp.Long.Row) (p : SKUpper.Level) :
    0 ≤ SKSharp.Long.Taylor.therm d p := by
  unfold SKSharp.Long.Taylor.therm SKUpper.physicalThermalSquare
  exact integral_nonneg fun _ => sq_nonneg _

private theorem gain_nonneg (d : SKSharp.Long.Row) (p : SKUpper.Level) :
    0 ≤ SKSharp.Long.Taylor.gain d p := by
  unfold SKSharp.Long.Taylor.gain
  exact add_nonneg (Paper.parisiCDF_nonneg d.D.profile.val p)
    (SKUpper.varianceMap d.D p).property.1

private theorem gain_le_near (d : SKSharp.Long.Row) (p : SKUpper.Level)
    (hp : SKSharp.Long.Taylor.Near d p) :
    SKSharp.Long.Taylor.gain d p ≤ (2 + d.K.far) * d.v := by
  have hb : p ∈ SKUpper.cdfBand d.D d.i := by
    simpa [SKSharp.Long.Row.v] using hp.2.1.1
  have hb' : d.v ≤ 1 ∧ d.v ≤ SKUpper.cdf d.D p ∧
      (SKUpper.cdf d.D p < 2 * d.v ∨
        (1 < 2 * d.v ∧ SKUpper.cdf d.D p = 1)) := by
    simpa [SKSharp.Long.Row.v, SKUpper.cdfBand] using hb
  have hc : SKUpper.cdf d.D p ≤ 2 * d.v := by
    rcases hb'.2.2 with h | ⟨h, he⟩
    · exact le_of_lt h
    · rw [he]
      exact le_of_lt h
  have hv : (SKUpper.varianceMap d.D p : ℝ) ≤ d.K.far * d.v := by
    simpa [SKSharp.Long.Row.v, SKUpper.hardNear] using hp.2.1.2
  unfold SKSharp.Long.Taylor.gain
  linarith

private theorem gain_measurable (d : SKSharp.Long.Row) :
    Measurable (SKSharp.Long.Taylor.gain d) := by
  have hc : Measurable (fun p : SKUpper.Level => SKUpper.cdf d.D (p : ℝ)) :=
    (Paper.parisiCDF_measurable d.D.profile.val).comp measurable_subtype_coe
  have hv : Measurable (fun p : SKUpper.Level => (SKUpper.varianceMap d.D p : ℝ)) :=
    (continuous_subtype_val.comp
      (SKSharp.UpperFlank.varianceMap_continuous d.geo.clock)).measurable
  unfold SKSharp.Long.Taylor.gain
  exact hc.add hv

private theorem pointCost_integrable_estimate (d : SKSharp.Long.Row)
    (hB : SKSharp.Long.Taylor.Base d) (hR : SKSharp.Long.Taylor.Regular d)
    {μ : Measure SKUpper.Level}
    (hNear : ∀ᵐ p ∂μ, SKSharp.Long.Taylor.Near d p)
    (hVar : Integrable (SKSharp.Long.Taylor.variance d) μ)
    (hTherm : Integrable (SKSharp.Long.Taylor.therm d) μ) :
    Integrable (pointCost d) μ ∧
      (∫ p, pointCost d p ∂μ) ≤ d.H *
        (2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μ) +
          (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μ)) := by
  have hAt : ∀ᵐ p ∂μ, p ∈ Set.ofPred (SKSharp.Long.Taylor.At d) := by
    filter_upwards [hNear] with p hp
    exact hp.1
  have hCurv : AEStronglyMeasurable (SKSharp.Long.Taylor.curv d) μ := by
    have h := hR.curve.aestronglyMeasurable (μ := μ) (at_measurable d)
    rw [Measure.restrict_eq_self_of_ae_mem hAt] at h
    exact h
  have hCurvAbs : AEStronglyMeasurable
      (fun p => |SKSharp.Long.Taylor.curv d p|) μ := by
    simpa only [Real.norm_eq_abs] using hCurv.norm
  have hPoint : ∀ᵐ p ∂μ,
      pointCost d p ≤ d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
        (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p) := by
    filter_upwards [hNear] with p hp
    have hv := point_variance_nonneg d p
    have ht := point_thermal_nonneg d p
    have hg := gain_le_near d p hp
    have h1 := mul_le_mul_of_nonneg_right hp.2.2 hv
    have h2 := mul_le_mul_of_nonneg_right hg ht
    have h3 := add_le_add h1 h2
    exact mul_le_mul_of_nonneg_left h3 hB.signs.2.2.2.1.le
  have hMajor : Integrable
      (fun p => d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
        (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p)) μ := by
    exact ((hVar.const_mul (2 * d.B)).add
      (hTherm.const_mul ((2 + d.K.far) * d.v))).const_mul d.H
  have hCostMeas : AEStronglyMeasurable (pointCost d) μ := by
    have hsum : AEStronglyMeasurable
        (fun p => |SKSharp.Long.Taylor.curv d p| * SKSharp.Long.Taylor.variance d p +
          SKSharp.Long.Taylor.gain d p * SKSharp.Long.Taylor.therm d p) μ :=
      (hCurvAbs.mul hVar.aestronglyMeasurable).add
        ((gain_measurable d).aestronglyMeasurable.mul hTherm.aestronglyMeasurable)
    change AEStronglyMeasurable
      (fun p => d.H * (|SKSharp.Long.Taylor.curv d p| * SKSharp.Long.Taylor.variance d p +
        SKSharp.Long.Taylor.gain d p * SKSharp.Long.Taylor.therm d p)) μ
    exact measurable_const.aestronglyMeasurable.mul hsum
  have hNorm : ∀ᵐ p ∂μ,
      ‖pointCost d p‖ ≤ d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
        (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p) := by
    filter_upwards [hNear] with p hp
    have hv := point_variance_nonneg d p
    have ht := point_thermal_nonneg d p
    have hg0 := gain_nonneg d p
    have hg := gain_le_near d p hp
    have hf0 : 0 ≤ pointCost d p := by
      unfold pointCost
      exact mul_nonneg hB.signs.2.2.2.1.le
        (add_nonneg (mul_nonneg (abs_nonneg _) hv) (mul_nonneg hg0 ht))
    have hm0 : 0 ≤ d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
        (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p) :=
      mul_nonneg hB.signs.2.2.2.1.le
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB.signs.2.2.2.2.1) hv)
          (mul_nonneg (mul_nonneg (by linarith [d.K.positive.2.2.1]) hB.signs.2.1.le) ht))
    have h1 := mul_le_mul_of_nonneg_right hp.2.2 hv
    have h2 := mul_le_mul_of_nonneg_right hg ht
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hB.signs.2.2.2.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg hf0]
    exact h3
  have hCost : Integrable (pointCost d) μ := hMajor.mono' hCostMeas hNorm
  have hEval :
      (∫ p, d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
        (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p) ∂μ) =
      d.H * (2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μ) +
        (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μ)) := by
    rw [integral_const_mul, integral_add
      (hVar.const_mul (2 * d.B)) (hTherm.const_mul ((2 + d.K.far) * d.v)),
      integral_const_mul, integral_const_mul]
  refine ⟨hCost, ?_⟩
  calc
    (∫ p, pointCost d p ∂μ) ≤
        ∫ p, d.H * (2 * d.B * SKSharp.Long.Taylor.variance d p +
          (2 + d.K.far) * d.v * SKSharp.Long.Taylor.therm d p) ∂μ :=
      integral_mono_ae hCost hMajor hPoint
    _ = _ := hEval

private theorem fst_integral_le {π : Measure (SKUpper.Level × SKUpper.Level)}
    {η : Measure SKUpper.Level} {f : SKUpper.Level → ℝ}
    (hπ : π.map Prod.fst ≤ (2 : ℝ≥0∞) • η) (h0 : ∀ p, 0 ≤ f p)
    (hfi : Integrable f ((2 : ℝ≥0∞) • η)) :
    (∫ p, f p ∂(π.map Prod.fst)) ≤ 2 * (∫ p, f p ∂η) := by
  have hle := integral_mono_measure hπ (ae_of_all _ h0) hfi
  rw [integral_smul_measure, smul_eq_mul] at hle
  simpa using hle

private theorem snd_integral_le {π : Measure (SKUpper.Level × SKUpper.Level)}
    {η : Measure SKUpper.Level} {f : SKUpper.Level → ℝ}
    (hπ : π.map Prod.snd ≤ η) (h0 : ∀ p, 0 ≤ f p)
    (hfi : Integrable f η) :
    (∫ p, f p ∂(π.map Prod.snd)) ≤ ∫ p, f p ∂η := by
  exact integral_mono_measure hπ (ae_of_all _ h0) hfi

private theorem row_double_envelope (d : SKSharp.Long.Row) (t : ℝ)
    (hBase : SKSharp.Long.Taylor.Base d) (hReg : SKSharp.Long.Taylor.Regular d)
    (hMom : SKSharp.Long.Taylor.Moments d t)
    (hTlarge : max 6 (3 * (2 + d.K.far)) ≤ t) :
    SKSharp.Long.Taylor.Envelope d (SKSharp.Long.Taylor.doubleCost d) (t ^ 2) := by
  obtain ⟨hM, hv, hv1, hH, hB, hDelta⟩ := hBase.signs
  let μF : Measure SKUpper.Level := d.π.map Prod.fst
  let μS : Measure SKUpper.Level := d.π.map Prod.snd
  let V : ℝ := SKUpper.integratedVariance d.D d.η
  let T : ℝ := ∫ p, SKSharp.Long.Taylor.therm d p ∂d.η
  have hVeq : SKUpper.integratedVariance d.D d.η =
      ∫ p, SKSharp.Long.Taylor.variance d p ∂d.η := rfl
  have hVnonneg : 0 ≤ V := hMom.variance
  have hTnonneg : 0 ≤ T := by
    apply integral_nonneg
    intro p
    exact point_thermal_nonneg d p
  have hVarScale : Integrable (SKSharp.Long.Taylor.variance d) ((2 : ℝ≥0∞) • d.η) :=
    hBase.varianceInt.smul_measure (by norm_num)
  have hThermScale : Integrable (SKSharp.Long.Taylor.therm d) ((2 : ℝ≥0∞) • d.η) :=
    hMom.thermal.1.smul_measure (by norm_num)
  have hVF : (∫ p, SKSharp.Long.Taylor.variance d p ∂μF) ≤ 2 * V := by
    have h := fst_integral_le hBase.later (point_variance_nonneg d) hVarScale
    simpa [μF, V, hVeq] using h
  have hVS : (∫ p, SKSharp.Long.Taylor.variance d p ∂μS) ≤ V := by
    have h := snd_integral_le hBase.earlier (point_variance_nonneg d) hBase.varianceInt
    simpa [μS, V, hVeq] using h
  have hTF : (∫ p, SKSharp.Long.Taylor.therm d p ∂μF) ≤ 2 * T := by
    have h := fst_integral_le hBase.later (point_thermal_nonneg d) hThermScale
    simpa [μF, T] using h
  have hTS : (∫ p, SKSharp.Long.Taylor.therm d p ∂μS) ≤ T := by
    have h := snd_integral_le hBase.earlier (point_thermal_nonneg d) hMom.thermal.1
    simpa [μS, T] using h
  have hNear2 : ∀ᵐ p ∂((2 : ℝ≥0∞) • d.η), SKSharp.Long.Taylor.Near d p :=
    Measure.ae_smul_measure hBase.near (2 : ℝ≥0∞)
  have hNearF : ∀ᵐ p ∂μF, SKSharp.Long.Taylor.Near d p :=
    hNear2.filter_mono (ae_mono hBase.later)
  have hNearS : ∀ᵐ p ∂μS, SKSharp.Long.Taylor.Near d p :=
    hBase.near.filter_mono (ae_mono hBase.earlier)
  have hVarF : Integrable (SKSharp.Long.Taylor.variance d) μF :=
    hVarScale.mono_measure hBase.later
  have hThermF : Integrable (SKSharp.Long.Taylor.therm d) μF :=
    hThermScale.mono_measure hBase.later
  have hVarS : Integrable (SKSharp.Long.Taylor.variance d) μS :=
    hBase.varianceInt.mono_measure hBase.earlier
  have hThermS : Integrable (SKSharp.Long.Taylor.therm d) μS :=
    hMom.thermal.1.mono_measure hBase.earlier
  have hCostF := pointCost_integrable_estimate d hBase hReg hNearF hVarF hThermF
  have hCostS := pointCost_integrable_estimate d hBase hReg hNearS hVarS hThermS
  have hCostFπ : Integrable (fun z : SKUpper.Level × SKUpper.Level => pointCost d z.1) d.π := by
    exact (integrable_map_measure hCostF.1.aestronglyMeasurable measurable_fst.aemeasurable).1 hCostF.1
  have hCostSπ : Integrable (fun z : SKUpper.Level × SKUpper.Level => pointCost d z.2) d.π := by
    exact (integrable_map_measure hCostS.1.aestronglyMeasurable measurable_snd.aemeasurable).1 hCostS.1
  have hRight : Integrable (SKSharp.Long.Taylor.doubleCost d) d.π := by
    change Integrable (fun z : SKSharp.LongList => pointCost d z.1) d.π
    exact hCostFπ
  have hLeft : Integrable (fun z => SKSharp.Long.Taylor.doubleCost d (SKSharp.Long.diag z)) d.π := by
    change Integrable (fun z : SKSharp.LongList => pointCost d z.2) d.π
    exact hCostSπ
  have hFstEq : (∫ z, pointCost d z.1 ∂d.π) = ∫ p, pointCost d p ∂μF :=
    (integral_map measurable_fst.aemeasurable hCostF.1.aestronglyMeasurable).symm
  have hSndEq : (∫ z, pointCost d z.2 ∂d.π) = ∫ p, pointCost d p ∂μS :=
    (integral_map measurable_snd.aemeasurable hCostS.1.aestronglyMeasurable).symm
  have hSumEq :
      (∫ z, SKSharp.Long.Taylor.doubleCost d (SKSharp.Long.diag z) +
        SKSharp.Long.Taylor.doubleCost d z ∂d.π) =
      (∫ p, pointCost d p ∂μS) + (∫ p, pointCost d p ∂μF) := by
    calc
      _ = ∫ z, pointCost d z.2 + pointCost d z.1 ∂d.π := by
        apply integral_congr_ae
        filter_upwards [] with z
        rfl
      _ = _ := by rw [integral_add hCostSπ hCostFπ, hSndEq, hFstEq]
  have hH0 := hH.le
  have hB0 := hB
  have hc0 : 0 ≤ 2 + d.K.far := by linarith [d.K.positive.2.2.1]
  have hFinner :
      2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μF) +
        (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μF) ≤
      4 * d.B * V + 2 * (2 + d.K.far) * d.v * T := by
    have h1 := mul_le_mul_of_nonneg_left hVF
      (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hB0)
    have h2 := mul_le_mul_of_nonneg_left hTF (mul_nonneg hc0 hv.le)
    calc
      _ ≤ 2 * d.B * (2 * V) + (2 + d.K.far) * d.v * (2 * T) := add_le_add h1 h2
      _ = _ := by ring
  have hSinner :
      2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μS) +
        (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μS) ≤
      2 * d.B * V + (2 + d.K.far) * d.v * T := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hVS
        (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hB0))
      (mul_le_mul_of_nonneg_left hTS (mul_nonneg hc0 hv.le))
  have hFbound : (∫ p, pointCost d p ∂μF) ≤
      4 * d.B * d.H * V + 2 * (2 + d.K.far) * d.H * (d.v * T) := by
    calc
      _ ≤ d.H * (2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μF) +
          (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μF)) := hCostF.2
      _ ≤ d.H * (4 * d.B * V + 2 * (2 + d.K.far) * d.v * T) :=
        mul_le_mul_of_nonneg_left hFinner hH0
      _ = _ := by ring
  have hSbound : (∫ p, pointCost d p ∂μS) ≤
      2 * d.B * d.H * V + (2 + d.K.far) * d.H * (d.v * T) := by
    calc
      _ ≤ d.H * (2 * d.B * (∫ p, SKSharp.Long.Taylor.variance d p ∂μS) +
          (2 + d.K.far) * d.v * (∫ p, SKSharp.Long.Taylor.therm d p ∂μS)) := hCostS.2
      _ ≤ d.H * (2 * d.B * V + (2 + d.K.far) * d.v * T) :=
        mul_le_mul_of_nonneg_left hSinner hH0
      _ = _ := by ring
  have hTbound : T ≤ t / (d.M * d.v) := hMom.thermal.2
  have hcancel : d.v * T ≤ t / d.M := by
    calc
      d.v * T ≤ d.v * (t / (d.M * d.v)) := mul_le_mul_of_nonneg_left hTbound hv.le
      _ = t / d.M := by field_simp [ne_of_gt hM, ne_of_gt hv]
  have hSumBound :
      (∫ z, SKSharp.Long.Taylor.doubleCost d (SKSharp.Long.diag z) +
        SKSharp.Long.Taylor.doubleCost d z ∂d.π) ≤
      6 * d.B * d.H * V + 3 * (2 + d.K.far) * t * d.H / d.M := by
    rw [hSumEq, add_comm]
    calc
      _ ≤ (4 * d.B * d.H * V + 2 * (2 + d.K.far) * d.H * (d.v * T)) +
          (2 * d.B * d.H * V + (2 + d.K.far) * d.H * (d.v * T)) :=
        add_le_add hFbound hSbound
      _ = 6 * d.B * d.H * V + 3 * (2 + d.K.far) * d.H * (d.v * T) := by ring
      _ ≤ 6 * d.B * d.H * V + 3 * (2 + d.K.far) * d.H * (t / d.M) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcancel
          (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hc0) hH0))
      _ = _ := by ring
  have hA : 1 ≤ d.A :=
    (one_le_div (sq_pos_of_pos (radius_pos d.D.positiveSize))).2 d.geo.time.1
  have hPb : 0 ≤ SKUpper.pressureBudget d.D.N * d.A ^ (-(1 / 100 : ℝ)) :=
    mul_nonneg (by unfold SKUpper.pressureBudget; positivity)
      (Real.rpow_nonneg (zero_le_one.trans hA) _)
  have hRest : d.B * d.H * V + d.H / d.M ≤ d.restScale := by
    unfold SKSharp.Long.Row.restScale
    have h1 : 0 ≤ d.B * d.H * SKUpper.integratedVariance d.D d.η :=
      mul_nonneg (mul_nonneg hB0 hH0) hVnonneg
    have h2 : 0 ≤ d.H / d.M := div_nonneg hH0 hM.le
    dsimp [V]
    linarith
  have ht0 : 0 ≤ t := le_trans (le_trans (by norm_num) (le_max_left 6 (3 * (2 + d.K.far)))) hTlarge
  have ht6 : 6 ≤ t := le_trans (le_max_left 6 (3 * (2 + d.K.far))) hTlarge
  have htc : 3 * (2 + d.K.far) ≤ t :=
    le_trans (le_max_right 6 (3 * (2 + d.K.far))) hTlarge
  have hcoef1 : 6 ≤ t ^ 2 := by nlinarith
  have hcoef2 : 3 * (2 + d.K.far) * t ≤ t ^ 2 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr htc)]
  have hnonneg1 : 0 ≤ d.B * d.H * V := mul_nonneg (mul_nonneg hB0 hH0) hVnonneg
  have hnonneg2 : 0 ≤ d.H / d.M := div_nonneg hH0 hM.le
  have hparts : 6 * d.B * d.H * V +
      3 * (2 + d.K.far) * t * d.H / d.M ≤
      t ^ 2 * (d.B * d.H * V + d.H / d.M) := by
    calc
      _ ≤ t ^ 2 * (d.B * d.H * V) + t ^ 2 * (d.H / d.M) := by
        apply add_le_add
        · calc
            6 * d.B * d.H * V = 6 * (d.B * d.H * V) := by ring
            _ ≤ t ^ 2 * (d.B * d.H * V) :=
              mul_le_mul_of_nonneg_right hcoef1 hnonneg1
        · calc
            3 * (2 + d.K.far) * t * d.H / d.M =
                (3 * (2 + d.K.far) * t) * (d.H / d.M) := by ring
            _ ≤ t ^ 2 * (d.H / d.M) :=
              mul_le_mul_of_nonneg_right hcoef2 hnonneg2
      _ = _ := by ring
  have hrestScaled := mul_le_mul_of_nonneg_left hRest (sq_nonneg t)
  refine ⟨hLeft, hRight, ?_⟩
  exact hSumBound.trans (hparts.trans hrestScaled)

public theorem TaylorDoubleEnvelope : SKSharp.Long.Taylor.DoubleEnvelopeStatement := by
  unfold SKSharp.Long.Taylor.DoubleEnvelopeStatement SKSharp.Long.Across
  intro β hβ K R hR
  let C : ℝ := max 6 (3 * (2 + K.far))
  refine ⟨C, 0, ?_, ?_, Filter.Eventually.of_forall ?_⟩
  · dsimp [C]
    exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_rfl
  · intro n d hdβ hKeq hRd hN t ht hBase hReg hMom
    have hpow : (SKUpper.logSize n) ^ (0 : ℝ) = 1 := Real.rpow_zero _
    have hfar : K.far = d.K.far := by
      cases hdβ
      cases hKeq
      rfl
    have hlarge : max 6 (3 * (2 + d.K.far)) ≤ t := by
      dsimp [C] at ht
      rw [hpow, mul_one, hfar] at ht
      exact ht
    exact row_double_envelope d t hBase hReg hMom hlarge

end SKSharp.Long.Proofs
