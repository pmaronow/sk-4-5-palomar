module
public import FourPapersCommon.BoundedLayercake
public import FourPapersCommon.TruncatedPowerIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set Filter FourPapersCommon
open scoped ENNReal Topology

namespace SKSharp
noncomputable section

theorem integral_layercake_to {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (T : ℝ) (hI : Integrable f μ) (hPos : 0 ≤ᵐ[μ] f)
    (hBound : f ≤ᵐ[μ] fun _ => T) :
    (∫ ω, f ω ∂μ) = ∫ t in Ioo (0:ℝ) T, μ.real {ω | t < f ω} := by
  rw [hI.integral_eq_integral_meas_lt hPos,←integral_indicator measurableSet_Ioi,
    ←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact .of_forall fun t => by
    by_cases h₀ : 0 < t
    · by_cases ht : t < T
      · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h₀),
          indicator_of_mem (show t ∈ Ioo (0:ℝ) T from ⟨h₀,ht⟩)]
      · have he : μ {ω | t < f ω} = 0 := by
          apply measure_eq_zero_iff_ae_notMem.mpr
          filter_upwards [hBound] with ω hω
          exact not_lt.mpr (hω.trans (not_lt.mp ht))
        simp only [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h₀),
          indicator_of_notMem (show t ∉ Ioo (0:ℝ) T from fun h => ht h.2),
          Measure.real,he,ENNReal.toReal_zero]
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from h₀),
        indicator_of_notMem (show t ∉ Ioo (0:ℝ) T from fun h => h₀ h.1)]

theorem integral_min_reciprocal_log {m c T : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hT : 0 ≤ T) :
    (∫ t in Ioo (0:ℝ) T, min m (c/t)) ≤ 2*c*Real.log (1+m*T/c) := by
  let f (t : ℝ) := (2*c*m)/(c+m*t)
  have hden (t : ℝ) (ht : 0 ≤ t) : 0 < c+m*t :=
    add_pos_of_pos_of_nonneg hc (mul_nonneg hm.le ht)
  have hcont : ContinuousOn f (Icc (0:ℝ) T) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun t ht => (hden t ht.1).ne')
  have hInt := hcont.intervalIntegrable_of_Icc (μ := volume) hT
  have hPoint (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : min m (c/t) ≤ f t := by
    dsimp [f]
    rcases le_total (m*t) c with h | h
    · refine (min_le_left ..).trans ((le_div_iff₀ (hden t ht.1.le)).2 ?_)
      nlinarith only [mul_le_mul_of_nonneg_left h hm.le]
    · refine (min_le_right ..).trans ((le_div_iff₀ (hden t ht.1.le)).2 ?_)
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ ht.1).2
      nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
  have hIntegral : (∫ t in (0:ℝ)..T, f t) = 2*c*Real.log (1+m*T/c) := by
    let g (t : ℝ) := 2*c*Real.log (c+m*t)
    have hDeriv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) T) : HasDerivAt g (f t) t := by
      rw [uIcc_of_le hT] at ht
      have h₀ := ht.1
      have hLin : HasDerivAt (fun t : ℝ => c+m*t) m t := by
        simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul m).const_add c)
      have hLog := (Real.hasDerivAt_log (hden t h₀).ne').comp t hLin
      convert hLog.const_mul (2*c) using 1
      dsimp [f]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
    dsimp only [g]
    rw [mul_zero,add_zero,← mul_sub,← Real.log_div (hden T hT).ne' hc.ne']
    congr 2
    field_simp
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) T, f t :=
      setIntegral_mono_on (integrableOn_truncated_reciprocal m c T hm.le hc.le)
        (hInt.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hPoint
    _ = ∫ t in (0:ℝ)..T, f t := by
      rw [intervalIntegral.integral_of_le hT,integral_Ioc_eq_integral_Ioo]
    _ = _ := hIntegral

theorem clippedLayerBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ) {m M L T : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hI : Integrable f μ) (hPos : 0 ≤ᵐ[μ] f) (hBound : f ≤ᵐ[μ] fun _ => T)
    (hSuper : ∀ t ∈ Ioo (0:ℝ) T, μ.real {ω | t < f ω} ≤
      min m (512/M/t)+min m (1024*(L/M)*t^(-(3/2:ℝ)))) :
    (∫ ω, f ω ∂μ) ≤
      (1024/M)*Real.log (1+m*T*M/512) + 512*(L/M)^(2/3:ℝ)*m^(1/3:ℝ) := by
  let a := 512/M
  let b := 1024*(L/M)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hI1 := integrableOn_truncated_reciprocal m a T hm.le ha.le
  have hI2 := integrableOn_truncated_three_halves_local m b T hm.le hb
  have hSupInt : IntegrableOn (fun t : ℝ => μ.real {ω | t < f ω}) (Ioo 0 T) := by
    apply Integrable.of_bound (measurable_real_superlevels μ f).aestronglyMeasurable (μ.real univ)
    exact .of_forall fun t => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  have hNoise := integral_min_reciprocal_log hm ha hT
  have hShape :=
    setIntegral_mono_set (integral_truncated_three_halves m b hm hb).1
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        le_min hm.le (mul_nonneg hb (Real.rpow_nonneg (le_of_lt ht) _)))
      (show Ioo (0:ℝ) T ≤ᵐ[volume] Ioi 0 from .of_forall fun _ h => h.1)
  have hB : (∫ t in Ioi (0:ℝ), min m (b*t^(-(3/2:ℝ)))) ≤
       512*(L/M)^(2/3:ℝ)*m^(1/3:ℝ) := by
    have h := truncated_three_halves_512_bound m (1/M) L hm (one_div_pos.mpr hM) hL
    have he : 1024*(1/M)*L = b := by dsimp [b]; ring
    rwa [he,show (1/M)*L = L/M by ring] at h
  rw [integral_layercake_to μ f T hI hPos hBound]
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) T, (min m (a/t)+min m (b*t^(-(3/2:ℝ)))) :=
      setIntegral_mono_on hSupInt (hI1.add hI2) measurableSet_Ioo hSuper
    _ = _ + _ := integral_add hI1 hI2
    _ ≤ 2*a*Real.log (1+m*T/a)+512*(L/M)^(2/3:ℝ)*m^(1/3:ℝ) :=
      add_le_add hNoise (hShape.trans hB)
    _ = _ := by
      congr 1
      dsimp [a]
      have hLogArg : 1+m*T/(512/M) = 1+m*T*M/512 := by field_simp
      rw [hLogArg]
      ring

end
end SKSharp
