module
public import HeatFarFubini
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Path CompactShape Spine

variable (D : Trial)

def rankBump (d : ℝ) (q : Level) : ℝ :=
  d⁻¹*Real.smoothTransition ((min (2*d) 1-cdf D q)/(min (2*d) 1-d))

def rankCharge (d : ℝ) (q : Level) : ℝ := 1+rankBump D d q

def rankFourthIntegral (c : Level → ℝ) : ℝ :=
  ∫ q, (c q)⁻¹*fourthReplica D q ∂freeMeasure D

theorem rankBump_nonneg {d : ℝ} (hd : 0<d) (q : Level) : 0 ≤ rankBump D d q :=
  mul_nonneg (inv_nonneg.mpr hd.le) (Real.smoothTransition.nonneg _)

theorem rankBump_le {d : ℝ} (hd : 0<d) (q : Level) : rankBump D d q≤ d⁻¹ :=
  (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (inv_nonneg.mpr hd.le)).trans_eq (mul_one _)

theorem rankBump_zero {d : ℝ} (hd : 0<d) (hd' : d≤1) {q : Level}
    (hq : min (2*d) 1≤ cdf D q) : rankBump D d q=0 := by
  have hLo : d≤ min (2*d) 1 := le_min (by linarith) hd'
  have h := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_nonneg.mpr hLo))
  unfold rankBump
  rw [h,mul_zero]

theorem rankBump_top {d : ℝ} (hd : 0<d) (hd' : d≤1) : rankBump D d 1=0 :=
  rankBump_zero D hd hd' ((min_le_right _ _).trans_eq (Paper.parisiCDF_eq_one_of_one_le _ (show 1≤(1:ℝ) by rfl)).symm)

theorem rankCharge_high {d : ℝ} (hd : 0<d) (hd' : d≤1) {q : Level} (hq : 2*d≤ cdf D q) :
    rankCharge D d q=1 := by
  unfold rankCharge
  rw [rankBump_zero D hd hd' ((min_le_left _ _).trans hq),add_zero]

theorem rankCharge_small {d : ℝ} (hd : 0<d) (hd' : d≤1) {q : Level} (hq : cdf D q≤ d) :
    d⁻¹≤ rankCharge D d q := by
  have h := rankBump_nonneg D hd q
  rcases lt_or_eq_of_le hd' with hlt|rfl
  · have hLo : d < min (2*d) 1 := lt_min (by linarith) hlt
    have hOne : 1≤(min (2*d) 1-cdf D q)/(min (2*d) 1-d) :=
      (le_div_iff₀ (sub_pos.mpr hLo)).mpr (by linarith only [hq])
    unfold rankCharge rankBump
    rw [Real.smoothTransition.one_of_one_le hOne,mul_one]
    linarith
  · unfold rankCharge
    simpa only [inv_one] using le_add_of_nonneg_right h

theorem rankBump_continuous {d : ℝ} (hc : Continuous (fun q : Level => cdf D q)) :
    Continuous (rankBump D d) :=
  (Real.smoothTransition.continuous.comp ((continuous_const.sub hc).div_const _)).const_mul _

theorem rankCharge_continuous {d : ℝ} (hc : Continuous (fun q : Level => cdf D q)) :
    Continuous (rankCharge D d) := continuous_const.add (rankBump_continuous D hc)

theorem cdf_sublevel_mass {a : ℝ} (ha : 0≤ a) :
    (freeMeasure D).real {q : Level | cdf D q<a}≤ a := by
  let Z := {q : Level | cdf D q<a}
  have hm : MeasurableSet Z := measurableSet_lt
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe) measurable_const
  have hs : D.s∈Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,by linarith [D.floorRange.2]⟩
  have hq := parisiFreeQuantile_measurable D.profile.val D.s
  change (freeMeasure D).real Z≤ a
  rw [measureReal_def,freeMeasure,← parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq hm,Measure.restrict_apply (hq hm)]
  apply ENNReal.toReal_le_of_le_ofReal ha
  rw [←sub_zero a,←Real.volume_Ioo]
  apply measure_mono
  rintro u ⟨hu,huFree⟩
  have hc := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs huFree
  change D.s+u≤ cdf D (freeQuantile D u) at hc
  change cdf D (freeQuantile D u)<a at hu
  exact ⟨huFree.1,by linarith only [hu,hc,D.floorRange.1]⟩

theorem rankBump_integral {d : ℝ} (hd : 0<d) (hd' : d≤1) (hc : Continuous (fun q : Level => cdf D q)) :
    Integrable (rankBump D d) (freeMeasure D) ∧ (∫ q,rankBump D d q ∂freeMeasure D)≤2 := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let Z := {q : Level | cdf D q<2*d}
  have hZ : MeasurableSet Z := measurableSet_lt hc.measurable measurable_const
  have hInt : Integrable (rankBump D d) ν :=
    Integrable.of_bound (rankBump_continuous D hc).aestronglyMeasurable d⁻¹ (.of_forall fun q => by
      rw [Real.norm_of_nonneg (rankBump_nonneg D hd q)]
      exact rankBump_le D hd q)
  refine ⟨hInt,?_⟩
  have h (q : Level) : rankBump D d q≤ Z.indicator (fun _ => d⁻¹) q := by
    by_cases hq : q∈Z
    · rw [Set.indicator_of_mem hq]
      exact rankBump_le D hd q
    · rw [Set.indicator_of_notMem hq,rankBump_zero D hd hd' ((min_le_left _ _).trans (le_of_not_gt hq))]
  refine (integral_mono hInt ((integrable_const d⁻¹).indicator hZ) h).trans ?_
  rw [integral_indicator hZ,setIntegral_const,smul_eq_mul]
  have hMass := mul_le_mul_of_nonneg_right (cdf_sublevel_mass D (show 0≤2*d by positivity)) (inv_nonneg.mpr hd.le)
  refine hMass.trans_eq ?_
  field_simp [hd.ne']

theorem rankFourthIntegrable (hρ : 0<D.ρ) {c : Level → ℝ} (hc : Measurable c) (h₀ : ∀ q,1≤ c q) :
    Integrable (fun q => (c q)⁻¹*fourthReplica D q) (freeMeasure D) := by
  refine (centered_replicaMoment_integrable D hρ 4).bdd_mul (c := (1:ℝ)) hc.inv.aestronglyMeasurable ?_
  exact .of_forall fun q => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (h₀ q)))]
    exact inv_le_one_of_one_le₀ (h₀ q)

end
end SKSharp.Heat.Sites
