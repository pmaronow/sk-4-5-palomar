module
public import FlankWeak

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem integral_le_from_tail_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (F : Ω → ℝ) (hF : Integrable F μ) (hFn : ∀ ω, 0 ≤ F ω)
    {s : ℝ} (hs : 0 < s) (G H : ℝ → ℝ)
    (hG : IntegrableOn G (Ioc (0:ℝ) s)) (hH : IntegrableOn H (Ioi s))
    (hGn : ∀ t ∈ Ioc (0:ℝ) s, 0 ≤ G t) (hHn : ∀ t ∈ Ioi s, 0 ≤ H t)
    (h₁ : ∀ t ∈ Ioc (0:ℝ) s, μ.real {ω | t < F ω} ≤ G t)
    (h₂ : ∀ t ∈ Ioi s, μ.real {ω | t < F ω} ≤ H t) :
    (∫ ω, F ω ∂μ) ≤ (∫ t in Ioc (0:ℝ) s,G t) + ∫ t in Ioi s,H t := by
  let g := fun t => μ.real {ω | t < F ω}
  rw [hF.integral_eq_integral_meas_lt (.of_forall hFn)]
  change (∫ t in Ioi (0:ℝ),g t) ≤ _
  by_cases hi : IntegrableOn g (Ioi (0:ℝ))
  · rw [← intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi hs.le)),
      intervalIntegral.integral_of_le hs.le]
    have hL := integral_mono_ae (hi.mono_set Ioc_subset_Ioi_self) hG
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => h₁ t ht)
    have hR := integral_mono_ae (hi.mono_set (Ioi_subset_Ioi hs.le)) hH
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h₂ t ht)
    exact add_le_add hL hR
  · rw [integral_undef hi]
    exact add_nonneg (setIntegral_nonneg measurableSet_Ioc hGn) (setIntegral_nonneg measurableSet_Ioi hHn)

theorem lt_inverseRpow_imp_le {h t p : ℝ} (hh : 0 < h) (ht : 0 < t) (hp : 0 < p)
    (hle : t < h^(-p)) : h ≤ t^(-(1/p)) := by
  have hq : 0 < 1/p := one_div_pos.mpr hp
  have h := Real.rpow_lt_rpow ht.le hle hq
  rw [← Real.rpow_mul hh.le,show -p*(1/p)=(-1:ℝ) by field_simp,Real.rpow_neg_one,← one_div] at h
  have h' := (lt_div_iff₀ hh).mp h
  rw [Real.rpow_neg ht.le,← one_div]
  exact ((lt_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by rwa [mul_comm])).le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def inverseHalfNear (d : Ω → ℝ) (η v : ℝ) (ω : Ω) : ℝ :=
  if η≤d ω ∧ d ω≤v then (d ω)^(-(1/2:ℝ)) else 0

def inverseThreeHalvesFar (d : Ω → ℝ) (η v : ℝ) (ω : Ω) : ℝ :=
  if η≤d ω ∧ v≤d ω then (d ω)^(-(3/2:ℝ)) else 0

omit [MeasurableSpace Ω] in
theorem inverseHalfNear_nonneg (d : Ω → ℝ) {η v : ℝ} (hη : 0 < η) (ω : Ω) :
    0 ≤ inverseHalfNear d η v ω := by
  unfold inverseHalfNear
  split_ifs with h
  · exact Real.rpow_nonneg (hη.le.trans h.1) _
  · exact le_rfl

omit [MeasurableSpace Ω] in
theorem inverseThreeHalvesFar_nonneg (d : Ω → ℝ) {η v : ℝ} (hη : 0 < η) (ω : Ω) :
    0 ≤ inverseThreeHalvesFar d η v ω := by
  unfold inverseThreeHalvesFar
  split_ifs with h
  · exact Real.rpow_nonneg (hη.le.trans h.1) _
  · exact le_rfl

theorem inverseHalfNear_integrable (d : Ω → ℝ) (hd : Measurable d) {η v : ℝ} (hη : 0 < η) :
    Integrable (inverseHalfNear d η v) μ := by
  have hM : Measurable (inverseHalfNear d η v) := Measurable.ite
    ((measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const))
      (hd.pow_const _) measurable_const
  refine Integrable.of_bound hM.aestronglyMeasurable (η^(-(1/2:ℝ))) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (inverseHalfNear_nonneg d hη ω)]
  unfold inverseHalfNear
  split_ifs with h
  · exact Real.rpow_le_rpow_of_nonpos hη h.1 (by norm_num)
  · positivity

theorem inverseThreeHalvesFar_integrable (d : Ω → ℝ) (hd : Measurable d) {η v : ℝ} (hη : 0 < η) :
    Integrable (inverseThreeHalvesFar d η v) μ := by
  have hM : Measurable (inverseThreeHalvesFar d η v) := Measurable.ite
    ((measurableSet_le measurable_const hd).inter (measurableSet_le measurable_const hd))
      (hd.pow_const _) measurable_const
  refine Integrable.of_bound hM.aestronglyMeasurable (η^(-(3/2:ℝ))) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (inverseThreeHalvesFar_nonneg d hη ω)]
  unfold inverseThreeHalvesFar
  split_ifs with h
  · exact Real.rpow_le_rpow_of_nonpos hη h.1 (by norm_num)
  · positivity

end
end SKSharp.Energy
