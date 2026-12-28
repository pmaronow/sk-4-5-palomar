module
public import EnergyTailLayer
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def LinearTailMass (μ : Measure Ω) (d : Ω → ℝ) (η K : ℝ) : Prop :=
  ∀ r : ℝ, η ≤ r → μ.real {ω | η≤d ω ∧ d ω≤r} ≤ K*r

omit [IsFiniteMeasure μ] in
theorem LinearTailMass.bound (d : Ω → ℝ) {η K : ℝ} (hK : 0 ≤ K) (h : LinearTailMass μ d η K)
    {r : ℝ} (hr : 0 ≤ r) : μ.real {ω | η≤d ω ∧ d ω≤r} ≤ K*r := by
  by_cases he : η≤r
  · exact h r he
  · have hE : {ω | η≤d ω ∧ d ω≤r} = (∅ : Set Ω) := eq_empty_iff_forall_notMem.mpr fun _ hw => he (hw.1.trans hw.2)
    rw [hE,measureReal_empty]
    exact mul_nonneg hK hr

theorem inverseHalfNear_integral_le (d : Ω → ℝ) (hd : Measurable d) {η v K : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hK : 0 ≤ K) (hMass : LinearTailMass μ d η K) :
    (∫ ω, inverseHalfNear d η v ω ∂μ) ≤ 2*K*Real.sqrt v := by
  let s := 1/Real.sqrt v
  have hV : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hs : 0 < s := one_div_pos.mpr hV
  let F := inverseHalfNear d η v
  have hF := inverseHalfNear_integrable (μ:=μ) d hd (v:=v) hη
  let H := fun t : ℝ => K*t^(-2:ℝ)
  have hI : IntegrableOn H (Ioi s) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hs).const_mul K
  have hG (t : ℝ) : 0 < t → μ.real {ω | t < F ω} ≤ K*v := by
    intro ht
    have hS : {ω | t < F ω} ⊆ {ω | η≤d ω ∧ d ω≤v} := by
      intro ω hw
      change t < inverseHalfNear d η v ω at hw
      unfold inverseHalfNear at hw
      split_ifs at hw with hn
      · exact hn
      · exact False.elim ((not_lt_of_ge ht.le) hw)
    exact (measureReal_mono hS).trans (hMass.bound d hK hv.le)
  have hH (t : ℝ) (ht : 0 < t) : μ.real {ω | t < F ω} ≤ H t := by
    have hS : {ω | t < F ω} ⊆ {ω | η≤d ω ∧ d ω≤t^(-2:ℝ)} := by
      intro ω hw
      change t < inverseHalfNear d η v ω at hw
      unfold inverseHalfNear at hw
      split_ifs at hw with hn
      · have ha := lt_inverseRpow_imp_le (hη.trans_le hn.1) ht (by norm_num : 0 < (1/2:ℝ)) hw
        exact ⟨hn.1,by norm_num at ha ⊢; exact ha⟩
      · exact False.elim ((not_lt_of_ge ht.le) hw)
    exact (measureReal_mono hS).trans (hMass.bound d hK (Real.rpow_nonneg ht.le _))
  have h := integral_le_from_tail_split F hF (inverseHalfNear_nonneg d hη) hs (fun _ => K*v) H
    (integrable_const _) hI (fun _ _ => mul_nonneg hK hv.le)
    (fun t ht => mul_nonneg hK (Real.rpow_nonneg (hs.trans ht).le _))
    (fun t ht => hG t ht.1) (fun t ht => hH t (hs.trans ht))
  have eH : (∫ t in Ioi s,H t) = K/s := by
    unfold H
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hs]
    rw [show (-2:ℝ)+1=(-1:ℝ) by norm_num,Real.rpow_neg_one]
    ring
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.le,sub_zero,smul_eq_mul,eH] at h
  have he : s*(K*v) = K*Real.sqrt v := by
    unfold s
    field_simp [hV.ne']
    rw [Real.sq_sqrt hv.le]
    ring
  have he' : K/s = K*Real.sqrt v := by simp [s,div_eq_mul_inv]
  exact h.trans_eq (by rw [he,he']; ring)

theorem inverseThreeHalvesFar_integral_le (d : Ω → ℝ) (hd : Measurable d) {η v K : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hK : 0 ≤ K) (hMass : LinearTailMass μ d η K) :
    (∫ ω, inverseThreeHalvesFar d η v ω ∂μ) ≤ 3*K/Real.sqrt v := by
  let s := v^(-(3/2:ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hv _
  let F := inverseThreeHalvesFar d η v
  let G := fun t : ℝ => K*t^(-(2/3:ℝ))
  have hF := inverseThreeHalvesFar_integrable (μ:=μ) d hd (v:=v) hη
  have hG : IntegrableOn G (Ioc (0:ℝ) s) := by
    exact ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=s)
      (by norm_num : (-1:ℝ) < -(2/3:ℝ))).const_mul K).1
  have hG' (t : ℝ) (ht : 0 < t) : μ.real {ω | t < F ω} ≤ G t := by
    have hS : {ω | t < F ω} ⊆ {ω | η≤d ω ∧ d ω≤t^(-(2/3:ℝ))} := by
      intro ω hw
      change t < inverseThreeHalvesFar d η v ω at hw
      unfold inverseThreeHalvesFar at hw
      split_ifs at hw with hn
      · have ha := lt_inverseRpow_imp_le (hη.trans_le hn.1) ht (by norm_num : 0 < (3/2:ℝ)) hw
        exact ⟨hn.1,by norm_num at ha ⊢; exact ha⟩
      · exact False.elim ((not_lt_of_ge ht.le) hw)
    exact (measureReal_mono hS).trans (hMass.bound d hK (Real.rpow_nonneg ht.le _))
  have hH (t : ℝ) (ht : t ∈ Ioi s) : μ.real {ω | t < F ω} ≤ 0 := by
    have hn (ω : Ω) : F ω ≤ s := by
      unfold F inverseThreeHalvesFar
      split_ifs with hw
      · exact Real.rpow_le_rpow_of_nonpos hv hw.2 (by norm_num)
      · exact hs.le
    have he : {ω | t < F ω} = (∅ : Set Ω) := eq_empty_iff_forall_notMem.mpr fun ω h =>
      (not_lt_of_ge ((hn ω).trans ht.le)) h
    rw [he,measureReal_empty]
  have h := integral_le_from_tail_split F hF (inverseThreeHalvesFar_nonneg d hη) hs G (fun _ => 0)
    hG (integrable_zero _ _ _) (fun t ht => mul_nonneg hK (Real.rpow_nonneg ht.1.le _)) (fun _ _ => le_rfl)
    (fun t ht => hG' t ht.1) hH
  rw [integral_zero,add_zero,← intervalIntegral.integral_of_le hs.le] at h
  unfold G at h
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num)),
    show (-(2/3:ℝ))+1=(1/3:ℝ) by norm_num,Real.zero_rpow (by norm_num),sub_zero] at h
  have he : s^(1/3:ℝ) = (Real.sqrt v)⁻¹ := by
    unfold s
    rw [← Real.rpow_mul hv.le,show (-(3/2:ℝ))*(1/3:ℝ)=-(1/2:ℝ) by norm_num,
      Real.rpow_neg hv.le,Real.sqrt_eq_rpow]
  rw [he] at h
  exact h.trans_eq (by ring)

end
end SKSharp.Energy
