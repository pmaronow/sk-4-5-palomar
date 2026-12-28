module
public import EnergyThermalRank
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

theorem freeCDF_inv_integral (D : Trial) :
    Integrable (fun q : Level => (cdf D q)⁻¹) (freeMeasure D) ∧
      (∫ q, (cdf D q)⁻¹ ∂freeMeasure D) ≤ -Real.log D.s := by
  let ν := freeMeasure D
  let η := freeRanks D.s
  let Q := freeQuantile D
  have hs := D.floorRange.1
  have hs₁ : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hQ : Measurable Q := parisiFreeQuantile_measurable _ _
  have hmap : η.map Q = ν := parisiFreeQuantile_printed_open_map _ _
  have hc : Measurable (fun q : Level => (cdf D q)⁻¹) :=
    ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe).inv
  have hpos (q : Level) : 0 < cdf D q := hs.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  have hi : Integrable (fun q : Level => (cdf D q)⁻¹) ν := by
    have : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
    refine Integrable.of_bound hc.aestronglyMeasurable D.s⁻¹ (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos q).le)]
    exact inv_anti₀ hs (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  refine ⟨hi, ?_⟩
  have hg : ContinuousOn (fun w : ℝ => (w+D.s)⁻¹) (Icc 0 (1-D.s)) :=
    (continuous_id.add continuous_const).continuousOn.inv₀ fun w hw => (add_pos_of_nonneg_of_pos hw.1 hs).ne'
  have hgi : Integrable (fun w : ℝ => (w+D.s)⁻¹) η := hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlower : ∀ᵐ w ∂η, (cdf D (Q w))⁻¹ ≤ (w+D.s)⁻¹ := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))] with w hw
    apply inv_anti₀ (add_pos hw.1 hs)
    rw [add_comm w D.s]
    exact parisiFreeQuantile_printed_cumulative D.profile.val D.s ⟨hs.le,hs₁⟩ hw
  change (∫ q, (cdf D q)⁻¹ ∂ν) ≤ -Real.log D.s
  rw [← hmap,integral_map hQ.aemeasurable hc.aestronglyMeasurable]
  have hiQ := hi
  rw [← hmap] at hiQ
  calc
    _ ≤ ∫ w, (w+D.s)⁻¹ ∂η := integral_mono_ae (hiQ.comp_measurable hQ) hgi hlower
    _ = ∫ w in (0:ℝ)..(1-D.s), (w+D.s)⁻¹ := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs₁),integral_Ioc_eq_integral_Ioo]
      rfl
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right,zero_add,sub_add_cancel,
        integral_inv_of_pos hs zero_lt_one,one_div,Real.log_inv]

theorem sqrtThermal_rough {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧
    ∀ D : Trial, D.β = β → MomentTrial D → ∀ ν : Measure Level, ν ≤ freeMeasure D →
    (∫ q, Real.sqrt (physicalThermalSquare D q) ∂ν) ≤
      C*logSize D.N*(-Real.log D.s)/Real.sqrt (clockMass D.N D.β D.ρ) := by
  obtain ⟨B,hB,hBnd⟩ := native.thermal.2 β hβ
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hB,?_⟩
  intro D hD hT ν hν
  have hTrial := hT
  obtain ⟨hN,_,hρ,_⟩ := hT
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let A := Real.sqrt B*L/Real.sqrt M
  have hM : 0 < M := clockMass_pos D hρ
  have hL : 0 ≤ L := by
    unfold L logSize
    linarith only [Real.log_nonneg (show (1:ℝ) ≤ 2+(D.N:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) D.N])]
  have hA : 0 ≤ A := by unfold A; positivity
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hi : Integrable (fun q => Real.sqrt (physicalThermalSquare D q)) (freeMeasure D) :=
    integrable_sqrt (physicalThermalSquare_integrable D hN hρ _)
      (.of_forall fun q => (physicalThermalSquare_mem D q).1)
  have hPoint : ∀ᵐ q : Level ∂freeMeasure D, Real.sqrt (physicalThermalSquare D q) ≤ A*(cdf D q)⁻¹ := by
    filter_upwards [Measure.support_mem_ae (μ:=freeMeasure D)] with q hq
    have hc : 0 < cdf D q := D.floorRange.1.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)
    have hf : physicalThermalSquare D q ≤ B*L^2/(M*cdf D q^2) :=
      (le_add_of_nonneg_left (Thermal.native_longitudinal_nonneg D q)).trans ((hBnd D hD hTrial).1 q hq)
    refine (Real.sqrt_le_sqrt hf).trans_eq ?_
    rw [Real.sqrt_div (mul_nonneg hB.le (sq_nonneg _)),Real.sqrt_mul hB.le,Real.sqrt_sq hL,
      Real.sqrt_mul hM.le,Real.sqrt_sq hc.le]
    unfold A
    ring
  obtain ⟨hI,hLog⟩ := freeCDF_inv_integral D
  calc
    _ ≤ ∫ q, Real.sqrt (physicalThermalSquare D q) ∂freeMeasure D :=
      integral_mono_measure hν (.of_forall fun _ => Real.sqrt_nonneg _) hi
    _ ≤ ∫ q, A*(cdf D q)⁻¹ ∂freeMeasure D := integral_mono_ae hi (hI.const_mul A) hPoint
    _ ≤ A*(-Real.log D.s) := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hLog hA
    _ = _ := by unfold A M L; ring

end
end SKSharp.Energy
