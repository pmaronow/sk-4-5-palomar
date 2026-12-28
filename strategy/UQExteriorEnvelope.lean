module
public import UQExteriorClock
public import EnergyRoughThermal

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def earlierSquareEnvelope (D : Trial) (v : ℝ) (z : Level) : ℝ :=
  if cdf D z ≤ v^2 then 69120/(clockMass D.N D.β D.ρ*v^3)
    else 4*physicalThermalSquare D z

theorem earlierSquareEnvelope_bound (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ q) (hqp : q ≤ p) {v : ℝ} (hv : 0 < v) (hv₁ : v < 1)
    (hQ : v ≤ (q:ℝ)) (hCDF : v ≤ cdf D ((q:ℝ)/2)) :
    (∫ w, (terminalIncrement D q p w)^2 ∂Path.branchLaw D z) ≤ earlierSquareEnvelope D v z := by
  unfold earlierSquareEnvelope
  split_ifs with h
  · have hzMid : z ≤ Energy.levelMidpoint q := by
      by_contra hn
      have hMid : (q:ℝ)/2 ≤ (z:ℝ) := (lt_of_not_ge hn).le
      have hSmall : v^2 < v := by nlinarith only [mul_pos hv (sub_pos.mpr hv₁)]
      exact (not_le_of_gt hSmall) ((hCDF.trans (Paper.parisiCDF_monotone _ hMid)).trans h)
    exact terminalIncrement_midpoint_clock D hN ht hzMid hqp hv hQ hCDF
  · exact terminalIncrement_earlier_thermal D hN ht hz hqp

theorem earlierSquareEnvelope_integral (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {v J : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1)
    (hJ : (∫ z in {z : Level | v^2 < cdf D z}, √(physicalThermalSquare D z) ∂freeMeasure D) ≤ J) :
    Integrable (fun z => √(earlierSquareEnvelope D v z)) (freeMeasure D) ∧
      (∫ z, √(earlierSquareEnvelope D v z) ∂freeMeasure D) ≤
        √(69120:ℝ)/√(clockMass D.N D.β D.ρ)+2*J := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let M := clockMass D.N D.β D.ρ
  let B := 69120/(M*v^3)
  let A := {z : Level | cdf D z ≤ v^2}
  let F := (A.indicator (fun _ => √B))
  let G := (Aᶜ.indicator (fun z => 2*√(physicalThermalSquare D z)))
  have hA : MeasurableSet A :=
    measurableSet_le ((Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe) measurable_const
  have hE : (fun z => √(earlierSquareEnvelope D v z)) = fun z => F z+G z := by
    funext z
    by_cases h : z ∈ A
    · have hz : cdf D z ≤ v^2 := h
      rw [earlierSquareEnvelope,ite_eq_left hz]
      simp only [F,G,indicator_of_mem h,indicator_of_notMem (show z ∉ Aᶜ from fun hw => hw h),add_zero]
      rfl
    · have hz : ¬cdf D z ≤ v^2 := h
      rw [earlierSquareEnvelope,ite_eq_right hz,Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),
        show √(4:ℝ) = 2 by norm_num]
      simp only [F,G,indicator_of_notMem h,indicator_of_mem (show z ∈ Aᶜ from h),zero_add]
  have hFi : Integrable F ν := (integrable_const _).indicator hA
  have hT : Integrable (fun z => √(physicalThermalSquare D z)) ν := by
    refine Integrable.of_bound (Energy.physicalThermalSquare_measurable D hN ht).sqrt.aestronglyMeasurable
      2 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),← show √(4:ℝ)=2 by norm_num]
    exact Real.sqrt_le_sqrt (Energy.physicalThermalSquare_mem D z).2
  have hGi : Integrable G ν := (hT.const_mul 2).indicator hA.compl
  rw [hE]
  refine ⟨hFi.add hGi,?_⟩
  rw [integral_add hFi hGi]
  have hM : 0 < M := Energy.clockMass_pos D ht
  have hMass : ν.real A ≤ v^2 := (Energy.freeRank_sublevel_mass D (v^2)).trans
    (max_le (sq_nonneg _) (sub_le_self _ D.floorRange.1.le))
  have hF : (∫ z, F z ∂ν) ≤ √(69120:ℝ)/√M := by
    calc
      _ = ν.real A*√B := by
        unfold F
        rw [integral_indicator hA,setIntegral_const,smul_eq_mul]
      _ ≤ v^2*√B := mul_le_mul_of_nonneg_right hMass (Real.sqrt_nonneg _)
      _ = √v*(√(69120:ℝ)/√M) := by
        unfold B
        rw [Real.sqrt_div (by norm_num),show v^3 = v*v^2 by ring,
          ← mul_assoc M v _,Real.sqrt_mul (mul_nonneg hM.le hv.le),Real.sqrt_mul hM.le,
          Real.sqrt_sq hv.le]
        have hV := Real.sqrt_pos.mpr hv
        have hMS := Real.sqrt_pos.mpr hM
        field_simp [hv.ne',hV.ne',hMS.ne']
        nlinarith only [Real.sq_sqrt hv.le]
      _ ≤ _ := mul_le_of_le_one_left (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_le_one.mpr hv₁)
  have hG : (∫ z, G z ∂ν) ≤ 2*J := by
    unfold G
    rw [integral_indicator hA.compl,integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have he : Aᶜ = {z : Level | v^2 < cdf D z} := by
      ext z
      change (¬ cdf D z ≤ v^2) ↔ v^2 < cdf D z
      exact not_le
    rw [he]
    exact hJ
  exact add_le_add hF hG

end
end SKSharp.UpperFlank
