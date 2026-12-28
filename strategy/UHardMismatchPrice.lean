module
public import UClockMismatch
public import UNativeHard

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

theorem nearClockMismatch_hard_price {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (hρ : hardStart D.N ≤ D.ρ)
    (hAll : (∫ q, (expectedSelfOverlap D q-(q:ℝ))^2 ∂freeMeasure D) ≤ hardRadius D.N D.ρ^2) :
    ∀ η : Measure Level, η ≤ freeMeasure D →
      Integrable (nearClockMismatch D) η ∧ Integrable (fun q => nearClockMismatch D q^2) η ∧
      (∫ q, |nearClockMismatch D q| ∂η) ≤ 4*(radius D.N)^3 ∧
      (∫ q, nearClockMismatch D q^2 ∂η) ≤ 16*(radius D.N)^6 := by
  let r := radius D.N
  let E := nearClockMismatch D
  have hr := radius_pos D.positiveSize
  have hP := clock.1.1
  let A := D.ρ/hardStart D.N
  have hA : 0 < A := div_pos hP (sq_pos_of_pos hr)
  have hRel : r^2*A = D.ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hI := (physicalTraceDecompositionV3 D hP).mismatchIntegrable
  have hInt : Integrable (fun q => E q^2) (freeMeasure D) := by
    let c := fieldSpeed D.β D.ρ/scalarSpeed D
    have h : (fun q => E q^2) = fun q => c^2*(expectedSelfOverlap D q-(q:ℝ))^2 := by
      funext q
      exact mul_pow _ _ _
    rw [h]
    exact hI.const_mul _
  have hV : (∫ q, E q^2 ∂freeMeasure D) ≤ 16*r^6 := by
    have hB : Integrable (fun q => (2*D.ρ)^2*(expectedSelfOverlap D q-(q:ℝ))^2) (freeMeasure D) :=
      hI.const_mul _
    have hPoint (q : Level) : E q^2 ≤ (2*D.ρ)^2*(expectedSelfOverlap D q-(q:ℝ))^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (nearClockMismatch_abs_le hN clock q) 2
      simpa only [mul_pow,sq_abs] using h
    obtain ⟨hb,hBound⟩ := nativeHardRadius_bound D hρ
    calc
      _ ≤ ∫ q, (2*D.ρ)^2*(expectedSelfOverlap D q-(q:ℝ))^2 ∂freeMeasure D :=
        integral_mono hInt hB hPoint
      _ ≤ (2*D.ρ)^2*hardRadius D.N D.ρ^2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hAll (sq_nonneg _)
      _ ≤ (2*D.ρ)^2*(2*r/A)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hBound 2) (sq_nonneg _)
      _ = _ := by rw [← hRel]; field_simp; ring
  have hTot : freeMeasure D univ ≤ 1 := by
    rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
  intro η hη
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  have hMass : η.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((hη univ).trans hTot)
  have hIη := hInt.mono_measure hη
  have h₂ : (∫ q, E q^2 ∂η) ≤ 16*r^6 :=
    (integral_mono_measure hη (.of_forall fun _ => sq_nonneg _) hInt).trans hV
  have hm := (nearClockMismatch_measurable D).abs.aestronglyMeasurable (μ := η)
  have hMem : MemLp (fun q => |E q|) 2 η := (memLp_two_iff_integrable_sq hm).2 (by simpa only [sq_abs] using hIη)
  have hI₁ : Integrable E η := integrable_norm_iff (nearClockMismatch_measurable D).aestronglyMeasurable |>.1
    (by simpa only [Real.norm_eq_abs] using hMem.integrable (by norm_num))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := η) Real.HolderConjugate.two_two
    (f := fun q => |E q|) (g := fun _ => (1:ℝ)) (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ => zero_le_one) (by simpa only [ENNReal.ofReal_ofNat] using hMem) (memLp_const _)
  simp only [mul_one,Real.rpow_two,sq_abs,one_pow,integral_const,smul_eq_mul,← Real.sqrt_eq_rpow] at hH
  have hRoot : Real.sqrt (∫ q, E q^2 ∂η) ≤ 4*r^3 := by
    refine (Real.sqrt_le_sqrt h₂).trans_eq ?_
    rw [show 16*r^6 = (4*r^3)^2 by ring,Real.sqrt_sq (by positivity)]
  have hRoot₂ := (Real.sqrt_le_sqrt hMass).trans_eq Real.sqrt_one
  refine ⟨hI₁,hIη,hH.trans ?_,h₂⟩
  exact (mul_le_mul hRoot hRoot₂ (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

end
end SKSharp
