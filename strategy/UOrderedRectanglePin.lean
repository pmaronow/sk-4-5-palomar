module
public import UOrderedPin

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb (cs_bound)
open SKUpper.MeanBinTailsDeps (measurable_restrictedQuantile)

theorem dyadicSlice_real_univ (η : Measure Level) [IsFiniteMeasure η] {j : ℕ} (hj : 1 ≤ j) :
    (SKPortable.dyadicSlice η j).real univ = SKPortable.sliceMass (η.real univ) j := by
  have hq : Measurable (SKPortable.restrictedQuantile η) := measurable_restrictedQuantile η
  have hB := (slice_bounds (show 0 ≤ η.real univ from measureReal_nonneg) hj).2.1
  unfold SKPortable.dyadicSlice SKPortable.rankSlice
  rw [map_measureReal_apply hq MeasurableSet.univ,preimage_univ,measureReal_restrict_apply_univ,
    measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hB)]
  ring

theorem plantedOrdered_integrable (D : Trial) {w : Level → ℝ} {W : ℝ} (hw : Measurable w)
    (hW : 0 ≤ W) (hB : ∀ q, |w q| ≤ W) (π : Measure (Level×Level)) [IsFiniteMeasure π] :
    Integrable (plantedOrderedCovariance D w) π := by
  let _ := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hY : Measurable (Function.uncurry (rawPlanted D)) := rawPlanted_joint D
  have hCov : Measurable (fun p : Level×Level => pairedCovariance (physicalLaw D) (rawPlanted D) (rawPlanted D) p.1 p.2) :=
    pairedCovariance_measurable (physicalLaw D) hY hY
  have hF : Measurable (plantedOrderedCovariance D w) := (hw.comp measurable_fst).mul hCov
  refine Integrable.of_bound hF.aestronglyMeasurable (16*W) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,plantedOrderedCovariance,abs_mul,mul_comm 16 W]
  apply mul_le_mul (hB z.1) _ (abs_nonneg _) hW
  unfold pairedCovariance
  apply SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le
  intro ω
  rw [abs_mul]
  calc
    _ ≤ (4:ℝ)*4 := mul_le_mul (rawPlanted_bound D z.1 ω) (rawPlanted_bound D z.2 ω) (abs_nonneg _) (by norm_num)
    _ = 16 := by norm_num

set_option maxHeartbeats 1250000 in
theorem planted_ordered_rectangle_price (D : Trial) (hD : MomentTrial D) {v W : ℝ}
    (hv : 0 < v) (hW : 0 ≤ W) {w : Level → ℝ} (hw : Measurable w) (hB : ∀ q, |w q| ≤ W)
    (η : Measure Level) (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {j : ℕ} (hj : 1 ≤ j) :
    |∫ z, plantedOrderedCovariance D w z ∂SKPortable.rectangleLaw η j| ≤
      32*W/(clockMass D.N D.β D.ρ*v) := by
  let P := physicalLaw D
  let M := clockMass D.N D.β D.ρ*v
  let _ : IsProbabilityMeasure P := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  have hM : 0 < M := mul_pos (Energy.clockMass_pos D hD.2.2.1) hv
  by_cases h0 : η = 0
  · subst η
    rw [rectangleLaw_of_zero]
    exact by simp only [integral_zero_measure,abs_zero]; positivity
  let a := SKPortable.dyadicSlice η (j+1)
  let b := SKPortable.dyadicSlice η j
  let m := SKPortable.sliceMass (η.real univ) (j+1)
  have ha : a ≤ η := dyadicSlice_le (η:=η) (by omega : 1 ≤ j+1)
  have hb : b ≤ η := dyadicSlice_le hj
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le η ha
  let _ : IsFiniteMeasure b := isFiniteMeasure_of_le η hb
  have hAR : a.real univ = m := dyadicSlice_real_univ η (by omega : 1 ≤ j+1)
  have hBR : b.real univ = 2*m := by
    unfold b m
    rw [dyadicSlice_real_univ η hj]
    unfold SKPortable.sliceMass
    rw [pow_succ]
    field_simp
  have hMass : 0 < η.real univ := ENNReal.toReal_pos (fun h => h0 (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hm : 0 < m := div_pos hMass (by positivity)
  let A (ω : Sample D) := ∫ q,w q*rawPlanted D q ω ∂a
  let B (ω : Sample D) := ∫ q,rawPlanted D q ω ∂b
  let F := plantedOrderedCovariance D w
  have hA : (∫ ω,A ω^2 ∂P) ≤ (16/M)*(W^2*m) := by
    exact (planted_submeasure_pin D hD hv hW (ha.trans hη) (hS.filter_mono (ae_mono ha)) hw hB).trans_eq
      (by rw [hAR])
  have hB₀ : (∫ ω,B ω^2 ∂P) ≤ (16/M)*(2*m) := by
    have hp := planted_submeasure_pin D hD hv (zero_le_one' ℝ) (hb.trans hη)
      (hS.filter_mono (ae_mono hb)) measurable_const (by intro; norm_num : ∀ _ : Level, |(1:ℝ)| ≤ 1)
    simpa only [one_mul,one_pow,hBR,B] using hp
  have hAL : MemLp A 2 P := (planted_weightedAverage_bdd D a hw hW hB).mono_exponent le_top
  have hBL : MemLp B 2 P := by
    simpa only [one_mul,B] using (planted_weightedAverage_bdd D b measurable_const (zero_le_one' ℝ)
      (by intro; norm_num : ∀ _ : Level, |(1:ℝ)| ≤ 1)).mono_exponent (show (2:ℝ≥0∞) ≤ ⊤ from le_top)
  have hC : |∫ z,F z ∂a.prod b| ≤ (32*W/M)*m := by
    rw [show (∫ z,F z ∂a.prod b) = ∫ ω,A ω*B ω ∂P from planted_covariance_product D a b hw hW hB]
    refine (cs_bound P A B hAL hBL).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB₀) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ (16:ℝ)/M),Real.sqrt_mul (by positivity : 0 ≤ (16:ℝ)/M),
      Real.sqrt_mul (sq_nonneg W),Real.sqrt_sq hW,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hP₀ : Real.sqrt (16/M)*Real.sqrt (16/M) = 16/M := Real.mul_self_sqrt (by positivity)
    have hP₁ : Real.sqrt m*Real.sqrt m = m := Real.mul_self_sqrt hm.le
    calc
      _ = (Real.sqrt (16/M)*Real.sqrt (16/M))*(Real.sqrt m*Real.sqrt m)*W*Real.sqrt 2 := by ring
      _ = ((16/M)*m*W)*Real.sqrt 2 := by rw [hP₀,hP₁]
      _ ≤ ((16/M)*m*W)*2 := mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_left (by norm_num : (0:ℝ)≤2)).mpr (by norm_num)) (by positivity)
      _ = _ := by ring
  change |∫ z,F z ∂((ENNReal.ofReal m)⁻¹ • a.prod b)| ≤ 32*W/M
  rw [integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hm.le,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hm.le)]
  exact (mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hm.le)).trans_eq (by field_simp)

end
end SKSharp.UpperFlank
