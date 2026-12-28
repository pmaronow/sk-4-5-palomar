module
public import SX.EarlyLong.Statements.Cubic
public import SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.EL
open scoped Classical

open private SKUpper.measurable_momentPower SKUpper.momentPower_bounds
  SKUpper.integrable_momentPower from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

private theorem cubicLow_varianceMap_le_four (s : SKSharp.EL.Site) (z : Level) :
    (varianceMap s.D z : ℝ) ≤ 4 * (z : ℝ) := by
  obtain ⟨_, _, _, _, _, hzero, _, hsec, _, _, _, _⟩ := s.clock
  by_cases hz : z = 0
  · subst z
    simp [hzero]
  · have hzpos : (0 : Level) < z := lt_of_le_of_ne z.property.1 (Ne.symm hz)
    have h := (hsec 0 z hzpos).2
    simpa [hzero] using h

private theorem cubicLow_cdf_measurable (s : SKSharp.EL.Site) :
    Measurable (fun z : Level => cdf s.D z) :=
  (Paper.parisiCDF_monotone s.D.profile.val).measurable.comp measurable_subtype_coe

private theorem cubicLow_varianceMap_measurable (s : SKSharp.EL.Site) :
    Measurable (fun z : Level => varianceMap s.D z) := by
  obtain ⟨e, he⟩ := s.clock.2.2.2.1
  have hfun : (fun z : Level => varianceMap s.D z) = fun z => e z :=
    funext fun z => (he z).symm
  rw [hfun]
  exact e.continuous.measurable

private theorem cubicLow_single_nonneg (s : SKSharp.EL.Site) (v : ℝ) (z : Level) :
    0 ≤ SKSharp.EL.cubeSingle s v z := by
  have hcube : 0 ≤ SKSharp.EL.cubeThird s z := by
    unfold SKSharp.EL.cubeThird
    exact (momentPower_bounds s.D z .overlap 3).1
  unfold SKSharp.EL.cubeSingle
  split_ifs
  · exact hcube
  · exact mul_nonneg
      (add_nonneg (Paper.parisiCDF_nonneg s.D.profile.val z)
        (show 0 ≤ (varianceMap s.D z : ℝ) from (varianceMap s.D z).property.1)) hcube

private theorem cubicLow_single_le_sixteen (s : SKSharp.EL.Site) (v : ℝ) (z : Level) :
    SKSharp.EL.cubeSingle s v z ≤ 16 := by
  have hcube0 : 0 ≤ SKSharp.EL.cubeThird s z := by
    unfold SKSharp.EL.cubeThird
    exact (momentPower_bounds s.D z .overlap 3).1
  have hcube8 : SKSharp.EL.cubeThird s z ≤ 8 := by
    unfold SKSharp.EL.cubeThird
    calc
      momentPower s.D z .overlap 3 ≤ (2 : ℝ) ^ 3 :=
        (momentPower_bounds s.D z .overlap 3).2
      _ = 8 := by norm_num
  have hgain : SKSharp.EL.cubeGain s z ≤ 2 := by
    unfold SKSharp.EL.cubeGain
    calc
      cdf s.D z + (varianceMap s.D z : ℝ) ≤ 1 + 1 :=
        add_le_add (Paper.parisiCDF_le_one s.D.profile.val z)
          (varianceMap s.D z).property.2
      _ = 2 := by norm_num
  unfold SKSharp.EL.cubeSingle
  split_ifs
  · linarith
  · calc
      _ ≤ 2 * SKSharp.EL.cubeThird s z :=
        mul_le_mul_of_nonneg_right hgain hcube0
      _ ≤ 2 * 8 := mul_le_mul_of_nonneg_left hcube8 (by norm_num)
      _ = 16 := by norm_num

private theorem cubicLow_single_measurable (s : SKSharp.EL.Site) (v : ℝ) :
    Measurable (fun z : Level => SKSharp.EL.cubeSingle s v z) := by
  have hm : Measurable (fun z : Level => SKSharp.EL.cubeThird s z) := by
    unfold SKSharp.EL.cubeThird
    exact measurable_momentPower s.D .overlap 3
  have hcdf := cubicLow_cdf_measurable s
  have hvm : Measurable (fun z : Level => (varianceMap s.D z : ℝ)) :=
    measurable_subtype_coe.comp (cubicLow_varianceMap_measurable s)
  have hgain : Measurable (fun z : Level => SKSharp.EL.cubeGain s z) := by
    exact hcdf.add hvm
  unfold SKSharp.EL.cubeSingle
  exact Measurable.ite (measurableSet_le measurable_const hcdf) hm (hgain.mul hm)

public theorem CubicLow : SKSharp.EL.CubicLowStatement := by
  intro β R far hβ hR x s v hwidth c hc htail
  let μ := freeMeasure s.D
  let _ : IsFiniteMeasure μ := freeMeasure_finite_reserve s.D
  let F := rate s c / s.M
  let A : Set Level := {z | v ≤ cdf s.D z}
  have hN : 0 < (s.D.N : ℝ) := Nat.cast_pos.mpr s.D.positiveSize
  have hM : 0 < s.M := by
    unfold SKSharp.EL.Site.M clockMass fieldSpeed
    exact mul_pos hN (mul_pos (sq_pos_of_pos s.D.positiveBeta) s.time.1)
  have hL : 1 ≤ s.L := by
    unfold SKSharp.EL.Site.L logSize
    have harg : (1 : ℝ) ≤ 2 + (s.D.N : ℝ) := by
      have hnat : (0 : ℝ) ≤ s.D.N := Nat.cast_nonneg _
      linarith
    exact le_add_of_nonneg_right (Real.log_nonneg harg)
  have hrate : 0 < rate s c := by
    unfold rate
    exact mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) c)
  have hF : 0 < F := div_pos hrate hM
  have hΔ0 : 0 ≤ x.Δ := by
    have hinv : 0 < (s.D.N : ℝ)⁻¹ := inv_pos.mpr hN
    exact hinv.le.trans x.cmp.2.1
  have hR0 : 0 ≤ R := by linarith
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (cubicLow_cdf_measurable s)
  have hcube0 (z : Level) : 0 ≤ cubeThird s z := by
    unfold cubeThird
    exact (momentPower_bounds s.D z .overlap 3).1
  have hcube8 (z : Level) : cubeThird s z ≤ 8 := by
    unfold cubeThird
    calc
      momentPower s.D z .overlap 3 ≤ (2 : ℝ) ^ 3 :=
        (momentPower_bounds s.D z .overlap 3).2
      _ = 8 := by norm_num
  have hcubeMeas : Measurable (cubeThird s) := by
    unfold cubeThird
    exact measurable_momentPower s.D .overlap 3
  have hcubeInt : Integrable (cubeThird s) μ := by
    unfold μ cubeThird
    exact integrable_momentPower s.D .overlap 3
  have hcdf0 (z : Level) : 0 ≤ cdf s.D z := Paper.parisiCDF_nonneg s.D.profile.val z
  have hcdf1 (z : Level) : cdf s.D z ≤ 1 := Paper.parisiCDF_le_one s.D.profile.val z
  have hvmMeas : Measurable (fun z : Level => (varianceMap s.D z : ℝ)) :=
    measurable_subtype_coe.comp (cubicLow_varianceMap_measurable s)
  have hvm0 (z : Level) : 0 ≤ (varianceMap s.D z : ℝ) :=
    (varianceMap s.D z).property.1
  have hsumBound (z : Level) :
      cdf s.D z + (varianceMap s.D z : ℝ) ≤
        (1 + 4 * R) * (cdf s.D z + x.Δ) := by
    have hq := (x.cmp.2.2 z).2
    have hphi : (varianceMap s.D z : ℝ) ≤ 4 * R * (cdf s.D z + x.Δ) := by
      calc
        (varianceMap s.D z : ℝ) ≤ 4 * (z : ℝ) := cubicLow_varianceMap_le_four s z
        _ ≤ 4 * (R * (cdf s.D z + x.Δ)) :=
          mul_le_mul_of_nonneg_left hq (by norm_num)
        _ = 4 * R * (cdf s.D z + x.Δ) := by ring
    calc
      _ ≤ cdf s.D z + 4 * R * (cdf s.D z + x.Δ) := add_le_add le_rfl hphi
      _ ≤ (1 + 4 * R) * (cdf s.D z + x.Δ) := by nlinarith [hΔ0]
  have htailF (t : ℝ) (ht : 0 < t) :
      (∫ z in {z | t ≤ cdf s.D z}, cubeThird s z ∂μ) ≤ F * (1 + x.Δ / t) := by
    have h := htail t ht
    change (∫ z in {z | t ≤ cdf s.D z}, cubeThird s z ∂freeMeasure s.D) ≤ _ at h
    calc
      _ ≤ rate s c * (1 + x.Δ / t) / s.M := h
      _ = F * (1 + x.Δ / t) := by dsimp [F]; ring
  have hv : 0 < v := by
    dsimp [v, bandValue]
    exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) s.D.floorRange.1
  have hHigh : (∫ z in A, cubeThird s z ∂μ) ≤ F * (1 + R) := by
    have h := htailF v hv
    have hwidth' : x.Δ / v ≤ R := hwidth
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hF.le)
  have hTaylor := taylor_weighted_cube_of_tail hcubeMeas hcubeInt hcube0 hF.le hΔ0 htailF
  have hLow :
      (∫ z, (cdf s.D z + x.Δ) * cubeThird s z ∂μ) ≤ 4 * F * (1 + R) := by
    calc
      _ ≤ 4 * F * (1 + x.Δ ^ 2 / s.D.s) := hTaylor
      _ ≤ 4 * F * (1 + R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [x.square]
  let w : Level → ℝ := fun z => (cdf s.D z + x.Δ) * cubeThird s z
  let g : Level → ℝ := A.indicator (cubeThird s)
  have hwMeas : Measurable w := by
    dsimp [w]
    exact (cubicLow_cdf_measurable s).add_const x.Δ |>.mul hcubeMeas
  have hw0 (z : Level) : 0 ≤ w z := by
    dsimp [w]
    exact mul_nonneg (add_nonneg (hcdf0 z) hΔ0) (hcube0 z)
  have hwBound (z : Level) : w z ≤ (1 + x.Δ) * 8 := by
    dsimp [w]
    have hfirst : cdf s.D z + x.Δ ≤ 1 + x.Δ := by linarith [hcdf1 z]
    exact mul_le_mul hfirst (hcube8 z) (hcube0 z) (by linarith [hΔ0])
  have hwInt : Integrable w μ := by
    apply Integrable.of_bound hwMeas.aestronglyMeasurable ((1 + x.Δ) * 8)
    filter_upwards [] with z
    simpa [Real.norm_eq_abs, abs_of_nonneg (hw0 z)] using hwBound z
  have hgMeas : Measurable g := by
    dsimp [g]
    exact hcubeMeas.indicator hA
  have hgInt : Integrable g μ := by
    dsimp [g]
    exact hcubeInt.indicator hA
  have hSingleMeas : Measurable (fun z : Level => cubeSingle s v z) :=
    cubicLow_single_measurable s v
  have hSingle0 (z : Level) : 0 ≤ cubeSingle s v z := cubicLow_single_nonneg s v z
  have hSingle16 (z : Level) : cubeSingle s v z ≤ 16 := cubicLow_single_le_sixteen s v z
  have hSingleInt : Integrable (fun z : Level => cubeSingle s v z) μ := by
    apply Integrable.of_bound hSingleMeas.aestronglyMeasurable 16
    filter_upwards [] with z
    simpa [Real.norm_eq_abs, abs_of_nonneg (hSingle0 z)] using hSingle16 z
  have hK0 : 0 ≤ 1 + 4 * R := by linarith
  have hpoint (z : Level) : cubeSingle s v z ≤ g z + (1 + 4 * R) * w z := by
    by_cases hz : z ∈ A
    · have hsingle : cubeSingle s v z = cubeThird s z := by
        have hz' : v ≤ cdf s.D z := hz
        unfold cubeSingle
        rw [ite_eq_left hz']
      rw [hsingle]
      simp [g, hz]
      exact mul_nonneg hK0 (hw0 z)
    · have hsingle : cubeSingle s v z = cubeGain s z * cubeThird s z := by
        have hz' : ¬ v ≤ cdf s.D z := by simpa [A] using hz
        unfold cubeSingle
        rw [ite_eq_right hz']
      have hgain : cubeGain s z ≤ (1 + 4 * R) * (cdf s.D z + x.Δ) := by
        unfold cubeGain
        exact hsumBound z
      rw [hsingle]
      dsimp [g]
      simp only [Set.indicator_of_notMem hz, zero_add]
      dsimp [w]
      calc
        cubeGain s z * cubeThird s z ≤
            (1 + 4 * R) * (cdf s.D z + x.Δ) * cubeThird s z :=
          mul_le_mul_of_nonneg_right hgain (hcube0 z)
        _ = (1 + 4 * R) * ((cdf s.D z + x.Δ) * cubeThird s z) := by ring
  have hIntegralPoint := integral_mono_ae hSingleInt (hgInt.add (hwInt.const_mul (1 + 4 * R)))
    (Filter.Eventually.of_forall hpoint)
  have hIntegralDecomp :
      (∫ z, g z + (1 + 4 * R) * w z ∂μ) =
        (∫ z in A, cubeThird s z ∂μ) + (1 + 4 * R) * (∫ z, w z ∂μ) := by
    dsimp [g]
    rw [integral_add hgInt (hwInt.const_mul (1 + 4 * R)), integral_indicator hA,
      integral_const_mul]
  have hIntegral : (∫ z, cubeSingle s v z ∂μ) ≤ cubeCoeff R * F := by
    calc
      _ ≤ ∫ z, g z + (1 + 4 * R) * w z ∂μ := hIntegralPoint
      _ = _ := hIntegralDecomp
      _ ≤ F * (1 + R) + (1 + 4 * R) * (4 * F * (1 + R)) :=
        add_le_add hHigh (mul_le_mul_of_nonneg_left hLow hK0)
      _ = cubeCoeff R * F := by
        unfold cubeCoeff
        ring
  have habs : (∫ z, |cubeSingle s v z| ∂μ) = ∫ z, cubeSingle s v z ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => abs_of_nonneg (hSingle0 z))
  refine ⟨hSingleInt, ?_⟩
  rw [habs]
  exact hIntegral

end SKSharp.EarlyLong.Proofs
