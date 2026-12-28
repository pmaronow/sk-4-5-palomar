module
public import ULongRecovery
public import ULongClipTail
public import ULongExtraScale
public import UOrderedPrice
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp.UpperFlank
noncomputable section

open private farClockMass from UFarActual
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (clip_cont clip_abs)

theorem long_thermal_restricted {β : ℝ} (hβ : 0 < β) :
    ∃ T : ℝ, 0 < T ∧ ∀ D : Trial, D.β = β → MomentTrial D →
      ∀ (i : ℕ) (η : Measure Level), η ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∫ q, physicalThermalSquare D q ∂η) ≤
        T*logSize D.N^T/(clockMass D.N D.β D.ρ*bandValue D.s i) := by
  obtain ⟨T,hT,therm⟩ := closedMomentInputs.thermal.2 β hβ
  refine ⟨T,hT,?_⟩
  intro D hDB hD i η hη
  let v := bandValue D.s i
  let E := {q : Level | v ≤ cdf D q}
  let f := physicalThermalSquare D
  let g := fun q => longitudinal D q+physicalThermalSquare D q
  have hDom : η ≤ (freeMeasure D).restrict E :=
    hη.trans (Measure.restrict_mono (fun q hq => hq.2.1) le_rfl)
  have hP := physicalTraceDecompositionV3 D hD.2.2.1
  have hTInt : Integrable f η := hP.thermalIntegrable.mono_measure (hη.trans Measure.restrict_le_self)
  have hGInt : Integrable g ((freeMeasure D).restrict E) := hP.combinedThermalIntegrable.restrict
  calc
    _ ≤ ∫ q, g q ∂η := integral_mono hTInt (hGInt.mono_measure hDom) fun q =>
      le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    _ ≤ ∫ q in E, g q ∂freeMeasure D := integral_mono_measure hDom
      (.of_forall fun q => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)) hGInt
    _ ≤ _ := (therm D hDB hD).2 v (Geometry.bandValue_pos D i)

theorem long_clock_band_floor (D : Trial) (i : ℕ) :
    D.s ≤ bandValue D.s i := by
  unfold bandValue
  exact le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

private theorem log_relative_le_size {n : ℕ} {A : ℝ} (hA : 1 ≤ A) (hN : A ≤ n) :
    1+Real.log A ≤ logSize n := by
  unfold logSize
  exact add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hA) (hN.trans (by linarith))) _

set_option maxHeartbeats 2200000 in
theorem long_local_costs {β K Q : ℝ} (hβ : 1 < β) (hK : 0 ≤ K) (hQ : 0 ≤ Q) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
    ∀ D : Trial, D.β = β → MomentTrial D → hardStart D.N ≤ D.ρ → D.ρ ≤ 1 →
      D.s = scheduledFloor D.N β → ∀ i : ℕ, bandValue D.s i ≤ 1 →
      ∀ (η : Measure Level), η ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∀ᵐ q ∂η, q ∈ pinCarrier D (bandValue D.s i) ∧ expectedSelfOverlap D q ≤ Q*bandValue D.s i) →
      ∀ {ι : Type} [Fintype ι] (F : ι → Set Level),
      (∀ j, MeasurableSet (F j)) →
      Pairwise (fun j k => Disjoint (F j) (F k)) →
      (∀ᵐ q ∂η, q ∈ ⋃ j, F j) →
      let A := D.ρ/hardStart D.N
      let H := rankWidth (radius D.N) A
      let π := orderedPairs η F (recoveryDepth A)
      (Fintype.card ι:ℝ) ≤ 1+K*bandValue D.s i/H →
      ∀ w : Level → ℝ, Measurable w → (∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ) →
      |∫ z, shortOrderedCovariance D H w z ∂π| +
        4*D.ρ*(∫ q, physicalThermalSquare D q ∂η)+5*D.ρ*(∫ q, clipTailAt D H q ∂η) ≤
        D.ρ/16*integratedVariance D η+C*logSize D.N^k*(pressureBudget D.N*A^(-(1/250:ℝ))) := by
  obtain ⟨T,hT,getThermal⟩ := long_thermal_restricted (zero_lt_one.trans hβ)
  let cβ := 256*(1+Real.log (1+β^2))
  let C := 1804*T+905*(5+8*Q)*cβ+2624*(1+K)
  let k := max 2 T
  have hcβ : 0 < cβ := by unfold cβ; positivity [Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg β) : 1 ≤ 1+β^2)]
  have hC : 0 < C := by unfold C; positivity
  have hk : 0 ≤ k := le_trans (by norm_num : (0:ℝ)≤2) (le_max_left _ _)
  refine ⟨C,k,hC,hk,?_⟩
  intro D hDB hD hρ hρ₁ hs i hv₁ η hη hCarrier ι _ F hF hDisj hCover A H π hCount w hw hW
  let r := radius D.N
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let P := pressureBudget D.N
  let L := logSize D.N
  let B := P*A^(-(1/250:ℝ))
  have hr := radius_pos D.positiveSize
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hA := (centerScales D hρ).1
  have hA₀ := zero_lt_one.trans_le hA
  have hAn := (centerScales D hρ).2.1
  have hR₀ := (sq_pos_of_pos hr).trans_le hρ
  have hEq : D.ρ = r^2*A := (mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')).symm
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hHr : r ≤ H := le_mul_of_one_le_right hr.le (Real.one_le_rpow hA (by norm_num))
  have hP : 0 < P := pow_pos hr 4
  have hB : 0 ≤ B := mul_nonneg hP.le (Real.rpow_nonneg hA₀.le _)
  have hL : 1 ≤ L := upperLogSize_ge_one D.N
  have hL₀ := zero_le_one.trans hL
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hR₀)
  have hFloor : scheduledFloor D.N D.β ≤ v := by rw [hDB,← hs]; exact long_clock_band_floor D i
  have hMV : D.ρ/(M*v) ≤ B :=
    (long_clock_floor_price D.positiveSize (hDB.symm ▸ hβ.le) hR₀ hA₀ hAn hFloor).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP.le)
  have hMH : D.ρ/(M*H) ≤ B :=
    long_clock_span_price hr hA₀ hEq (farClockMass D.positiveSize (hDB.symm ▸ hβ) hR₀)
  have hThermal := getThermal D hDB hD i η hη
  have hPaidT : D.ρ*(∫ q, physicalThermalSquare D q ∂η) ≤ T*L^k*B := by
    refine (mul_le_mul_of_nonneg_left hThermal hR₀.le).trans ?_
    calc
      _ = T*L^T*(D.ρ/(M*v)) := by unfold L M v; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)) hT.le) hMV
        (div_nonneg hR₀.le (by positivity)) (mul_nonneg hT.le (Real.rpow_nonneg hL₀ _))
  have hTail := long_clip_tail_price D hD η i hη hH hQ hρ₁ hv₁ (hCarrier.mono fun _ h => h.2)
  have hPaidU : D.ρ*(∫ q, clipTailAt D H q ∂η) ≤ (5+8*Q)*cβ*L^k*B := by
    let m := ⌈Real.logb 2 (2/H)⌉₊
    have hm : (m:ℝ) ≤ 5*L := clipDepth_count D.positiveSize hHr
    have hp := mul_le_mul_of_nonneg_left hTail hR₀.le
    change _ ≤ D.ρ*((256*(1+Real.log (1+D.β^2)))*L*((m:ℝ)/(M*v)+8*Q/(M*H))) at hp
    have hCoeff : 256*(1+Real.log (1+D.β^2)) = cβ := by unfold cβ; rw [hDB]
    rw [hCoeff] at hp
    change _ ≤ D.ρ*(cβ*L*((m:ℝ)/(M*v)+8*Q/(M*H))) at hp
    refine hp.trans ?_
    calc
      _ = cβ*L*((m:ℝ)*(D.ρ/(M*v))+8*Q*(D.ρ/(M*H))) := by ring
      _ ≤ cβ*L*((5*L)*B+8*Q*B) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul hm hMV (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left hMH (by positivity))) (by positivity)
      _ ≤ cβ*L*((5*L)*B+8*Q*L*B) := by
        have hq : 8*Q ≤ (8*Q)*L := le_mul_of_one_le_right (by positivity) hL
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq hB)) (by positivity)
      _ = (5+8*Q)*cβ*L^2*B := by ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast L 2]
        have hek : (2:ℝ) ≤ k := le_max_left (2:ℝ) T
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by exact_mod_cast hek)) (by positivity)) hB
  let w' := fun q => SKUpper.clip (2*D.ρ) (w q)
  have hw' : Measurable w' := (clip_cont _).measurable.comp hw
  have hW' (q : Level) : |w' q| ≤ 2*D.ρ := clip_abs _ _ (by positivity)
  have hSame : (∫ z, shortOrderedCovariance D H w z ∂π) =
      ∫ z, shortOrderedCovariance D H w' z ∂π := by
    apply integral_congr_ae
    filter_upwards [hW] with z hz
    change w z.1*clippedCovarianceAt D H z.1 z.2 = w' z.1*clippedCovarianceAt D H z.1 z.2
    simp only [w',SKUpper.clip,min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]
  have hOff := offdiagonal_ordered_price D hD hv hH.le hw' hW' (hη.trans Measure.restrict_le_self)
    (hCarrier.mono fun _ h => h.1) hF hDisj hCover (recoveryDepth A)
  change |∫ z, shortOrderedCovariance D H w' z ∂π| ≤ _ at hOff
  rw [← hSame] at hOff
  have hJ : (recoveryDepth A:ℝ) ≤ 41*L :=
    (recoveryDepth_count hA).trans (mul_le_mul_of_nonneg_left (log_relative_le_size hA hAn) (by norm_num))
  have hPin : ((recoveryDepth A:ℝ)*(Fintype.card ι:ℝ))*(64*D.ρ/(M*v)) ≤ 2624*(1+K)*L^k*B := by
    calc
      _ ≤ (41*L*(1+K*v/H))*(64*D.ρ/(M*v)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul hJ hCount (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (41*L)*64*(D.ρ/(M*v)+K*(D.ρ/(M*H))) := by
        field_simp [hM.ne',hv.ne',hH.ne']
      _ ≤ (41*L)*64*(B+K*B) := mul_le_mul_of_nonneg_left
        (add_le_add hMV (mul_le_mul_of_nonneg_left hMH hK)) (by positivity)
      _ = 2624*(1+K)*L*B := by ring
      _ ≤ _ := by
        have he' : 1 ≤ k := (by norm_num : (1:ℝ)≤2).trans (le_max_left _ T)
        have he : L ≤ L^k := (Real.rpow_one L).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL he')
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hB
  change _ ≤ D.ρ/16*integratedVariance D η+C*L^k*B
  unfold C
  linarith only [hOff, mul_le_mul_of_nonneg_left hPaidT (by norm_num : (0:ℝ) ≤ 1804),
    mul_le_mul_of_nonneg_left hPaidU (by norm_num : (0:ℝ) ≤ 905),hPin]

end
end SKSharp.UpperFlank
