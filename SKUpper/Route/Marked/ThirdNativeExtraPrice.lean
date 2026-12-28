module
public import SKUpper.Route.Marked.ThirdNativeRankPrice
public import SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4
import SKUpper.Marked.ComparisonJetMass
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativeFollowup
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private SKUpper.legalAddress_card from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

def equalLevelRanks (D : Trial) (z : Level) : Set ℝ := {w | freeQuantile D w = z}

theorem measurableSet_equalLevelRanks (D : Trial) (z : Level) :
    MeasurableSet (equalLevelRanks D z) :=
  (parisiFreeQuantile_measurable D.profile.val D.s) (measurableSet_singleton z)

theorem equalLevelRanks_real (D : Trial) (z : Level) :
    (freeRanks D.s).real (equalLevelRanks D z) = (freeMeasure D).real {z} := by
  have hm : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hq : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  change ((freeRanks D.s) (freeQuantile D ⁻¹' {z})).toReal = (freeMeasure D {z}).toReal
  rw [← Measure.map_apply hq (measurableSet_singleton z), hm]

private theorem atom_real_le_rightCDF (D : Trial) (z : Level) :
    (freeMeasure D).real {z} ≤ cdf D z := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hm := measureReal_mono (μ := freeMeasure D) (singleton_subset_iff.mpr (show z ∈ Iic z from le_rfl))
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hCDF : (freeMeasure D).real (Iic z) = cdf D z - D.s :=
    parisiFreeMeasure_real_cdf D.profile.val D.s z hs D.profile.property z.property
  rw [hCDF] at hm
  exact hm.trans (sub_le_self _ D.floorRange.1.le)

theorem extraChild_equalRank_integral_bound (D : Trial) (z : Level) {C : ℝ}
    {F : ℝ → ℝ} (hF : ∀ᵐ w ∂(freeRanks D.s).restrict (equalLevelRanks D z), |F w| ≤ C) :
    |∫ w in equalLevelRanks D z, F w ∂freeRanks D.s| ≤ C * (freeMeasure D).real {z} := by
  let _ := Marked.freeRanks_finite D
  rw [← Real.norm_eq_abs, ← equalLevelRanks_real D z]
  have h := norm_integral_le_of_norm_le_const (f := F) (C := C) (μ := (freeRanks D.s).restrict (equalLevelRanks D z))
    (by simpa only [Real.norm_eq_abs] using hF)
  rwa [measureReal_restrict_apply_univ] at h

def cutLevelChoices {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (z : Level) :
    Set (AddressChoice v) := {b | (choiceAddress D T b).2 = z}

theorem measurableSet_cutLevelChoices {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (z : Level) :
    MeasurableSet (cutLevelChoices D T z) :=
  (measurable_snd.comp (measurable_choiceAddress D T)) (measurableSet_singleton z)

private theorem sum_excess_degree {v k : ℕ} (T : MarkedSkeleton v k) :
    (∑ i : Fin (v+1), ((outgoingCount T i : ℝ) - 1)) = (k : ℝ) - 1 := by
  have hi (i : Fin (v+1)) : (if i = 0 then (0 : ℝ) else 1) = 1 - if i = 0 then 1 else 0 := by
    split_ifs <;> norm_num
  have h := sum_outgoingCount_weight T (fun _ => (1 : ℝ))
  simp only [mul_one, hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.card_fin, nsmul_eq_mul] at h ⊢
  linarith

set_option maxHeartbeats 750000 in

theorem cutLevelChoices_mass {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (z : Level) :
    (addressRankMeasure D T).real (cutLevelChoices D T z) =
      (∑ i : Fin (v+1), if T.level i = z then ((outgoingCount T i : ℝ)-1) * cdf D z else 0) +
      ((Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,z))).card : ℝ) *
        (freeMeasure D).real {z} := by
  classical
  let ω := addressRankMeasure D T
  let S := cutLevelChoices D T z
  let E := equalLevelRanks D z
  let F : AddressChoice v → ℝ := S.indicator (fun _ => 1)
  let _ := Marked.finite_addressRankMeasure D T
  let _ := Marked.freeRanks_finite D
  have hS : MeasurableSet S := measurableSet_cutLevelChoices D T z
  have hE : MeasurableSet E := measurableSet_equalLevelRanks D z
  have hF : Integrable F ω := (integrable_const _).indicator hS
  have eq0 : (∫ b, F b ∂ω) = ω.real S := by
    rw [show F = S.indicator (fun _ => 1) from rfl, integral_indicator hS,
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one]
  have eq1 (i : Fin (v+1)) : (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) * F (.inl i) =
      if T.level i = z then ((outgoingCount T i : ℝ)-1) * cdf D z else 0 := by
    by_cases hi : T.level i = z <;> simp [F, S, cutLevelChoices, choiceAddress, hi]
  have eq2 (i : Fin (v+1)) :
      (∫ w in {w | legalAddress T (i, freeQuantile D w)}, F (.inr (i,w)) ∂freeRanks D.s) =
        if legalAddress T (i,z) then (freeMeasure D).real {z} else 0 := by
    let U : Set ℝ := {w | legalAddress T (i, freeQuantile D w)}
    have hU : MeasurableSet U := reservedLegalRankFiber_measurableV4 D T i
    have eq : (fun w => F (.inr (i,w))) = E.indicator (fun _ => 1) := by
      funext w
      by_cases he : freeQuantile D w = z <;>
        simp [F, S, E, cutLevelChoices, equalLevelRanks, choiceAddress, he]
    change (∫ w in U, F (.inr (i,w)) ∂freeRanks D.s) = _
    rw [eq, integral_indicator hE, Measure.restrict_restrict hE, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, mul_one]
    by_cases hh : legalAddress T (i,z)
    · have hUE : E ∩ U = E := by
        ext w
        exact ⟨And.left, fun hw => ⟨hw, by
          change legalAddress T (i, freeQuantile D w)
          rw [show freeQuantile D w = z from hw]
          exact hh⟩⟩
      rw [hUE, ite_eq_left hh, equalLevelRanks_real]
    · have hUE : E ∩ U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro w ⟨he, hu⟩
        exact hh ((show freeQuantile D w = z from he) ▸ hu)
      rw [hUE, ite_eq_right hh, measureReal_empty]
  rw [← eq0, integral_addressRankMeasure_eq_fibersV4 D T F hF]
  simp_rw [eq1, eq2, Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

theorem extraChild_address_integral_bound {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (z : Level) {C : ℝ} (hC : 0 ≤ C) {F : AddressChoice v → ℝ}
    (hF : ∀ᵐ b ∂(addressRankMeasure D T).restrict (cutLevelChoices D T z), |F b| ≤ C) :
    |∫ b in cutLevelChoices D T z, F b ∂addressRankMeasure D T| ≤ (2 * k : ℝ) * C * cdf D z := by
  classical
  let _ := Marked.finite_addressRankMeasure D T
  have hcdf : 0 ≤ cdf D z := Paper.parisiCDF_nonneg ..
  have hs : (∑ i : Fin (v+1), if T.level i = z then ((outgoingCount T i : ℝ)-1) * cdf D z else 0) ≤
      (k : ℝ) * cdf D z := by
    refine (Finset.sum_le_sum (g := fun i : Fin (v+1) =>
      ((outgoingCount T i : ℝ)-1) * cdf D z) (fun i _ => ?_)).trans ?_
    · split_ifs
      · exact le_rfl
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast outgoingCount_pos T i)) hcdf
    · rw [← Finset.sum_mul, sum_excess_degree]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hcdf
  have hcard : ((Finset.univ.filter (fun i : Fin (v+1) => legalAddress T (i,z))).card : ℝ) ≤ k := by
    exact_mod_cast legalAddress_card T z
  have hf := mul_le_mul hcard (atom_real_le_rightCDF D z) (measureReal_nonneg) (Nat.cast_nonneg k)
  have hmass : (addressRankMeasure D T).real (cutLevelChoices D T z) ≤ (2 * k : ℝ) * cdf D z := by
    rw [cutLevelChoices_mass]
    exact (add_le_add hs hf).trans_eq (by ring)
  have hin := norm_integral_le_of_norm_le_const (f := F) (C := C) (μ := (addressRankMeasure D T).restrict (cutLevelChoices D T z))
    (by simpa only [Real.norm_eq_abs] using hF)
  rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at hin
  exact hin.trans ((mul_le_mul_of_nonneg_left hmass hC).trans_eq (by ring))

theorem extraChild_same_integral_eq {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (z : Level) (F : AddressChoice v → ℝ) :
    (∫ b in cutLevelChoices D T z, cdf D (choiceAddress D T b).2 * F b ∂addressRankMeasure D T) =
      cdf D z * (∫ b in cutLevelChoices D T z, F b ∂addressRankMeasure D T) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := addressRankMeasure D T) (measurableSet_cutLevelChoices D T z)] with b hb
  rw [show (choiceAddress D T b).2 = z from hb]

end SKUpper.Route.MarkedHeat.ThirdNative
