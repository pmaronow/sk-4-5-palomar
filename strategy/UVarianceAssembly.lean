module
public import UAllLowBands
public import UActualEarlyStationarity
public import UNativeFar
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

open private cdfBand_cover from SKUpper.Route.Marked.ThirdNativeRankPrice

def highNearLevels (D : Trial) (A far : ℝ) : Set Level :=
  ⋃ i ∈ cutBandIndices D.s, {q ∈ hardNear D i far | rankCut A < bandValue D.s i}

private theorem band_active_of_mem {D : Trial} {i : ℕ} {q : Level}
    (h : q ∈ cdfBand D i) : i ∈ cutBandIndices D.s := by
  have hs := D.floorRange.1
  have hLog : 0 ≤ Real.logb 2 D.s⁻¹ :=
    Real.logb_nonneg (by norm_num) ((one_le_inv₀ hs).2 (D.floorRange.2.trans (by norm_num)))
  rw [cutBandIndices,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hLog]
  refine (Real.le_logb_iff_rpow_le (by norm_num) (inv_pos.mpr hs)).2 ?_
  rw [Real.rpow_natCast,le_inv_comm₀ (by positivity : 0 < (2:ℝ)^i) hs]
  rw [← one_div]
  exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).2 (by
    simpa only [mul_comm,bandValue] using h.1)

private theorem interior_ae_of_clock {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior := by
  have hAt (q : Level) : freeMeasure D {q} = 0 := by
    have hz := mass.2.2.2.2.2.1 (varianceMap D q)
    have hpre : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
      ext z
      simp only [mem_preimage,mem_singleton_iff,clock.2.2.2.2.1.injective.eq_iff]
    rw [imageFreeMeasure,Measure.map_apply clock.2.2.2.2.1.monotone.measurable (measurableSet_singleton _),
      hpre] at hz
    exact hz
  have h₀ : ∀ᵐ q ∂freeMeasure D, q ≠ (0 : Level) := ae_iff.2 (by simpa using hAt 0)
  have h₁ : ∀ᵐ q ∂freeMeasure D, q ≠ (1 : Level) := ae_iff.2 (by simpa using hAt 1)
  filter_upwards [h₀,h₁] with q hq₀ hq₁
  exact ⟨lt_of_le_of_ne q.property.1 (fun e => hq₀ (Subtype.ext e.symm)),
    lt_of_le_of_ne q.property.2 (fun e => hq₁ (Subtype.ext e))⟩

theorem wholeVariance_le_of_physicalPieces {D : Trial} (hN : 2 ≤ D.N) (ht : D.ρ ≤ 1/2)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (A far : ℝ) :
    let ηL := (freeMeasure D).restrict (lowNearLevels D (rankCut A) (3*far))
    let ηF := (freeMeasure D).restrict (farLevels D far)
    let ηH := (freeMeasure D).restrict (highNearLevels D A far)
    integratedVariance D (freeMeasure D) ≤
      integratedVariance D ηL + integratedVariance D ηF + integratedVariance D ηH := by
  let L := lowNearLevels D (rankCut A) (3*far)
  let F := farLevels D far
  let H := highNearLevels D A far
  have hCover : ∀ᵐ q ∂freeMeasure D, q ∈ (L ∪ F) ∪ H := by
    filter_upwards [interior_ae_of_clock clock mass, (freeMeasure D).support_mem_ae] with q hqI hqS
    obtain ⟨i,hi⟩ := cdfBand_cover D q
    have hi' := band_active_of_mem hi
    by_cases hNear : q ∈ hardNear D i far
    · by_cases hLow : bandValue D.s i ≤ rankCut A
      · exact Or.inl (Or.inl (hardNear_subset_lowNear D hN ht hLow ⟨hNear,hqS⟩))
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi',hNear,lt_of_not_ge hLow⟩)
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi',⟨hi,hqI⟩,hNear⟩))
  have hLe : freeMeasure D ≤ (freeMeasure D).restrict L+(freeMeasure D).restrict F+(freeMeasure D).restrict H := by
    calc
      _ = (freeMeasure D).restrict ((L∪F)∪H) := (Measure.restrict_eq_self_of_ae_mem hCover).symm
      _ ≤ (freeMeasure D).restrict (L∪F)+(freeMeasure D).restrict H := Measure.restrict_union_le _ _
      _ ≤ _ := add_le_add_left (Measure.restrict_union_le _ _) _
  have hp := (physicalTraceDecompositionV3 D clock.1.1).varianceIntegrable
  have hx := integral_mono_measure hLe
    (.of_forall fun (q : Level) => integral_nonneg fun _ => sq_nonneg _) ((hp.restrict.add_measure hp.restrict).add_measure hp.restrict)
  change (∫ q, varianceIntegrand D q ∂freeMeasure D) ≤
    ∫ q, varianceIntegrand D q ∂((freeMeasure D).restrict L+(freeMeasure D).restrict F+(freeMeasure D).restrict H) at hx
  rw [integral_add_measure (hp.restrict.add_measure hp.restrict) hp.restrict,
    integral_add_measure hp.restrict hp.restrict] at hx
  exact hx

theorem farDefect_pay {D : Trial} {n : ℕ} {ρ : ℝ} (hn : 0 < n)
    (hN : D.N = n) (hTime : D.ρ = ρ) (hρ : hardStart n ≤ ρ) :
    let A := ρ/hardStart n
    let P := pressureBudget n
    let a := A^(-(1/10000:ℝ))
    P*a*(defectRatio D)^(2/9:ℝ) ≤ (5/4)*P*a+ρ*defect D/4 := by
  let A := ρ/hardStart n
  let P := pressureBudget n
  let a := A^(-(1/10000:ℝ))
  let X := defectRatio D
  have hP : 0 < P := pow_pos (radius_pos hn) 4
  have hρ₀ := (pow_pos (radius_pos hn) 2).trans_le hρ
  have hA : 1 ≤ A := (one_le_div (pow_pos (radius_pos hn) 2)).2 hρ
  have ha : 0 ≤ a := Real.rpow_nonneg (zero_le_one.trans hA) _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
  have hD := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D)
  have hXEq : X = 1+ρ*defect D/P := by unfold X defectRatio; rw [hN,hTime]
  have hX : 1 ≤ X := hXEq ▸ le_add_of_nonneg_right (div_nonneg (mul_nonneg hρ₀.le hD) hP.le)
  have hPow : X^(2/9:ℝ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hSq : Real.sqrt X ≤ 1+X/4 := by
    nlinarith only [sq_nonneg (Real.sqrt X-2),Real.sq_sqrt (zero_le_one.trans hX)]
  have hProd : a*(X-1) ≤ X-1 := mul_le_of_le_one_left (sub_nonneg.mpr hX) ha₁
  have hGain : a*X^(2/9:ℝ) ≤ (5/4)*a+(X-1)/4 := by
    linarith only [mul_le_mul_of_nonneg_left (hPow.trans hSq) ha,hProd]
  change P*a*X^(2/9:ℝ) ≤ (5/4)*P*a+ρ*defect D/4
  calc
    _ ≤ P*((5/4)*a+(X-1)/4) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGain hP.le
    _ = _ := by rw [hXEq]; field_simp [hP.ne']; ring

end
end SKSharp
