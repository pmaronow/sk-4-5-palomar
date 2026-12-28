module
public import UEarlyTailScale
public import EnergyRoughThermal
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.BudgetScale
open private integrable_momentPower momentPower_bounds from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

set_option maxHeartbeats 1800000 in
theorem actual_early_tail_costs {β C : ℝ} (hβ : 1 < β) (hC : 1 ≤ C) (B : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let r := radius n
      let A := ρ/hardStart n
      A ≤ (ell n)^B → ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
        ∀ η : Measure Level, η ≤ (freeMeasure D).restrict (cdfBand D i) →
        (∀ᵐ q ∂η, expectedSelfOverlap D q ≤ C*bandValue D.s i) →
        MomentTrial D ∧ D.ρ = r^2*A ∧ clockMass D.N D.β D.ρ = β^2*A/r^3 ∧
          rankWidth r A ≤ bandValue D.s i ∧
          (∫ q, physicalThermalSquare D q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)) ∧
          (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)) := by
  obtain ⟨Cth,hCth,hThermal⟩ := native.thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨W,K,B₀,C₃,C₄,_,_,_,_,hC₄,hMoments⟩ := trialCenterMoments hβ
  let F := max 1 C₄
  let T := max 1 Cth
  let G := clippedTailBase β C/(1-clippedTailRatio)+1
  have hF := le_max_left (1:ℝ) C₄
  have hT := le_max_left (1:ℝ) Cth
  have hG : 1 ≤ G := le_add_of_nonneg_left (div_nonneg (by unfold clippedTailBase; positivity)
    (sub_nonneg.mpr clippedTailRatio_range.2.le))
  refine ⟨G,hG,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),hMoments,early_tail_scale hβ.le hT hF B] with n hn hMom hScale
  intro ρ hρ hρ' O hO hOrd μ hPen
  dsimp only
  intro hAb i hv hv₁ η hη hRange
  let D := atProfile O μ
  let r := radius n
  let A := ρ/hardStart n
  let M := clockMass D.N D.β D.ρ
  let v := bandValue D.s i
  have hn₀ : 0 < n := by omega
  have hr : 0 < r := radius_pos hn₀
  have hN : D.N = n := hO.1
  have hDB : D.β = β := hO.2.1
  have hρD : D.ρ = ρ := hO.2.2.1
  have hsD : D.s = scheduledFloor n β := hO.2.2.2
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hM : M = β^2*A/r^3 := by unfold M; rw [physical_clockMass hn₀ hN,hDB,hρD]
  have hρA : D.ρ = r^2*A := by unfold A; change D.ρ = r^2*(ρ/r^2); rw [hρD]; field_simp
  have hMD : clockMass D.N D.β D.ρ = D.β^2*A/r^3 := by rw [hDB]; simpa only [M,hDB] using hM
  have hFree : η ≤ freeMeasure D := hη.trans Measure.restrict_le_self
  obtain ⟨hComp,_,hFo⟩ := hMom ρ hρ hρ' O hO hOrd μ hPen
  have hD : MomentTrial D := hComp.1
  obtain ⟨hWidth,hTG,hFG⟩ := hScale A v hA hAb hv
  have hPos : 0 ≤ r^2*A^(-(1001/1000:ℝ)) := by positivity
  have hL : 1 ≤ logSize n := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
  have hTprice : (∫ q, physicalThermalSquare D q ∂η) ≤ r^2*A^(-(1001/1000:ℝ)) := by
    have hBoth := (hThermal D hDB hD).2 D.s D.floorRange.1
    have hFloor (q : Level) : D.s ≤ cdf D q :=
      QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
    have hSet : {q : Level | D.s ≤ cdf D q} = univ := eq_univ_of_forall hFloor
    rw [hSet,Measure.restrict_univ] at hBoth
    let tr := physicalTraceDecompositionV3 D hD.2.2.1
    have hT0 : (∫ q, physicalThermalSquare D q ∂η) ≤ (∫ q, physicalThermalSquare D q ∂freeMeasure D) :=
      integral_mono_measure hFree (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) tr.thermalIntegrable
    refine hT0.trans ((integral_mono tr.thermalIntegrable tr.combinedThermalIntegrable (fun q =>
      le_add_of_nonneg_left (Thermal.native_longitudinal_nonneg D q))).trans (hBoth.trans ?_))
    change Cth*logSize D.N ^ 2/(M*D.s) ≤ _
    rw [hM,hN,hsD,← Real.rpow_two]
    have hDen : 0 ≤ β^2*A/r^3*scheduledFloor n β := by
      rw [← hM,← hsD]
      exact mul_nonneg (Energy.clockMass_pos D hD.2.2.1).le D.floorRange.1.le
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Cth)
      (Real.rpow_nonneg (zero_le_one.trans hL) _)) hDen) hTG
  have hFprice : (∫ q, momentPower D q .self 4 ∂η) ≤ F*logSize n^F/M := by
    have hMono := integral_mono_measure hFree (.of_forall fun q => (momentPower_bounds D q .self 4).1)
      (integrable_momentPower D .self 4)
    refine hMono.trans ((hFo .self).2.trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_right (1:ℝ) C₄)
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_right (1:ℝ) C₄)) (Real.rpow_nonneg (zero_le_one.trans hL) _)
      (zero_le_one.trans hF)) (Energy.clockMass_pos D hD.2.2.1).le
  have hUprice := short_clip_tail_price D hD η i hη hr hA (hDB.symm ▸ hβ.le) hC
    hMD hv₁ hRange hFprice
  have hB : 0 ≤ clippedTailBase β C/(1-clippedTailRatio) := by
    exact div_nonneg (by unfold clippedTailBase; positivity) (sub_nonneg.mpr clippedTailRatio_range.2.le)
  have hU : (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)) := by
    rw [hDB] at hUprice
    refine hUprice.trans ?_
    change clippedTailBase β C/(1-clippedTailRatio)*r^2*A^(-(1003/1000:ℝ))+(F*logSize n^F/M)/v^2 ≤ _
    have hTail : (F*logSize n^F/M)/v^2 ≤ r^2*A^(-(1001/1000:ℝ)) := by rw [hM]; exact hFG
    have hBand : clippedTailBase β C/(1-clippedTailRatio)*r^2*A^(-(1003/1000:ℝ)) ≤
        clippedTailBase β C/(1-clippedTailRatio)*r^2*A^(-(1001/1000:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (mul_nonneg hB (sq_nonneg r))
    unfold G
    linarith only [hTail,hBand]
  refine ⟨hD,hρA,hM,hWidth,hTprice.trans ?_,hU⟩
  exact (le_mul_of_one_le_left hPos hG).trans_eq (by ring)

end
end SKSharp.UpperFlank
