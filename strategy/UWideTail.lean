module
public import UWideTailScale
public import UActualMoments
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.BudgetScale
open private integrable_momentPower momentPower_bounds from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

set_option maxHeartbeats 1350000 in
theorem actual_capped_tail_costs {β C : ℝ} (hβ : 1 < β) (hC : 1 ≤ C) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let r := radius n
      let A := ρ/hardStart n
      A ≤ r^(-(7/20:ℝ)) → ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
        ∀ η : Measure Level, η ≤ (freeMeasure D).restrict (cdfBand D i) →
        (∀ᵐ q ∂η, expectedSelfOverlap D q ≤ C*bandValue D.s i) →
        (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*(r^2*A^(-(1001/1000:ℝ))) := by
  obtain ⟨_,_,_,_,F₀,_,_,_,_,hF₀,getMoments⟩ := trialCenterMoments hβ
  let F := max 1 F₀
  let G := clippedTailBase β C/(1-clippedTailRatio)+1
  have hF : 1 ≤ F := le_max_left _ _
  have hG₀ : 0 ≤ clippedTailBase β C/(1-clippedTailRatio) :=
    div_nonneg (by unfold clippedTailBase; positivity)
      (sub_nonneg.mpr clippedTailRatio_range.2.le)
  have hG : 0 < G := add_pos_of_nonneg_of_pos hG₀ zero_lt_one
  refine ⟨G,hG,?_⟩
  filter_upwards [getMoments,wide_tail_scale (β:=β) hβ.le (C:=1) le_rfl hF] with n get hScale
  intro ρ hρ ht O hO hOrd μ hp D r A hSpan i hv hv₁ η hη hRange
  obtain ⟨hComp,_,hFourth⟩ := get ρ hρ ht O hO hOrd μ hp
  have hD : MomentTrial D := hComp.1
  have hN : D.N = n := hO.1
  have hDB : D.β = β := hO.2.1
  have hρD : D.ρ = ρ := hO.2.2.1
  have hn₀ : 0 < n := hN ▸ D.positiveSize
  have hr := radius_pos hn₀
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).mpr hρ
  have hAp := zero_lt_one.trans_le hA
  let M := clockMass D.N D.β D.ρ
  have hM : M = β^2*A/r^3 := by unfold M; rw [physical_clockMass hn₀ hN,hDB,hρD]
  have hM₀ : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)
  have hM' : clockMass D.N D.β D.ρ = D.β^2*A/r^3 := hM.trans (by rw [hDB])
  have hL := upperLogSize_ge_one n
  have hDom := hη.trans Measure.restrict_le_self
  have hFPrice : (∫ q, momentPower D q .self 4 ∂η) ≤ F*logSize n^F/M := by
    refine (integral_mono_measure hDom (.of_forall fun q => (momentPower_bounds D q .self 4).1)
      (integrable_momentPower D .self 4)).trans ((hFourth .self).2.trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul (le_max_right _ F₀)
      (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ F₀))
      (Real.rpow_nonneg (zero_le_one.trans hL) _) (zero_le_one.trans hF)) hM₀.le
  have hTail := short_clip_tail_price D hD η i hη hr hA (hDB.symm ▸ hβ.le) hC
    hM' hv₁ hRange hFPrice
  rw [hDB] at hTail
  have hFsmall : (F*logSize n^F/M)/(bandValue D.s i)^2 ≤ r^2*A^(-(1001/1000:ℝ)) := by
    rw [hM]
    exact (hScale A (bandValue D.s i) hA hSpan hv).2.2
  have hBase : clippedTailBase β C/(1-clippedTailRatio)*r^2*A^(-(1003/1000:ℝ)) ≤
      clippedTailBase β C/(1-clippedTailRatio)*r^2*A^(-(1001/1000:ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
      (mul_nonneg hG₀ (sq_nonneg r))
  exact hTail.trans ((add_le_add hBase hFsmall).trans_eq (by unfold G; ring))

end
end SKSharp.UpperFlank
