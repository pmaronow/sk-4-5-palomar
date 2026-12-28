module
public import UEarlyShortRows

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.History

set_option maxHeartbeats 1400000 in
theorem short_selected_response_of_readout (D : Trial) (η : Measure Level)
    {A G₀ G₁ G₂ : ℝ} (hA : 1 ≤ A) (hρ : 0 < D.ρ)
    (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (d p : ℕ) (π : Measure (Level×Level))
    (a b : Level×Level → ℝ) {S T : ℝ} :
    let r := radius D.N
    let H := rankWidth r A
    let B := r*A^(49/50:ℝ)
    let M := clockMass D.N D.β D.ρ
    let χ := selectedPairList π (pairRank η) η r A d 0
    let V := integratedVariance D η
    let seed := r^3*(A^(-(1/100:ℝ))+A^(-(10:ℝ)))
    S*listAbs χ a ≤ G₁*seed →
    T*listAbs χ b ≤ G₂*H*seed →
    (∫ z,shortCovarianceDifference D H (multiplierGap D) z ∂χ) ≤
      H*(S*listAbs χ a)+T*listAbs χ b+
        G₀*(1+Real.log A)^p*(r^4*A^(-(3/100:ℝ))+B*H*V+H/M) →
    ShortSelectedResponse D η A (G₀+2*G₁+2*G₂) d p π := by
  intro r H B M χ V seed ha hb hRead
  have hr := radius_pos D.positiveSize
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 ≤ H := by unfold H rankWidth; positivity
  have hM : 0 < M := Energy.clockMass_pos D hρ
  have hV : 0 ≤ V := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  have hLog := one_le_pow₀ (n:=p) (le_add_of_nonneg_right (Real.log_nonneg hA))
  have hSeed : seed ≤ 2*(r^3*A^(-(1/100:ℝ))) := by
    unfold seed
    have he := Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(10:ℝ) ≤ -(1/100:ℝ))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity)).trans_eq (by ring)
  have hp : 0 ≤ H*r^3*A^(-(1/100:ℝ)) := by positivity
  let c := r^4*A^(-(3/100:ℝ))+B*H*V+H/M
  have hc : 0 ≤ c := by unfold c; positivity
  have hp₀ : 0 ≤ (1+Real.log A)^p := zero_le_one.trans hLog
  change (∫ z,shortCovarianceDifference D H (multiplierGap D) z ∂χ) ≤
      (G₀+2*G₁+2*G₂)*(1+Real.log A)^p*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+B*H*V+H/M)
  calc
    _ ≤ H*(G₁*seed)+G₂*H*seed+G₀*(1+Real.log A)^p*c :=
      hRead.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hH) hb) le_rfl)
    _ ≤ (2*G₁+2*G₂)*(H*r^3*A^(-(1/100:ℝ)))+G₀*(1+Real.log A)^p*c := by
      exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSeed hG₁) hH) (mul_le_mul_of_nonneg_left hSeed (mul_nonneg hG₂ hH)))
        le_rfl).trans_eq (by ring)
    _ ≤ _ := by
      have hP := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (2*G₁+2*G₂)*(H*r^3*A^(-(1/100:ℝ))) by positivity)
      have hQ : 0 ≤ G₀*(1+Real.log A)^p*(H*r^3*A^(-(1/100:ℝ))) :=
        mul_nonneg (mul_nonneg hG₀ hp₀) hp
      have hR : 0 ≤ (2*G₁+2*G₂)*(1+Real.log A)^p*c := by positivity
      unfold c at *
      nlinarith only [hP,hQ,hR]

theorem early_near_mean_of_priced_retained_rows {D : Trial} {η : Measure Level} {i : ℕ} {far C k : ℝ}
    {P : Level → ℝ} (hC : 0 ≤ C)
    (hDom : η ≤ (freeMeasure D).restrict (hardNear D i far ∩ physicalInterior))
    (hp : Measurable P) (hBdd : BddAbove (range fun q => |P q|)) (hBV : eVariationOn P univ < ⊤)
    (hPrim : scalarPrimitiveBV P ≤ C*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)))
    (hRows : ∀ (j : ℕ) (E : Set Level) (b : ℝ), MeasurableSet E → 0 ≤ b →
      b ≤ (9/4)*radius D.N*(D.ρ/hardStart D.N)^(49/50:ℝ)*(2:ℝ)^j →
      (∀ᵐ q ∂η.restrict E, |rightCurvature D (varianceMap D q)| ≤ b) →
      ∃ (θ : Measure Level) (linear quadratic cubic : Level → ℝ), θ ≤ η.restrict E ∧
        D.ρ*integratedVariance D (η.restrict E-θ) ≤
          C*earlyMeanLog D true j k*(pressureBudget D.N*(D.ρ/hardStart D.N)^(-(1/500:ℝ))*
            ((2:ℝ)^j)^(-(1/9:ℝ))) ∧
        EarlyNearMeanRowPrices D P θ true j b C k linear quadratic cubic) :
    EarlyNearMeanInput D η i far true (2*C) k P := by
  have hM : 0 ≤ clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    positivity [D.timeRange.1]
  have hA : 0 ≤ D.ρ/hardStart D.N := div_nonneg D.timeRange.1 (sq_nonneg _)
  have hr := radius_pos D.positiveSize
  refine ⟨hDom,hp,hBdd,hBV,?_,?_⟩
  · simp only [ite_true,mul_one]
    exact hPrim.trans (mul_le_mul_of_nonneg_right (by linarith only [hC]) (Real.rpow_nonneg hM _))
  · intro j E b hE hb hbl hCurv
    obtain ⟨θ,a₁,a₂,a₃,hθ,hLoss,hRow⟩ := hRows j E b hE hb hbl hCurv
    obtain ⟨hI,hPrice⟩ := hRow.error
    have hX : 0 ≤ integratedVariance D θ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hLog : 0 ≤ earlyMeanLog D true j k := by unfold earlyMeanLog; simp; positivity
    exact ⟨θ,hθ,hLoss.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hC]) hLog) (by unfold pressureBudget; positivity [hA])),
      hI,hPrice.trans (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg hC hLog) hb) hX))⟩

end
end SKSharp.UpperFlank
