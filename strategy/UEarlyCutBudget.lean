module
public import UEarlyCutLedger
public import UEarlyCutTestInputs
public import UEarlyCutCubes

@[expose] public section

open MeasureTheory Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 2200000 in
theorem early_cut_shell_budget {β c₀ c₁ S G Q : ℝ}
    (hβ : 1 ≤ β) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hS : 0 ≤ S) (hG : 0 ≤ G) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → D.β = β → MomentTrial D → ∀ i : ℕ,
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let P := pressureBudget D.N
      1 ≤ A → A ≤ r^(-(7/20:ℝ)) → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ (η : Measure Level), η ≤ freeMeasure D → ∀ (Z d c L e γ F : ℝ),
      1 ≤ Z → Z ≤ Q/r → (1/2:ℝ) ≤ d → d ≤ 1 → 0 ≤ L → 0 ≤ e → 1 ≤ F →
      (499/500:ℝ) ≤ γ →
      c₀*v/(r*A^d*Z) ≤ c → c ≤ c₁*v/(r*A^d*Z) →
      let τ := r^3*A^γ*Z^(5/2:ℝ)
      let X := D.ρ*integratedVariance D η/P
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤ earlyCutNoise v H M c+
        earlyCutUniversal*(M*v)^(-(2/3:ℝ))*(L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ)) →
      2*A*L^2/v ≤ S*F^2*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ))) →
      e ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2) →
      D.ρ*integratedVariance D η ≤ 2*(D.ρ*(∫ q, clipTailAt D H q ∂η))+
        earlyCutCoefficient (B*F)*P*earlyCutDecay A Z := by
  let L₀ := 9216*c₁*(Real.log (1+β^2/(256*c₀))+3)
  let L₁ := Q^(1/9:ℝ)
  let B := 1+S+2*G^2+L₀+L₁
  have hL₀ : 0 ≤ L₀ := by
    have h := Real.log_nonneg (show 1 ≤ 1+β^2/(256*c₀) from le_add_of_nonneg_right (by positivity))
    unfold L₀
    positivity
  have hL₁ : 0 ≤ L₁ := by unfold L₁; positivity
  have hB : 1 ≤ B := by unfold B; linarith only [hS,sq_nonneg G,hL₀,hL₁]
  refine ⟨B,hB,?_⟩
  filter_upwards [early_cut_count_noise hβ hQ] with n hCount
  intro D hn hDB hD i r A H v M P hA hSpan hvA hv₁ η hη Z d c L e γ F hZ hZmax hd₀ hd₁ hL he hF hγ hMin hMax
    τ X hClip hGood hErr
  have hr := radius_pos D.positiveSize
  have hA₀ := zero_lt_one.trans_le hA
  have hF₀ := zero_le_one.trans hF
  have hB₀ := zero_le_one.trans hB
  have hZ₀ := zero_lt_one.trans_le hZ
  have hv := Geometry.bandValue_pos D i
  have hP : 0 ≤ P := pow_nonneg hr.le 4
  have hθ : 0 < τ := by unfold τ; positivity
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hM : M = β^2*A/r^3 := (physical_clockMass (D := D) D.positiveSize rfl).trans
    (by change D.β^2*A/r^3=β^2*A/r^3; rw [hDB])
  have hNoise : D.ρ*earlyCutNoise v H M c ≤ (B*F)*P*earlyCutDecay A Z := by
    rw [hρA,hM]
    have h₀ := early_cut_relative_noise hr hA hβ hv hv₁ hZ hd₀ hd₁ hc₀ hc₁ hMin hMax
    have hnR : r=radius n := congrArg radius hn
    have h₁ := hCount A v Z hA (hnR ▸ hSpan) hvA hv₁ hZ (hnR ▸ hZmax)
    have h₁' : (r^2*A)*((1024/(β^2*A/r^3*v))*
        Real.log (1+2*v*H^2*(β^2*A/r^3*v)/512)) ≤ L₁*(r^4*earlyCutDecay A Z) := by
      unfold H
      exact hnR.symm ▸ h₁
    have hTot := add_le_add h₀ h₁'
    unfold earlyCutNoise
    rw [mul_add]
    refine hTot.trans ?_
    have hCoeff : L₀+L₁ ≤ B*F :=
      (show L₀+L₁ ≤ B by unfold B; linarith only [hS,sq_nonneg G]).trans (le_mul_of_one_le_right hB₀ hF)
    have hX := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hP (earlyCutDecay_nonneg hA₀.le hZ₀.le))
    change L₀*(P*earlyCutDecay A Z)+L₁*(P*earlyCutDecay A Z) ≤ _
    linarith only [hX]
  have hCube := earlyCutDecay_cube hA₀.le hZ₀.le
  have hB₃ : B ≤ B^3 := by
    have h := Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (1:ℝ) ≤ 3)
    rwa [Real.rpow_one,show B^(3:ℝ)=B^3 by norm_num] at h
  have hF₁ : F ≤ F^3 := by
    have h := Real.rpow_le_rpow_of_exponent_le hF (by norm_num : (1:ℝ) ≤ 3)
    rwa [Real.rpow_one,show F^(3:ℝ)=F^3 by norm_num] at h
  have hF₂ : F^2 ≤ F^3 := by
    rw [← Real.rpow_natCast _ 3,← Real.rpow_natCast _ 2]
    exact Real.rpow_le_rpow_of_exponent_le hF (by norm_num)
  have hBS : S ≤ B^3 := (show S ≤ B by unfold B; linarith only [sq_nonneg G,hL₀,hL₁]).trans hB₃
  have hBG : 2*G^2 ≤ B^3 := (show 2*G^2 ≤ B by unfold B; linarith only [hS,hL₀,hL₁]).trans hB₃
  have hGood' : 2*A*L^2/v ≤ (B*F)^3*(earlyCutDecay A Z)^3 := by
    rw [mul_pow,hCube]
    exact hGood.trans (mul_le_mul_of_nonneg_right (mul_le_mul hBS hF₂ (sq_nonneg F) (pow_nonneg hB₀ _))
      (by positivity))
  have hX : 0 ≤ X := div_nonneg
    (mul_nonneg hD.2.2.1.le (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)) hP
  have hBad' : A*G^2*(e/τ) ≤ (B*F)^3*(earlyCutDecay A Z)^3*(1+X) := by
    rw [mul_pow,hCube]
    exact (early_cut_bad_cube hr hA hZ hF₀ hX hγ hErr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hBG hF₁ hF₀ (pow_nonneg hB₀ _)) (by positivity)) (by positivity))
  exact early_cut_shell_ledger D hD hη hZ hL hG he hθ (mul_nonneg hB₀ hF₀) hA
    hClip hNoise hGood' hBad'

end
end SKSharp.UpperFlank
