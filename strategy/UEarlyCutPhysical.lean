module
public import UEarlyCutBudget
public import UEarlyCurvatureParts

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def earlyCurvatureTest (D : Trial) (i : ℕ) (far : ℝ) (j : ℕ) : Set Level :=
  testedVariationUnion D (scalarNearBand D i far) (nativeNearHeight D*(2:ℝ)^j)

def earlyHeightTest (D : Trial) (i : ℕ) (far : ℝ) : Set Level :=
  signedHeightTest D (scalarNearBand D i far) (nativeNearHeight D) D.ρ

private theorem early_test_scalarHull (D : Trial) (i : ℕ) (far : ℝ) {J : Set Level}
    (hJ : J ⊆ scalarNearBand D i far) {η : Measure Level}
    (hCover : ∀ᵐ q ∂η, varianceMap D q ∈ J) :
    ∀ᵐ q : Level ∂η, (varianceMap D q:ℝ) ≤ far*bandValue D.s i := by
  filter_upwards [hCover] with q hq
  obtain ⟨p,hp,hEq⟩ := hJ hq
  have hpV := hp.2
  change (varianceMap D p:ℝ) ≤ far*bandValue D.s i at hpV
  rwa [← hEq]

set_option maxHeartbeats 3000000 in
theorem early_curvature_shell_prices {β far Cv : ℝ} (hβ : 1 ≤ β) (hfar : 0 ≤ far) (hCv : 0 < Cv) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → D.β = β → MomentTrial D → VarianceClockGeometry D →
      ∀ i : ℕ, ScalarNearBandOn D i far Cv →
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let Q := pressureBudget D.N
      1 ≤ A → A ≤ r^(-(7/20:ℝ)) → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ (j : ℕ) (η : Measure Level) (P : Level → ℝ) (F : ℝ),
      η ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∀ᵐ q ∂η, varianceMap D q ∈ earlyCurvatureTest D i far j) →
      eVariationOn P univ < ⊤ → 1 ≤ F →
      Integrable (cutMeanError D P) η →
      cutVariation P univ ≤ F*r^2*A^(-(2/3:ℝ)) →
      let Z := (2:ℝ)^j
      let X := D.ρ*integratedVariance D η/Q
      (∫ q, cutMeanError D P q ∂η) ≤ F*r^3*
        (A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2) →
      D.ρ*integratedVariance D η ≤ 2*(D.ρ*(∫ q, clipTailAt D H q ∂η))+
        earlyCutCoefficient (B*F)*Q*earlyCutDecay A Z := by
  let c₁ := 10*Cv
  let S := 16*c₁*(c₁+1)
  let Q₀ := max 1 Cv
  have hc₀ : 0 < 8*Cv := by positivity
  have hc₁ : 0 < c₁ := by unfold c₁; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨B,hB,get⟩ := early_cut_shell_budget hβ hc₀ hc₁ hS hfar (le_max_left 1 Cv)
  refine ⟨B,hB,get.mono fun n price => ?_⟩
  intro D hn hDB hD clock i hNear r A H v Q hA hSpan hvA hv₁ j η P F hη hCover hP hF hErr hK Z X hE
  let b := r*A^(49/50:ℝ)*Z
  let c := 2+8*Cv*v/b
  let τ := r^3*A^(3/2:ℝ)*Z^(5/2:ℝ)
  let L := Real.sqrt (c*(8/(3*b)*(2*τ*c+2*cutVariation P univ)))
  have hr : 0 < r := radius_pos D.positiveSize
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZ₀ := zero_lt_one.trans_le hZ
  have hb : 0 < b := by unfold b; positivity
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hτ : 0 < τ := by unfold τ; positivity
  have hF₀ := zero_le_one.trans hF
  have hK₀ := cutVariation_nonneg P univ
  have hηf := hη.trans Measure.restrict_le_self
  change ∀ᵐ q ∂η, varianceMap D q ∈ testedVariationUnion D (scalarNearBand D i far) b at hCover
  by_cases hActive : b ≤ Cv*v
  swap
  · have hEmpty : testedVariationUnion D (scalarNearBand D i far) b = ∅ :=
      eq_empty_iff_forall_notMem.2 fun p hp => hActive (curvatureTest_height_bounds hCv hb hNear hp).1
    rw [hEmpty] at hCover
    have h0 := Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ q ∂η, q ∈ (∅ : Set Level) by simpa only [mem_empty_iff_false] using hCover)
    rw [Measure.restrict_empty] at h0
    rw [← h0]
    unfold integratedVariance
    simp only [integral_zero_measure,mul_zero,zero_add]
    unfold earlyCutCoefficient earlyCutUniversal
    positivity [earlyCutDecay_nonneg hA₀.le hZ₀.le,pow_nonneg hr.le 4]
  have hc : 0 ≤ c := by unfold c; positivity
  have hCount₀ : 8*Cv*v/b ≤ c := by unfold c; linarith
  have hCount₁ : c ≤ c₁*v/b := by
    apply (le_div_iff₀ hb).2
    have hId : c*b = 2*b+8*Cv*v := by unfold c; field_simp
    rw [hId]
    unfold c₁
    linarith only [hActive]
  have hZmax : Z ≤ Q₀/r := by
    have hR : r*Z ≤ b := by
      unfold b
      have hct := Real.one_le_rpow hA (by norm_num : (0:ℝ) ≤ 49/50)
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct hr.le) hZ₀.le
      rwa [mul_one] at this
    have hC : b ≤ Q₀ := hActive.trans ((mul_le_of_le_one_right hCv.le hv₁).trans (le_max_right 1 Cv))
    exact (le_div_iff₀ hr).2 (by rw [mul_comm]; exact hR.trans hC)
  obtain ⟨_,hSub,_⟩ := curvatureTest_receipt hCv hb hNear
  have hClip := actual_clippedCurvature_price D hD clock i hCv hb hNear P hP hη hCover hfar
    (early_test_scalarHull D i far hSub hCover) hErr hτ H
  have hGood := curvature_hull_cube hr hA hZ hv hv₁ hc₁.le hF₀ hc hK₀ hCount₁ hK
  have hGood' : 2*A*L^2/v ≤ S*F^2*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ))) := by
    refine hGood.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hh : c₁+F ≤ (c₁+1)*F := by
      nlinarith only [mul_nonneg hc₁.le (sub_nonneg.2 hF)]
    have hF₂ : F ≤ F^2 := by nlinarith only [hF,mul_nonneg hF₀ (sub_nonneg.2 hF)]
    have hP := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hF₂ (by positivity : 0≤c₁+1)))
      (show 0 ≤ 16*c₁ by positivity)
    exact hP.trans_eq (by unfold S; ring)
  exact price D hn hDB hD i hA hSpan hvA hv₁ η hηf Z (49/50) c L
    (∫ q, cutMeanError D P q ∂η) (3/2) F hZ hZmax (by norm_num) (by norm_num)
    (Real.sqrt_nonneg _) (integral_nonneg fun _ => abs_nonneg _) hF (by norm_num) hCount₀ hCount₁
    hClip hGood' hE

set_option maxHeartbeats 3100000 in
theorem early_height_shell_prices {β far Cv : ℝ} (hβ : 1 ≤ β) (hfar : 0 ≤ far) (hCv : 0 < Cv) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (D : Trial), D.N = n → D.β = β → MomentTrial D → VarianceClockGeometry D →
      ∀ i : ℕ, ScalarNearBandOn D i far Cv →
      HeightBandGeometryOn D (scalarNearBand D i far) (bandValue D.s i) Cv →
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let Q := pressureBudget D.N
      1 ≤ A → A ≤ r^(-(7/20:ℝ)) → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      ∀ (η : Measure Level) (P : Level → ℝ) (F : ℝ),
      η ≤ (freeMeasure D).restrict (cdfBand D i) →
      (∀ᵐ q ∂η, varianceMap D q ∈ earlyHeightTest D i far) →
      eVariationOn P univ < ⊤ → 1 ≤ F →
      Integrable (cutMeanError D P) η →
      cutVariation P univ ≤ F*r^2*A^(-(2/3:ℝ)) →
      let X := D.ρ*integratedVariance D η/Q
      (∫ q, cutMeanError D P q ∂η) ≤ F*r^3*
        (A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*X+A^(-(10:ℝ))) →
      D.ρ*integratedVariance D η ≤ 2*(D.ρ*(∫ q, clipTailAt D H q ∂η))+
        earlyCutCoefficient (B*F)*Q*earlyCutDecay A 1 := by
  let T := 25+40*Cv
  let c₁ := 3*T
  let S := 1280*(c₁+1)^2
  have hT : 1 ≤ T := by unfold T; linarith only [hCv]
  have hc₁ : 0 < c₁ := by unfold c₁; positivity [zero_lt_one.trans_le hT]
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨B,hB,get⟩ := early_cut_shell_budget hβ (c₀ := 1) (by norm_num) hc₁ hS hfar
    (Q := 1) le_rfl
  refine ⟨B,hB,get.mono fun n price => ?_⟩
  intro D hn hDB hD clock i hNear hGeo r A H v Q hA hSpan hvA hv₁ η P F hη hCover hP hF hErr hK X hE
  let b := nativeNearHeight D
  let c := T*(1+v/b+v/Real.sqrt D.ρ)
  let τ := r^3*A^(499/500:ℝ)
  let L := 8/D.ρ*(2*τ*c+cutVariation P univ)
  have hr : 0 < r := radius_pos D.positiveSize
  have hr₁ : r ≤ 1 := radius_le (show 1 ≤ D.N from D.positiveSize)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hρ := hD.2.2.1
  have hb : 0 < b := by unfold b nativeNearHeight; positivity
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hτ : 0 < τ := by unfold τ; positivity
  have hF₀ := zero_le_one.trans hF
  have hK₀ := cutVariation_nonneg P univ
  have hηf := hη.trans Measure.restrict_le_self
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hRoot : Real.sqrt D.ρ = r*A^(1/2:ℝ) := by
    rw [hρA,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le,Real.sqrt_eq_rpow]
  have hRootb : Real.sqrt D.ρ ≤ b := by
    rw [hRoot]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  have hRootv : Real.sqrt D.ρ ≤ v := by
    obtain ⟨hRank,_⟩ := cappedBand_scales hr hr₁ hA hSpan hvA
    rw [hRoot]
    calc
      _ ≤ r*(r^(-(7/20:ℝ)))^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA₀.le hSpan (by norm_num)) hr.le
      _ = r^(33/40:ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one r]
        rw [← Real.rpow_mul hr.le,← Real.rpow_add hr]; norm_num
      _ ≤ r^(9/25:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
      _ ≤ _ := hRank
  have hRoot₀ := Real.sqrt_pos.2 hρ
  have hc : 0 ≤ c := by unfold c; positivity [zero_le_one.trans hT]
  have hCount₀ : 1*v/(r*A^(1/2:ℝ)*1) ≤ c := by
    rw [one_mul,mul_one,← hRoot]
    calc
      _ ≤ T*(v/Real.sqrt D.ρ) := le_mul_of_one_le_left (by positivity) hT
      _ ≤ _ := by
        unfold c
        exact mul_le_mul_of_nonneg_left (by linarith only [div_nonneg hv.le hb.le]) (zero_le_one.trans hT)
  have hCount₁ : c ≤ c₁*v/(r*A^(1/2:ℝ)*1) := by
    rw [mul_one,← hRoot]
    have h₁ : 1 ≤ v/Real.sqrt D.ρ := (le_div_iff₀ hRoot₀).2 (by rw [one_mul]; exact hRootv)
    have h₂ := div_le_div_of_nonneg_left hv.le hRoot₀ hRootb
    calc
      _ ≤ T*(v/Real.sqrt D.ρ+v/Real.sqrt D.ρ+v/Real.sqrt D.ρ) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) le_rfl) (zero_le_one.trans hT)
      _ = _ := by unfold c₁; ring
  have hSub : earlyHeightTest D i far ⊆ scalarNearBand D i far := fun _ hp => hp.1.1
  have hClip := actual_clippedHeight_price D hD clock i hCv hb hρ hNear hGeo P hP hη hCover hfar
    (early_test_scalarHull D i far hSub hCover) hErr hτ H
  have hCountSquare : c ≤ c₁*v/Real.sqrt (r^2*A) := by
    rw [← hρA,hRoot,← mul_one (r*A^(1/2:ℝ))]
    exact hCount₁
  have hGood := height_hull_cube hr hA hv hv₁ hvA hc₁.le hF₀ hc hK₀ hCountSquare hK
  have hGood' : 2*A*L^2/v ≤ S*F^2*(A^(-(1/250:ℝ))*(1:ℝ)^(-(1/3:ℝ))) := by
    have hG' :
        2*A*(8/(r^2*A)*(2*τ*c+cutVariation P univ))^2/v ≤
          1280*(c₁+F)^2*A^(-(1/250:ℝ)) := hGood
    unfold L
    rw [hρA]
    refine hG'.trans ?_
    simp only [Real.one_rpow,mul_one]
    have hh : c₁+F ≤ (c₁+1)*F := by
      nlinarith only [mul_nonneg hc₁.le (sub_nonneg.2 hF)]
    have hp := pow_le_pow_left₀ (add_nonneg hc₁.le hF₀) hh 2
    calc
      _ ≤ 1280*((c₁+1)*F)^2*A^(-(1/250:ℝ)) := by gcongr
      _ = _ := by unfold S; ring
  have hZmax : (1:ℝ) ≤ 1/r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hr₁)
  have hTau : r^3*A^(499/500:ℝ)*(1:ℝ)^(5/2:ℝ) = τ := by rw [Real.one_rpow,mul_one]
  have hClip' :
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤ earlyCutNoise v H (clockMass D.N D.β D.ρ) c+
        earlyCutUniversal*(clockMass D.N D.β D.ρ*v)^(-(2/3:ℝ))*
          (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(far*v)^(2/3:ℝ)*
            ((∫ q, cutMeanError D P q ∂η)/(r^3*A^(499/500:ℝ)*(1:ℝ)^(5/2:ℝ)))^(1/3:ℝ)) := by
    rw [hTau]
    exact hClip
  exact price D hn hDB hD i hA hSpan hvA hv₁ η hηf 1 (1/2) c L
    (∫ q, cutMeanError D P q ∂η) (499/500) F le_rfl hZmax le_rfl (by norm_num)
    (by unfold L; positivity) (integral_nonneg fun _ => abs_nonneg _) hF le_rfl hCount₀ hCount₁
    hClip' hGood' (by simpa only [mul_one,one_pow] using hE)

end
end SKSharp.UpperFlank
