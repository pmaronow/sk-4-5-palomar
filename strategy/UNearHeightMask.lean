module
public import UNearMaskPrice
public import UActualHeightRemoval

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

theorem nearHeight_mask_price {C₀ k₀ Cv : ℝ} (hC₀ : 0 < C₀) (hk₀ : 0 ≤ k₀) (hCv : 0 < Cv) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Trial} {i : ℕ} {far F : ℝ} {P : Level → ℝ},
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let H := r*A^(49/50:ℝ)
      let v := bandValue D.s i
      let I := scalarNearBand D i far
      let J := signedHeightTest D I H D.ρ
      1 < D.β → hardStart D.N ≤ D.ρ → D.ρ ≤ (25+40*Cv)*v →
      A^(-(501/500:ℝ)) ≤ v → 1 ≤ F → C*logSize D.N^k₀ ≤ F →
      7*(2*F)^2*A^(-(3/2000:ℝ)) ≤ 1 →
      IntervalFamilyPriceOn D i C₀ k₀ → ScalarNearBandOn D i far Cv →
      HeightBandGeometryOn D I v Cv → NearStationarityData D i far F P →
      MeasurableSet J ∧
      (∀ p ∈ I \ (curvatureSelection D I H ∪ J), |imageMultiplier D p-1| ≤ D.ρ/4) ∧
      D.ρ*integratedVariance D (scalarTestMeasure D J) ≤
        4*F*r^5/v+168*F^2*pressureBudget D.N*A^(-(3/2000:ℝ)) := by
  obtain ⟨C,hC,price⟩ := actualHeightPrice hC₀ hk₀ hCv
  refine ⟨C,hC,?_⟩
  intro D i far F P A r H v I J hβ hρ hρv hv hF hFL hSmall hFamily hNear hGeo hData
  have hr := radius_pos D.positiveSize
  have hR := (sq_pos_of_pos hr).trans_le hρ
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hv₀ := Geometry.bandValue_pos D i
  let S := integratedVariance D (scalarTestMeasure D J)
  let e := scalarPrimitiveError D P J
  let M := clockMass D.N D.β D.ρ
  let B := pressureBudget D.N
  let X := D.ρ*S/B
  have hF₀ := zero_lt_one.trans_le hF
  have hS : 0 ≤ S := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have he : 0 ≤ e := integral_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ scalarPrimitiveBV P := add_nonneg
    (Real.sSup_nonneg (by rintro _ ⟨p,rfl⟩; exact abs_nonneg (P p))) ENNReal.toReal_nonneg
  have hM₀ : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hR)
  have hB : 0 < B := pow_pos hr 4
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hR.le hS) hB.le
  have hF' : 1 ≤ 2*F := by linarith only [hF]
  have hPrim := hData.primitive.trans
    (mul_le_mul_of_nonneg_right (show F ≤ 2*F by linarith only [hF]) (Real.rpow_nonneg hM₀.le _))
  have hRel : D.ρ = r^2*A := by
    change _ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
  have hRoot : Real.sqrt D.ρ ≤ H := by
    rw [hRel, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  obtain ⟨parts,hJoin,hParts,_,_,_,hGap⟩ := actualHeightGeometry hH hR hv₀ hCv hNear.1 hGeo
  have hJ : MeasurableSet J := by
    change MeasurableSet (signedHeightTest D (scalarNearBand D i far) H D.ρ)
    rw [← hJoin]
    exact MeasurableSet.biUnion (List.finite_toSet _).countable fun U hU => (hParts U hU).1
  have hJSub : J ⊆ I := fun _ h => h.1.1
  have hJCurv : ∀ p ∈ J, |rightCurvature D p| ≤ 2*H := fun p hp =>
    (curvatureSelection_receipt hCv hH hNear).2 p hp.1
  obtain ⟨hInt,hE⟩ := hData.error J (2*H) hJ (by positivity) hJSub hJCurv
  refine ⟨hJ,hGap,?_⟩
  by_cases hv₁ : v ≤ 1
  swap
  · have hJ0 : J = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      obtain ⟨q,hq,_⟩ := hJSub hp
      exact hv₁ hq.1.1
    have hLeak : 0 ≤ 4*F*r^5/v := by positivity
    have hAdd : 0 ≤ 168*F^2*B*A^(-(3/2000:ℝ)) := by positivity
    change D.ρ*integratedVariance D (scalarTestMeasure D J) ≤ _
    simp only [hJ0,scalarTestMeasure,preimage_empty,empty_inter,Measure.restrict_empty,
      integratedVariance,integral_zero_measure,mul_zero]
    exact add_nonneg hLeak hAdd
  have hRoot' : Real.sqrt D.ρ ≤ (25+40*Cv)*H := hRoot.trans
    (le_mul_of_one_le_left hH.le (by linarith only [hCv]))
  obtain ⟨_,_,hPrice⟩ := price D i far H D.ρ P hR hv₁ hR hρv hRoot' hNear hGeo hInt
    hData.bounded hData.variation hFamily
  have hMeasP : S ≤ (2*F)*
      ((1+v/Real.sqrt D.ρ+v/(H/2))/(M*v)+M^(-(2/3:ℝ))*
        (D.ρ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(scalarPrimitiveBV P/D.ρ)^(2/3:ℝ))) := by
    refine hPrice.trans ?_
    have hCount : v/H ≤ v/(H/2) := div_le_div_of_nonneg_left hv₀.le (by positivity)
      (by linarith only [hH])
    have hMain : C*logSize D.N^k₀ ≤ 2*F := hFL.trans (by linarith only [hF])
    have hLog : 0 ≤ logSize D.N := by
      unfold logSize
      have hN : 1 ≤ (2:ℝ)+(D.N:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) D.N]
      linarith only [Real.log_nonneg hN]
    have hCLog : 0 ≤ C*logSize D.N^k₀ := by
      exact mul_nonneg hC.le (Real.rpow_nonneg hLog _)
    change C*logSize D.N^k₀*((1+v/Real.sqrt D.ρ+v/H)/(M*v)+M^(-(2/3:ℝ))*
      (D.ρ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(scalarPrimitiveBV P/D.ρ)^(2/3:ℝ))) ≤ _
    gcongr
  have hFeedback : H*S/r^3 = A^(-(1/50:ℝ))*X := by
    dsimp only [X,B,pressureBudget,H]
    change r*A^(49/50:ℝ)*S/r^3 = A^(-(1/50:ℝ))*(D.ρ*S/r^4)
    conv_rhs => rw [hRel]
    rw [show (49/50:ℝ) = -(1/50)+1 by norm_num,Real.rpow_add hA₀,Real.rpow_one]
    field_simp
  have hStat : e/r^3 ≤ (2*F)*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*X + A^(-(10:ℝ))) := by
    calc
      _ ≤ F*(r^3*A^(-(7/1000:ℝ))+(2*H)*S)/r^3 := div_le_div_of_nonneg_right hE (pow_nonneg hr.le _)
      _ = F*(A^(-(7/1000:ℝ))+2*(A^(-(1/50:ℝ))*X)) := by
        rw [mul_div_assoc,add_div]
        have h₁ : r^3*A^(-(7/1000:ℝ))/r^3 = A^(-(7/1000:ℝ)) := by
          rw [mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
        rw [h₁,show (2*H)*S/r^3=2*(H*S/r^3) by ring,hFeedback]
      _ ≤ _ := by
        have hP : 0 ≤ A^(-(7/1000:ℝ)) := Real.rpow_nonneg hA₀.le _
        have hP' : 0 ≤ A^(-(10:ℝ)) := Real.rpow_nonneg hA₀.le _
        nlinarith only [mul_nonneg hF₀.le hP,mul_nonneg hF₀.le hP']
  have hPrice' := heightTest_absorption hβ hρ (i := i) (j := 0) J hF' hSmall hv hPrim hK
    (by simpa only [pow_zero,one_pow,mul_one] using hMeasP)
    (by simpa only [pow_zero,one_pow,mul_one] using hStat)
  simpa only [pow_zero,Real.one_rpow,mul_one] using hPrice'.trans_eq (by ring)

end
end SKSharp
