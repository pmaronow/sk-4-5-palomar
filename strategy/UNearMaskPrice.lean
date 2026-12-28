module
public import UNearMaskReceipts

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

structure NearStationarityData (D : Trial) (i : ℕ) (far F : ℝ) (P : Level → ℝ) : Prop where
  measurable : Measurable P
  bounded : BddAbove (range fun p => |P p|)
  variation : eVariationOn P univ < ⊤
  primitive : scalarPrimitiveBV P ≤ F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ))
  error : ∀ (J : Set Level) (b : ℝ), MeasurableSet J → 0 ≤ b →
    J ⊆ scalarNearBand D i far → (∀ p ∈ J, |rightCurvature D p| ≤ b) →
    let A := D.ρ/hardStart D.N
    let M := scalarTestMeasure D J
    Integrable (fun q => |scalarDisplacement D (varianceMap D q)-P (varianceMap D q)|) M ∧
      scalarPrimitiveError D P J ≤
        F*((radius D.N)^3*A^(-(7/1000:ℝ)) + b*integratedVariance D M)

theorem nearCurvature_mask_price {C₀ k₀ Cv : ℝ} (hC₀ : 0 < C₀) (hk₀ : 0 ≤ k₀) (hCv : 0 < Cv) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ {D : Trial} {i : ℕ} {far F : ℝ} {P : Level → ℝ},
      let A := D.ρ/hardStart D.N
      let H := radius D.N*A^(49/50:ℝ)
      let I := scalarNearBand D i far
      1 < D.β → hardStart D.N ≤ D.ρ → 1 ≤ F → C*logSize D.N^k ≤ F →
      5*(3*F)^2*A^(-(3/2000:ℝ)) ≤ 1 →
      IntervalFamilyPriceOn D i C₀ k₀ → ScalarNearBandOn D i far Cv →
      NearStationarityData D i far F P →
      D.ρ*integratedVariance D (scalarTestMeasure D (curvatureSelection D I H)) ≤
        (270*F^2)/(1-(2:ℝ)^(-(1/9:ℝ)))*pressureBudget D.N*A^(-(3/2000:ℝ)) := by
  obtain ⟨C,hC,k,hk,price⟩ := W.K_IV_5_3b_76e5208c93e2.main
    (curvatureCutsDyadicCurvatureLegs_of_deps curvatureCutsVariationThresholdMesh_of_deps)
    W.K_IV_5_3a_d17556354b24.main C₀ k₀ Cv hC₀ hk₀ hCv
  refine ⟨C,k,hC,hk,?_⟩
  intro D i far F P A H I hβ hρ hF hFL hSmall hFamily hNear hStation
  let r := radius D.N
  let B := pressureBudget D.N
  have hr := radius_pos D.positiveSize
  have hR := (sq_pos_of_pos hr).trans_le hρ
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hF₀ : 0 ≤ F := zero_le_one.trans hF
  have hF₁ : 1 ≤ 3*F := by linarith only [hF]
  have hF₃ : F ≤ 3*F := by linarith only [hF]
  have hM : 0 < clockMass D.N D.β D.ρ :=
    mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hR)
  have hPrim := hStation.primitive.trans
    (mul_le_mul_of_nonneg_right hF₃ (Real.rpow_nonneg hM.le _))
  have hB : 0 < B := pow_pos hr 4
  have hGeom : 0 < 1-(2:ℝ)^(-(1/9:ℝ)) := sub_pos.2
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  by_cases hI : I.Nonempty
  swap
  · have hEmpty : curvatureSelection D I H = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro p hp
      obtain ⟨_, hp, _⟩ := hp
      have hpi : p ∈ I := hp.1
      exact hI ⟨p,hpi⟩
    have hAdec := Real.rpow_nonneg hA₀.le (-(3/2000:ℝ))
    change D.ρ*integratedVariance D (scalarTestMeasure D _) ≤ 270*F^2/_*B*_
    simp only [hEmpty,scalarTestMeasure,preimage_empty,empty_inter,Measure.restrict_empty,
      integratedVariance,integral_zero_measure,mul_zero]
    positivity
  have hEach (j : ℕ) :
      let Z := (2:ℝ)^j
      let b := H*Z
      let J := testedVariationUnion D I b
      D.ρ*integratedVariance D (scalarTestMeasure D J) ≤
        (270*F^2*B*A^(-(3/2000:ℝ)))*Z^(-(1/9:ℝ)) := by
    intro Z b J
    let M := clockMass D.N D.β D.ρ
    let e := scalarPrimitiveError D P J
    let S := integratedVariance D (scalarTestMeasure D J)
    let X := D.ρ*S/B
    have hZ : 0 < Z := pow_pos (by norm_num) _
    have hb : 0 < b := mul_pos hH hZ
    have hS : 0 ≤ S := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hX : 0 ≤ X := div_nonneg (mul_nonneg hR.le hS) hB.le
    obtain ⟨hJ,hSub,hPoint⟩ := curvatureTest_receipt hCv hb hNear
    have hEr := (hStation.error J (9*b/4) hJ (by positivity) hSub hPoint).2
    have hBudget : b*S/r^3 = A^(-(1/50:ℝ))*Z*X := by
      have hRel : D.ρ = r^2*A := by
        change _ = r^2*(D.ρ/r^2)
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
      dsimp only [X,B,pressureBudget,b,H]
      change r*A^(49/50:ℝ)*Z*S/r^3 = A^(-(1/50:ℝ))*Z*(D.ρ*S/r^4)
      rw [hRel,show (49/50:ℝ) = -(1/50)+1 by norm_num,Real.rpow_add hA₀,Real.rpow_one]
      field_simp
    have hE : e/r^3 ≤ (3*F)*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X +
        A^(-(10:ℝ))*Z^2) := by
      have hr₃ := pow_pos hr 3
      calc
        _ ≤ F*(r^3*A^(-(7/1000:ℝ))+(9*b/4)*S)/r^3 := div_le_div_of_nonneg_right hEr hr₃.le
        _ = F*(A^(-(7/1000:ℝ))+9/4*(A^(-(1/50:ℝ))*Z*X)) := by
          rw [mul_div_assoc,add_div]
          have hh : r^3*A^(-(7/1000:ℝ))/r^3 = A^(-(7/1000:ℝ)) := by
            rw [mul_comm, mul_div_cancel_right₀ _ hr₃.ne']
          have hh' : (9*b/4)*S/r^3 = 9/4*(b*S/r^3) := by ring
          rw [hh,hh',hBudget]
        _ ≤ _ := by
          have hAdd : 0 ≤ A^(-(7/1000:ℝ)) := Real.rpow_nonneg hA₀.le _
          have hAdd' : 0 ≤ A^(-(1/50:ℝ))*Z*X := by positivity
          have hAdd'' : 0 ≤ A^(-(10:ℝ))*Z^2 := by positivity
          nlinarith only [mul_nonneg hF₀ hAdd,mul_nonneg hF₀ hAdd',mul_nonneg hF₀ hAdd'']
    have hP := (price D i far b P hR hb hFamily hNear hStation.measurable hStation.bounded
      hStation.variation).2
    have hP' := hP.trans (mul_le_mul_of_nonneg_right (hFL.trans hF₃)
      (by
        have he : 0 ≤ e := integral_nonneg fun _ => abs_nonneg _
        have hv : 0 ≤ bandValue D.s i := (Geometry.bandValue_pos D i).le
        have hK : 0 ≤ scalarPrimitiveBV P := add_nonneg
          (Real.sSup_nonneg (by rintro _ ⟨p,rfl⟩; exact abs_nonneg (P p))) ENNReal.toReal_nonneg
        change 0 ≤ (M*b)⁻¹ + M^(-(2/3:ℝ))*
          ((bandValue D.s i)^(1/6:ℝ)*e^(1/6:ℝ)/Real.sqrt b +
            (scalarPrimitiveBV P)^(1/3:ℝ)*b^(-(2/3:ℝ)))
        positivity))
    have h := actualCurvatureShellPrice hβ hρ (j := j) (far := far) (P := P) hF₁
      hSmall hI hPrim hP' hE
    exact h.trans_eq (by ring)
  have hW : 0 ≤ 270*F^2*B*A^(-(3/2000:ℝ)) := by positivity
  have h := actualCurvatureRemoval hR hH hCv hNear hW (fun j => by
    simpa only [mul_comm ((2:ℝ)^j) H] using hEach j)
  exact h.trans_eq (by ring)

end
end SKSharp
