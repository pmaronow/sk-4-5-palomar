module
public import UNearBalance
public import UActualNearGeometry
public import SKUpper.W.K_IV_5_1_11b0f04596b3.Main
public import SKUpper.W.K_IV_5_2_6ec23ba6e0b3.Main
public import SKUpper.W.K_IV_5_3a_d17556354b24.Main
public import SKUpper.W.K_IV_5_3b_76e5208c93e2.Main
import all UFarActual
import all UFarSummation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal

namespace SKSharp
noncomputable section

open private farClockMass from UFarActual
open private farVariance_union_finset from UFarSummation

private theorem nearVariance_absorb_small {W X : ℝ} (hW : W ∈ Icc (0:ℝ) 1)
    (hX : 0 ≤ X) (h : X ≤ W*(1+X^(2/9:ℝ))) : X ≤ 6*W := by
  have hAbs := nearVariance_absorb (R := 0) le_rfl hW.1 hX (by simpa using h)
  have hPow : (2*W)^(9/7:ℝ) ≤ 4*W := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hW.1]
    have hTwo : (2:ℝ)^(9/7:ℝ) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (9/7:ℝ) ≤ 2)
      norm_num [Real.rpow_two] at h
      exact h
    have hWP : W^(9/7:ℝ) ≤ W := Real.rpow_le_self_of_le_one hW.1 hW.2 (by norm_num)
    exact mul_le_mul hTwo hWP (Real.rpow_nonneg hW.1 _) (by norm_num)
  linarith only [hAbs,hPow]

theorem actualCurvatureShellPrice {D : Trial} (hβ : 1 < D.β) (hρ : hardStart D.N ≤ D.ρ)
    {i j : ℕ} {far F : ℝ} {P : Level → ℝ} (hF : 1 ≤ F)
    (hSmall : 5*F^2*(D.ρ/hardStart D.N)^(-(3/2000:ℝ)) ≤ 1)
    (hBand : (scalarNearBand D i far).Nonempty)
    (hPrimitive : scalarPrimitiveBV P ≤ F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)))
    (hMeasPrice :
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let A := D.ρ/hardStart D.N
      let b := radius D.N*A^(49/50:ℝ)*(2:ℝ)^j
      let J := testedVariationUnion D (scalarNearBand D i far) b
      let S := integratedVariance D (scalarTestMeasure D J)
      let e := scalarPrimitiveError D P J
      S ≤ F*((M*b)⁻¹ + M^(-(2/3:ℝ))*(v^(1/6:ℝ)*e^(1/6:ℝ)/Real.sqrt b +
        (scalarPrimitiveBV P)^(1/3:ℝ)*b^(-(2/3:ℝ)))))
    (hStationarity :
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let Z := (2:ℝ)^j
      let J := testedVariationUnion D (scalarNearBand D i far) (r*A^(49/50:ℝ)*Z)
      let S := integratedVariance D (scalarTestMeasure D J)
      let X := D.ρ*S/pressureBudget D.N
      scalarPrimitiveError D P J/r^3 ≤
        F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    let A := D.ρ/hardStart D.N
    let J := testedVariationUnion D (scalarNearBand D i far) (radius D.N*A^(49/50:ℝ)*(2:ℝ)^j)
    D.ρ*integratedVariance D (scalarTestMeasure D J) ≤
      30*F^2*pressureBudget D.N*A^(-(3/2000:ℝ))*((2:ℝ)^j)^(-(1/9:ℝ)) := by
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let Z := (2:ℝ)^j
  let b := r*A^(49/50:ℝ)*Z
  let J := testedVariationUnion D (scalarNearBand D i far) b
  let S := integratedVariance D (scalarTestMeasure D J)
  let B := pressureBudget D.N
  let X := D.ρ*S/B
  let W := 5*F^2*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))
  have hr := radius_pos D.positiveSize
  have hR : 0 < D.ρ := (pow_pos hr 2).trans_le hρ
  have hB : 0 < B := pow_pos hr 4
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hB₀ : B = r^4 := rfl
  have hS : 0 ≤ S := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hR.le hS) hB.le
  have hM := farClockMass D.positiveSize hβ hR
  have hv := (Geometry.bandValue_pos D i).le
  have hv₁ : bandValue D.s i ≤ 1 := by
    obtain ⟨_,⟨q,hq,_⟩⟩ := hBand
    exact hq.1.1
  have hBV : 0 ≤ scalarPrimitiveBV P := add_nonneg
    (Real.sSup_nonneg (by rintro _ ⟨q,rfl⟩; exact abs_nonneg (P q))) ENNReal.toReal_nonneg
  have he : 0 ≤ scalarPrimitiveError D P J := integral_nonneg fun _ => abs_nonneg _
  have hEq : r^2*A = D.ρ := mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')
  have hL := nearCurvaturePhysicalLedger hr hA hZ hX hF he hBV hM hv hv₁ hPrimitive hStationarity
  rw [hEq,← hB₀] at hL
  have hPaid : D.ρ*S ≤ F*(5*F*B*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hMeasPrice hR.le).trans ?_
    have h := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hF)
    dsimp [b,r,A,Z,J] at h ⊢
    linear_combination h
  have hXpaid : X ≤ W*(1+X^(2/9:ℝ)) := (div_le_iff₀ hB).2 (hPaid.trans_eq (by
    dsimp [W]
    ring))
  have hW : W ∈ Icc (0:ℝ) 1 := ⟨by dsimp [W]; positivity,
    (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hZ
      (by norm_num : -(1/9:ℝ) ≤ 0))).trans hSmall⟩
  have ho := (div_le_iff₀ hB).1 (nearVariance_absorb_small hW hX hXpaid)
  exact ho.trans_eq (by dsimp [W,B]; ring)

theorem actualCurvatureRemoval {D : Trial} (hρ : 0 < D.ρ) {i : ℕ} {far H C : ℝ}
    (hH : 0 < H) (hC : 0 < C) (hNear : ScalarNearBandOn D i far C) {W : ℝ} (hW : 0 ≤ W)
    (price : ∀ j : ℕ,
      let J := testedVariationUnion D (scalarNearBand D i far) ((2:ℝ)^j*H)
      D.ρ*integratedVariance D (scalarTestMeasure D J) ≤ W*((2:ℝ)^j)^(-(1/9:ℝ))) :
    D.ρ*integratedVariance D (scalarTestMeasure D (curvatureSelection D (scalarNearBand D i far) H)) ≤
      W/(1-(2:ℝ)^(-(1/9:ℝ))) := by
  let I := scalarNearBand D i far
  let J := fun j : ℕ => testedVariationUnion D I ((2:ℝ)^j*H)
  let X := fun j => varianceMap D ⁻¹' J j ∩ physicalInterior
  let Y := varianceMap D ⁻¹' curvatureSelection D I H ∩ physicalInterior
  obtain ⟨C₀,_,mesh⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps C hC
  obtain ⟨A,hMesh,_,hSub,_,_⟩ := mesh D I H (bandValue D.s i) hH (Geometry.bandValue_pos D i) hNear.1
  let T := A.activeHeights
  have hCover : Y ⊆ ⋃ j ∈ T, X j := by
    intro q hq
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hSub hq.1)
    refine Set.mem_iUnion₂.mpr ⟨j, (hMesh.2.1 j).mpr ⟨_,hj⟩,?_⟩
    exact ⟨hj,hq.2⟩
  have hInt := (physicalTraceDecompositionV3 D hρ).varianceIntegrable
  have hMono : integratedVariance D ((freeMeasure D).restrict Y) ≤
      integratedVariance D ((freeMeasure D).restrict (⋃ j ∈ T, X j)) :=
    integral_mono_measure (Measure.restrict_mono hCover le_rfl)
      (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hInt.restrict
  have hGeom : (2:ℝ)^(-(1/9:ℝ)) ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩
  have hPow (j : ℕ) : ((2:ℝ)^j)^(-(1/9:ℝ)) = ((2:ℝ)^(-(1/9:ℝ)))^j := by
    rw [←Real.rpow_natCast (2:ℝ) j,←Real.rpow_natCast _ j,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  calc
    _ ≤ D.ρ*(∑ j ∈ T, integratedVariance D ((freeMeasure D).restrict (X j))) :=
      mul_le_mul_of_nonneg_left (hMono.trans (farVariance_union_finset D hρ T X)) hρ.le
    _ ≤ ∑ j ∈ T, W*((2:ℝ)^(-(1/9:ℝ)))^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      exact (price j).trans_eq (by rw [hPow])
    _ = W*∑ j ∈ T, ((2:ℝ)^(-(1/9:ℝ)))^j := (Finset.mul_sum ..).symm
    _ ≤ W*∑' j : ℕ, ((2:ℝ)^(-(1/9:ℝ)))^j :=
      mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hGeom.1 hGeom.2).sum_le_tsum T
        (fun j _ => pow_nonneg hGeom.1 j)) hW
    _ = _ := by rw [tsum_geometric_of_lt_one hGeom.1 hGeom.2]; rfl

end
end SKSharp
