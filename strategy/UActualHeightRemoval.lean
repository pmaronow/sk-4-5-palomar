module
public import UActualHeightGeometry
public import UHeightPowers
public import UHeightBalance
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open private farClockMass from UFarActual

theorem actualHeightPrice
    {C₀ k Cv : ℝ} (hC₀ : 0 < C₀) (hk : 0 ≤ k) (hCv : 0 < Cv) :
    ∃ C > (0:ℝ), ∀ (D : Trial) (i : ℕ) (far H ξ : ℝ) (P : Level → ℝ),
      let I := scalarNearBand D i far
      let v := bandValue D.s i
      let B := 25+40*Cv
      let J := signedHeightTest D I H ξ
      let M := clockMass D.N D.β D.ρ
      let e := scalarPrimitiveError D P J
      0 < D.ρ → v ≤ 1 → 0 < ξ → ξ ≤ B*v → Real.sqrt ξ ≤ B*H →
      ScalarNearBandOn D i far Cv → HeightBandGeometryOn D I v Cv →
      Integrable (fun q => |scalarDisplacement D (varianceMap D q)-P (varianceMap D q)|)
        (scalarTestMeasure D J) →
      BddAbove (range fun p => |P p|) → eVariationOn P univ < ⊤ →
      IntervalFamilyPriceOn D i C₀ k →
      MeasurableSet J ∧
      (∀ p ∈ I \ (curvatureSelection D I H ∪ J), |imageMultiplier D p-1| ≤ ξ/4) ∧
      integratedVariance D (scalarTestMeasure D J) ≤ C*logSize D.N^k*
        ((1+v/Real.sqrt ξ+v/H)/(M*v)+M^(-(2/3:ℝ))*
          (ξ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(scalarPrimitiveBV P/ξ)^(2/3:ℝ))) := by
  let B := 25+40*Cv
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨C,hC,get⟩ := heightBalanceOnParts C₀ k B hC₀ hk hB
  have hB' : Cv ≤ B := by dsimp [B]; linarith only [hCv]

  refine ⟨C,hC,?_⟩
  intro D i far H ξ P I v B' J M e hρ hv1 hξ hξv hξH hNear hHeight hI hPb hPv hPrice
  have hH := pos_of_mul_pos_right ((Real.sqrt_pos.2 hξ).trans_le hξH) hB.le
  have hv := Geometry.bandValue_pos D i
  obtain ⟨parts,hEq,hParts,hOrd,hN,hSlope,hGap⟩ :=
    actualHeightGeometry hH hξ hv hCv hNear.1 hHeight
  have hMeas : MeasurableSet J := by
    change MeasurableSet (signedHeightTest D I H ξ)
    rw [← hEq]
    exact MeasurableSet.biUnion (List.finite_toSet _).countable fun A hA => (hParts A hA).1
  have hUnion : (⋃ U ∈ parts, U) = J := hEq
  have hLarge : HeightBandGeometryOn D I v B := by
    refine ⟨hHeight.1,hHeight.2.1,?_,hHeight.2.2.2.1,?_,hHeight.2.2.2.2.2⟩
    · exact hHeight.2.2.1.trans (mul_le_mul_of_nonneg_right hB' hv.le)
    · exact hHeight.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hB' hv.le)
  have hN' : (parts.length : ℝ) ≤ B*(1+v/H+v/Real.sqrt ξ) := hN
  have hp := get D i far H ξ parts P hρ hξ hv1 hξv hξH hNear.2.1 hNear.2.2.1 hLarge
    hParts hOrd hN' hSlope hNear.2.2.2.2.1 (physicalTraceDecompositionV3 D hρ).varianceIntegrable
    (by rwa [hUnion]) hPb hPv hPrice
  refine ⟨hMeas,hGap,?_⟩
  rwa [hUnion] at hp

theorem heightTest_absorption {D : Trial} (hβ : 1 < D.β) (hρ : hardStart D.N ≤ D.ρ)
    {i j : ℕ} {F : ℝ} {P : Level → ℝ} (J : Set Level) (hF : 1 ≤ F)
    (hSmall : 7*F^2*(D.ρ/hardStart D.N)^(-(3/2000:ℝ)) ≤ 1)
    (hv : (D.ρ/hardStart D.N)^(-(501/500:ℝ)) ≤ bandValue D.s i)
    (hPrimitive : scalarPrimitiveBV P ≤ F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)))
    (hK : 0 ≤ scalarPrimitiveBV P)
    (hMeasure :
      let A := D.ρ/hardStart D.N
      let H := radius D.N*A^(49/50:ℝ)*(2:ℝ)^j/2
      let ξ := D.ρ*((2:ℝ)^j)^2
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let e := scalarPrimitiveError D P J
      integratedVariance D (scalarTestMeasure D J) ≤ F*
        ((1+v/Real.sqrt ξ+v/H)/(M*v)+M^(-(2/3:ℝ))*
          (ξ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(scalarPrimitiveBV P/ξ)^(2/3:ℝ))))
    (hStationarity :
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let Z := (2:ℝ)^j
      let X := D.ρ*integratedVariance D (scalarTestMeasure D J)/pressureBudget D.N
      scalarPrimitiveError D P J/r^3 ≤
        F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    let A := D.ρ/hardStart D.N
    D.ρ*integratedVariance D (scalarTestMeasure D J) ≤
      2*F*(radius D.N)^5/bandValue D.s i+
        42*F^2*pressureBudget D.N*A^(-(3/2000:ℝ))*((2:ℝ)^j)^(-(1/9:ℝ)) := by
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let Z := (2:ℝ)^j
  let S := integratedVariance D (scalarTestMeasure D J)
  let B := pressureBudget D.N
  let v := bandValue D.s i
  let R := F*r/v
  let X := D.ρ*S/B
  let W := 7*F^2*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))
  have hr := radius_pos D.positiveSize
  have hR : 0 < D.ρ := (pow_pos hr 2).trans_le hρ
  have hB : 0 < B := pow_pos hr 4
  have hv₀ := Geometry.bandValue_pos D i
  have hA : 1 ≤ A := (one_le_div (pow_pos hr 2)).mpr hρ
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hB₀ : B = r^4 := rfl
  have hF₀ := zero_le_one.trans hF
  have hS : 0 ≤ S := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hX : 0 ≤ X := div_nonneg (mul_nonneg hR.le hS) hB.le
  have hρA : r^2*A = D.ρ := by
    change r^2*(D.ρ/r^2) = D.ρ
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show r ≠ 0 from hr.ne'))
  have hE : 0 ≤ scalarPrimitiveError D P J := integral_nonneg fun _ => abs_nonneg _
  have hClock : r^(-(3:ℝ))*A ≤ clockMass D.N D.β D.ρ :=
    farClockMass D.positiveSize hβ hR
  have hp := nearHeightPhysicalLedger hr hA hZ hX hF hE hK hClock hv hPrimitive hStationarity
  rw [hρA] at hp
  have hPrice : X ≤ R+W*(1+X^(2/9:ℝ)) := by
    change D.ρ*S/B ≤ _
    apply (div_le_iff₀ hB).2
    change D.ρ*S ≤ _
    calc
      _ ≤ F*(_ : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hMeasure hR.le
        exact h.trans_eq (by ring)
      _ ≤ F*(r^5/v+7*F*r^4*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))*(1+X^(2/9:ℝ))) :=
        mul_le_mul_of_nonneg_left hp hF₀
      _ = (R+W*(1+X^(2/9:ℝ)))*B := by
        dsimp [R,W]
        rw [hB₀]
        ring
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hW₁ : W ≤ 1 := by
    dsimp [W]
    exact (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hZ
      (by norm_num))).trans hSmall
  have hRes := nearVariance_absorb (div_nonneg (mul_nonneg hF₀ hr.le) hv₀.le) hW hX hPrice
  have hPow : (2*W)^(9/7:ℝ) ≤ 4*W := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hW]
    have ht : (2:ℝ)^(9/7:ℝ) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (9/7:ℝ) ≤ 2)
      norm_num [Real.rpow_two] at h
      exact h
    exact mul_le_mul ht (Real.rpow_le_self_of_le_one hW hW₁ (by norm_num))
      (Real.rpow_nonneg hW _) (by norm_num)
  have hRes' : X ≤ 2*R+6*W := by linarith only [hRes,hPow]
  have hFin := mul_le_mul_of_nonneg_right hRes' hB.le
  dsimp [X] at hFin
  rw [div_mul_cancel₀ _ hB.ne'] at hFin
  calc
    _ ≤ (2*R+6*W)*B := hFin
    _ = _ := by
      change (2*R+6*W)*B = 2*F*r^5/v+42*F^2*B*A^(-(3/2000:ℝ))*Z^(-(1/9:ℝ))
      dsimp [R,W]
      rw [hB₀]
      ring

theorem actualHeightShellPrice {D : Trial} (hβ : 1 < D.β) (hρ : hardStart D.N ≤ D.ρ)
    {i j : ℕ} {far F : ℝ} {P : Level → ℝ} (hF : 1 ≤ F)
    (hSmall : 7*F^2*(D.ρ/hardStart D.N)^(-(3/2000:ℝ)) ≤ 1)
    (hv : (D.ρ/hardStart D.N)^(-(501/500:ℝ)) ≤ bandValue D.s i)
    (hPrimitive : scalarPrimitiveBV P ≤ F*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)))
    (hK : 0 ≤ scalarPrimitiveBV P)
    (hMeasure :
      let A := D.ρ/hardStart D.N
      let H := radius D.N*A^(49/50:ℝ)*(2:ℝ)^j/2
      let ξ := D.ρ*((2:ℝ)^j)^2
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      let J := signedHeightTest D (scalarNearBand D i far) H ξ
      let e := scalarPrimitiveError D P J
      integratedVariance D (scalarTestMeasure D J) ≤ F*
        ((1+v/Real.sqrt ξ+v/H)/(M*v)+M^(-(2/3:ℝ))*
          (ξ^(-(1/3:ℝ))*e^(2/9:ℝ)+v^(-(1/3:ℝ))*(scalarPrimitiveBV P/ξ)^(2/3:ℝ))))
    (hStationarity :
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let Z := (2:ℝ)^j
      let J := signedHeightTest D (scalarNearBand D i far) (r*A^(49/50:ℝ)*Z/2) (D.ρ*Z^2)
      let X := D.ρ*integratedVariance D (scalarTestMeasure D J)/pressureBudget D.N
      scalarPrimitiveError D P J/r^3 ≤
        F*(A^(-(7/1000:ℝ)) + A^(-(1/50:ℝ))*Z*X + A^(-(10:ℝ))*Z^2)) :
    let A := D.ρ/hardStart D.N
    let J := signedHeightTest D (scalarNearBand D i far) (radius D.N*A^(49/50:ℝ)*(2:ℝ)^j/2)
      (D.ρ*((2:ℝ)^j)^2)
    D.ρ*integratedVariance D (scalarTestMeasure D J) ≤
      2*F*(radius D.N)^5/bandValue D.s i+
        42*F^2*pressureBudget D.N*A^(-(3/2000:ℝ))*((2:ℝ)^j)^(-(1/9:ℝ)) :=
  heightTest_absorption hβ hρ _ hF hSmall hv hPrimitive hK hMeasure hStationarity

end
end SKSharp
