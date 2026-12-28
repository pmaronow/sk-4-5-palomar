module
public import UReleaseTagged
import all UNativeFarGeometry
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper

namespace SKSharp
noncomputable section

open private middleWidthBudget_eq from UNativeFarGeometry
open private radius_rpow from UFarActual

private theorem betaClock_rpow (D : Trial) :
    D.β^(4/3:ℝ)*(clockMass D.N D.β D.ρ)^(-(2/3:ℝ)) =
      (D.N:ℝ)^(-(2/3:ℝ))*D.ρ^(-(2/3:ℝ)) := by
  have hB := D.positiveBeta
  have hB' : D.β^(4/3:ℝ)*(D.β^2)^(-(2/3:ℝ)) = 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hB.le,← Real.rpow_add hB]
    norm_num
  unfold clockMass fieldSpeed
  rw [Real.mul_rpow (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1),
    Real.mul_rpow (sq_nonneg _) D.timeRange.1]
  linear_combination ((D.N:ℝ)^(-(2/3:ℝ))*D.ρ^(-(2/3:ℝ)))*hB'

theorem pressureOverTime_le_base (D : Trial) (hρ : hardStart D.N ≤ D.ρ) :
    pressureBudget D.N/D.ρ ≤ D.β^(4/3:ℝ)*baseDefect D.N D.β D.ρ := by
  have hρ₀ := (pow_pos (radius_pos D.positiveSize) 2).trans_le hρ
  have hN := Nat.cast_pos (α:=ℝ).mpr D.positiveSize
  apply (div_le_iff₀ hρ₀).2
  rw [baseDefect,betaClock_rpow]
  have he : (D.N:ℝ)^(-(2/3:ℝ))*D.ρ^(-(2/3:ℝ))*D.ρ =
      (D.N:ℝ)^(-(2/3:ℝ))*D.ρ^(1/3:ℝ) := by
    rw [mul_assoc,show D.ρ^(-(2/3:ℝ))*D.ρ = D.ρ^(-(2/3:ℝ))*D.ρ^(1:ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hρ₀]
    norm_num
  rw [he]
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg (radius_pos D.positiveSize).le 2)
    hρ (show (0:ℝ) ≤ 1/3 by norm_num)) (Real.rpow_nonneg hN.le (-(2/3:ℝ)))
  refine (le_of_eq ?_).trans h
  change (radius D.N)^4 = (D.N:ℝ)^(-(2/3:ℝ))*((radius D.N)^2)^(1/3:ℝ)
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (radius_pos D.positiveSize).le,
    radius_rpow D.positiveSize,radius_rpow D.positiveSize,← Real.rpow_add hN]
  norm_num

private theorem sizePenalty_le_base (D : Trial) (hρ : 0 < D.ρ) :
    (D.N:ℝ)⁻¹^2 ≤ D.β^(4/3:ℝ)*baseDefect D.N D.β D.ρ := by
  have hN : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hN₀ := zero_lt_one.trans_le hN
  have hρ' : 1 ≤ D.ρ^(-(2/3:ℝ)) := by
    simpa only [Real.one_rpow] using (Real.rpow_le_rpow_of_nonpos hρ D.timeRange.2
      (by norm_num : -(2/3:ℝ) ≤ 0))
  rw [baseDefect,betaClock_rpow]
  calc
    _ = (D.N:ℝ)^(-(2:ℝ)) := by
      rw [← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul hN₀.le]
      norm_num
    _ ≤ (D.N:ℝ)^(-(2/3:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    _ ≤ _ := le_mul_of_one_le_right (Real.rpow_nonneg hN₀.le _) hρ'

theorem nativeMiddleBudget {β : ℝ} (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : Constants β, B ≤ K.defectFactor →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Trial) (hDB : D.β = β),
        SectionFive D (hDB.symm ▸ K) .middle →
        let M := clockMass D.N D.β D.ρ
        paddedDefect D ≤ C*M^(-(2/3:ℝ)) ∧
        comparisonWidth D .middle 1 1 ≤ C*logSize D.N*M^(-(2/15:ℝ)) ∧
        ∀ η : Measure Level, η ≤ freeMeasure D →
          D.ρ*(∫ q, |expectedSelfOverlap D q-(q:ℝ)| ∂η) ≤
            D.ρ*rampWeight D.N*Real.sqrt (η.real univ) := by
  let rel := nativeFarInputs
  obtain ⟨Cd,hCd,getDef⟩ := rel.middle.2.1 β hβ
  obtain ⟨_,_,W,_,Bw,_,_,hW,_,hBw,_,getWidth⟩ := rel.width β hβ
  let B := max Cd Bw
  refine ⟨B,hCd.trans_le (le_max_left _ _),?_⟩
  intro K hK
  let w := W*(K.defectFactor*(Cd+β^(4/3:ℝ)))^(1/5:ℝ)
  have hβp : 0 ≤ β^(4/3:ℝ) := Real.rpow_nonneg (zero_le_one.trans hβ.le) _
  have hCoef : 0 ≤ K.defectFactor*(Cd+β^(4/3:ℝ)) :=
    mul_nonneg K.positive.2.2.2.2.2.2.2.2.1.le (add_nonneg hCd.le hβp)
  have hw : 0 ≤ w := mul_nonneg hW.le (Real.rpow_nonneg hCoef _)
  let C := 1+Cd+β^(4/3:ℝ)+w
  have hC : 1 ≤ C := by unfold C; linarith only [hCd,hβp,hw]
  refine ⟨C,hC,?_⟩
  intro D hDB hFive
  let K' : Constants D.β := hDB.symm ▸ K
  have hK' : K'.defectFactor = K.defectFactor := by unfold K'; cases hDB; rfl
  let M := clockMass D.N D.β D.ρ
  have hSt : Standing K' D.N := hFive.2.2.1
  have hWin := hFive.2.2.2.1
  have hs : D.s = scheduledFloor D.N D.β := hFive.2.2.2.2.1
  have hρ := hSt.2.2.2.1.le.trans hWin.1
  have hρ₀ := (pow_pos (radius_pos D.positiveSize) 2).trans_le hρ
  have hM₀ : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ₀)
  have hMw := (Real.rpow_nonneg hM₀.le (-(2/3:ℝ)))
  have hMiddle : MiddleWindow D K' := ⟨hSt,hs,hWin⟩
  have hCd' : Cd ≤ K'.defectFactor := (le_max_left _ _).trans (hK.trans_eq hK'.symm)
  have hBw' : Bw ≤ K'.defectFactor := (le_max_right _ _).trans (hK.trans_eq hK'.symm)
  have hPair := (getDef D K' hDB hCd' hMiddle hFive.2.2.2.2).2.1
  have hEx : 0 ≤ scalarExcess β D.profile.val := by
    rw [scalarExcess,← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal _ _ _)
  unfold baseDefect at hPair
  rw [← hDB] at hEx hPair
  have hD : defect D ≤ Cd*M^(-(2/3:ℝ)) := by linarith only [hPair,hEx]
  have hN := sizePenalty_le_base D hρ₀
  have hP := pressureOverTime_le_base D hρ
  unfold baseDefect at hN hP
  rw [show clockMass D.N D.β D.ρ = M from rfl,hDB] at hN hP
  have hbC : Cd+β^(4/3:ℝ) ≤ C := by unfold C; linarith only [hw]
  have hDsum : paddedDefect D ≤ C*M^(-(2/3:ℝ)) := by
    refine (add_le_add hD hN).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hbC hMw
  have hWidthRaw := ((getWidth D K' hDB .middle hFive).2.2.2.1 rfl).2 hBw'
  have hScale : uninflatedWidth D ≤
      W*(K.defectFactor*(Cd+β^(4/3:ℝ)))^(1/5:ℝ)*M^(-(2/15:ℝ)) := by
    rw [middleWidthBudget_eq D K' hρ₀,hK'] at hWidthRaw
    refine hWidthRaw.trans ?_
    have hPos : 0 ≤ pressureBudget D.N/D.ρ+defect D := add_nonneg
      (div_nonneg (by unfold pressureBudget; positivity) hρ₀.le)
      (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
        D.s D.β (oldTime D) (oldTimeBound D))
    have hSum : pressureBudget D.N/D.ρ+defect D ≤ (Cd+β^(4/3:ℝ))*M^(-(2/3:ℝ)) := by
      rw [add_mul]
      exact (add_le_add hP hD).trans_eq (by ring)
    have hh := Real.rpow_le_rpow (mul_nonneg K.positive.2.2.2.2.2.2.2.2.1.le hPos)
      (mul_le_mul_of_nonneg_left hSum K.positive.2.2.2.2.2.2.2.2.1.le) (by norm_num : (0:ℝ) ≤ 1/5)
    apply (mul_le_mul_of_nonneg_left hh hW.le).trans_eq
    rw [← mul_assoc,Real.mul_rpow hCoef hMw,← Real.rpow_mul hM₀.le]
    norm_num
    ring
  have hC' : W*(K.defectFactor*(Cd+β^(4/3:ℝ)))^(1/5:ℝ) ≤ C := by
    change w ≤ C
    unfold C
    linarith only [hCd,hβp]
  have hLog : 0 ≤ logSize D.N := by
    unfold logSize
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) D.N]))
  have hWidth : comparisonWidth D .middle 1 1 ≤ C*logSize D.N*M^(-(2/15:ℝ)) := by
    simp only [comparisonWidth,one_mul,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left (hScale.trans (mul_le_mul_of_nonneg_right hC'
      (Real.rpow_nonneg hM₀.le _))) hLog).trans_eq (by ring)
  obtain ⟨μ,ho,hp⟩ := hFive.2.2.2.2.2
  have hFixed := (rel.middle.1.2.2 D K' μ hFive.1 hMiddle ho hp).1
  exact ⟨hDsum,hWidth,hFixed.2.2.2.2⟩

end
end SKSharp
