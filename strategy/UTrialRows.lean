module
public import UActualClock
public import SKUpper.MarkedAdapters.Blocks
import all SKUpper.MarkedAdapters.Blocks
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper SKUpper.Marked
open scoped NNReal

namespace SKSharp
noncomputable section

open private clockData_of_fixed_center_geometry from SKUpper.MarkedAdapters.Blocks

theorem rows_of_clockGeometry (D : Trial) (hClock : VarianceClockGeometry D) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) := by
  have h := clockData_of_fixed_center_geometry D hClock
  obtain ⟨hz,hm,⟨L,hL⟩,hform⟩ := h
  let c := fieldSpeed D.β D.ρ
  let d := scalarSpeed D
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg D.β) D.timeRange.1
  have ha := incidentVariance_nonneg D
  have hd : 0 ≤ d := add_nonneg hc ha
  let V := fun q : Level => (varianceMap D q : ℝ)
  have hV : Monotone V := fun _ _ h => hm h
  have lin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have lip : LipschitzWith (1*L) V := lin.comp hL
  have honest (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
      let f := fun q : Level => a * (q:ℝ) + b * V q
      f 0 = 0 ∧ Monotone f ∧ ∃ M : ℝ≥0, LipschitzWith M f := by
    refine ⟨by simp [V,hz],fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h a0)
      (mul_le_mul_of_nonneg_left (hV h) b0), ?_⟩
    exact ⟨_,((lipschitzWith_smul (β := ℝ) a).comp lin).add ((lipschitzWith_smul (β := ℝ) b).comp lip)⟩
  have floor : D.s ∈ Ioo (0:ℝ) 1 := ⟨D.floorRange.1,D.floorRange.2.trans_lt (by norm_num)⟩
  have oldBond : 0 ≤ D.β^2*oldTime D/(D.N:ℝ) := div_nonneg
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (Nat.cast_nonneg _)
  constructor
  · intro ζ
    refine ⟨floor,D.profile.property,?_,?_⟩
    · intro e
      dsimp only [twoProbeRow]
      split_ifs <;> first | exact oldBond | exact le_rfl
                          | exact div_nonneg (mul_nonneg (ζ 0).2.1 ha) (Nat.cast_nonneg _)
                          | exact div_nonneg (mul_nonneg (ζ 1).2.1 ha) (Nat.cast_nonneg _)
    · intro i
      have probe (z : Level) :
          let f := fun q : Level => c*(q:ℝ) + ((1-(z:ℝ))*incidentVariance D)*extendedMean D q
          f 0 = 0 ∧ Monotone f ∧ ∃ M : ℝ≥0, LipschitzWith M f := by
        have eqf : (fun q : Level => c*(q:ℝ) + ((1-(z:ℝ))*incidentVariance D)*extendedMean D q) =
            (fun q : Level => ((z:ℝ)*c)*(q:ℝ) + ((1-(z:ℝ))*d)*V q) := by
          funext q
          rw [mul_assoc (1-(z:ℝ)) d,show d*V q = _ from hform q]
          dsimp only [c]
          ring
        have hgood := honest ((z:ℝ)*c) ((1-(z:ℝ))*d)
          (mul_nonneg z.2.1 hc) (mul_nonneg (sub_nonneg.mpr z.2.2) hd)
        exact eqf.symm ▸ hgood
      dsimp only [twoProbeRow]
      split_ifs
      all_goals first | simpa [c] using honest c 0 hc le_rfl | exact probe (ζ 0) | exact probe (ζ 1)
  · intro θ
    refine ⟨floor,D.profile.property,?_,?_⟩
    · intro e
      dsimp only [columnRow]
      split_ifs <;> first | exact oldBond | exact le_rfl
    · intro i
      dsimp only [columnRow]
      split_ifs
      · simpa [c] using honest c 0 hc le_rfl
      · simpa [d,V] using honest 0 d le_rfl hd

theorem trialCenterRows (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hN : 2 ≤ D.N) (hHalf : D.ρ ≤ 1/2) (hPen : Penalized D (trialCenter O)) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) :=
  rows_of_clockGeometry D (trialCenterClock O D hρ hN hHalf hPen).1

end
end SKSharp
