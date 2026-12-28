module
public import SKPortable.Scales

@[expose] public section

noncomputable section

public theorem SKPortable.W.K_S_ScaleIdentities_tilt_00fa047b5e57.main :
    SKPortable.ScaleTiltIdentitiesStatement := by
  intro N β hN hβ
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTilt : SKPortable.scheduledTilt N ^ 5 =
      (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
    unfold SKPortable.scheduledTilt
    calc
      ((N : ℝ) ^ (-(4 / 25 : ℝ))) ^ 5 =
          (N : ℝ) ^ ((-(4 / 25 : ℝ)) * 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            norm_num
      _ = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
            congr 1
            norm_num
  have hPressure : SKPortable.pressureBudget N =
      (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
    unfold SKPortable.pressureBudget SKPortable.endpointWidth
    calc
      ((N : ℝ) ^ (-(1 / 5 : ℝ))) ^ 4 =
          (N : ℝ) ^ ((-(1 / 5 : ℝ)) * 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            norm_num
      _ = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
            congr 1
            norm_num
  have hFloor : SKPortable.scheduledFloor N β ^ 5 =
      (β⁻¹) ^ 5 * SKPortable.pressureBudget N := by
    unfold SKPortable.scheduledFloor
    rw [div_pow, hTilt, hPressure]
    field_simp [ne_of_gt hβ]
  exact ⟨by rw [hTilt, hPressure], hFloor, hPressure⟩

end
