module
public import SKPortable.Scales

public theorem SKPortable.W.K_S_ScaleIdentities_budgets_f2c86a0cd4fa.main :
    SKPortable.ScaleBudgetIdentitiesStatement := by
  intro N β t hN hβ ht
  change
    t * SKPortable.varianceBudget N β t =
        (4 : ℝ) ^ (-(1 / 3 : ℝ)) * β ^ (-(4 / 3 : ℝ)) *
          SKPortable.pressureBudget N ∧
      SKPortable.signedBudget N β t =
        4 * (β⁻¹) ^ 2 * SKPortable.pressureBudget N ∧
      t / (SKPortable.clockMass N β t * SKPortable.endpointWidth N) =
        (β⁻¹) ^ 2 * SKPortable.pressureBudget N ∧
      β ^ 2 * SKPortable.firstTime N β = (N : ℝ)⁻¹

  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hTpos : 0 < SKPortable.endpointWidth N := by
    unfold SKPortable.endpointWidth
    exact Real.rpow_pos_of_pos hNpos _
  have hT5 : SKPortable.endpointWidth N ^ 5 = (N : ℝ)⁻¹ := by
    unfold SKPortable.endpointWidth
    rw [← Real.rpow_mul_natCast (le_of_lt hNpos)
      (-(1 / 5 : ℝ)) 5]
    norm_num
    exact Real.rpow_neg_one (N : ℝ)
  have hNT : (N : ℝ) * SKPortable.endpointWidth N ^ 5 = 1 := by
    rw [hT5]
    field_simp
  have hT4 : SKPortable.endpointWidth N ^ 4 = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
    unfold SKPortable.endpointWidth
    rw [← Real.rpow_mul_natCast (le_of_lt hNpos)
      (-(1 / 5 : ℝ)) 4]
    norm_num

  have hclockPower :
      SKPortable.clockMass N β t ^ (-(2 / 3 : ℝ)) =
        (N : ℝ) ^ (-(2 / 3 : ℝ)) * β ^ (-(4 / 3 : ℝ)) *
          t ^ (-(2 / 3 : ℝ)) := by
    unfold SKPortable.clockMass
    rw [Real.mul_rpow (le_of_lt hNpos) (by positivity)]
    rw [Real.mul_rpow (by positivity) (le_of_lt ht)]
    rw [← Real.rpow_natCast_mul (le_of_lt hβ) 2 (-(2 / 3 : ℝ))]
    norm_num
    simp [mul_assoc]

  have hbandPower :
      SKPortable.bandScale N t ^ (1 / 3 : ℝ) =
        (N : ℝ) ^ (-(2 / 15 : ℝ)) * (4 : ℝ) ^ (-(1 / 3 : ℝ)) *
          t ^ (-(1 / 3 : ℝ)) := by
    unfold SKPortable.bandScale SKPortable.hardStart SKPortable.endpointWidth
    rw [Real.div_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul_natCast (le_of_lt hNpos)
      (-(1 / 5 : ℝ)) 2]
    norm_num
    rw [← Real.rpow_mul (le_of_lt hNpos)
      (-(2 / 5 : ℝ)) (1 / 3 : ℝ)]
    norm_num
    rw [Real.mul_rpow (by positivity) (le_of_lt ht)]
    rw [div_eq_mul_inv, mul_inv]
    rw [← Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)) (1 / 3 : ℝ)]
    rw [← Real.rpow_neg (le_of_lt ht) (1 / 3 : ℝ)]
    simp [mul_assoc]

  have hprice :
      1 / ((N : ℝ) * β ^ 2 * SKPortable.endpointWidth N) =
        (β⁻¹) ^ 2 * SKPortable.endpointWidth N ^ 4 := by
    field_simp [ne_of_gt hNpos, ne_of_gt hβ, ne_of_gt hTpos]
    nlinarith [hNT]

  have hNcombine :
      (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 15 : ℝ) =
        (N : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    rw [show (2 / 3 : ℝ) + 2 / 15 = 4 / 5 by ring]

  have htcombine : t * t ^ (-(1 / 3 : ℝ)) = t ^ (2 / 3 : ℝ) := by
    calc
      t * t ^ (-(1 / 3 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (-(1 / 3 : ℝ))) := by rw [← Real.rpow_add ht]
      _ = t ^ (2 / 3 : ℝ) := by norm_num

  have hsigned : SKPortable.signedBudget N β t =
      4 / ((N : ℝ) * β ^ 2 * SKPortable.endpointWidth N) := by
    unfold SKPortable.signedBudget SKPortable.bottomWidth
      SKPortable.bandScale SKPortable.hardStart SKPortable.clockMass
    field_simp [ne_of_gt hNpos, ne_of_gt hβ, ne_of_gt ht, ne_of_gt hTpos]

  have hcount :
      t / (SKPortable.clockMass N β t * SKPortable.endpointWidth N) =
        1 / ((N : ℝ) * β ^ 2 * SKPortable.endpointWidth N) := by
    unfold SKPortable.clockMass
    field_simp [ne_of_gt hNpos, ne_of_gt hβ, ne_of_gt ht, ne_of_gt hTpos]

  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SKPortable.varianceBudget, SKPortable.baseDefect,
      hclockPower, hbandPower, SKPortable.pressureBudget, hT4]
    rw [Real.rpow_neg (le_of_lt hNpos) (2 / 3 : ℝ),
      Real.rpow_neg (le_of_lt hβ) (4 / 3 : ℝ),
      Real.rpow_neg (le_of_lt ht) (2 / 3 : ℝ),
      Real.rpow_neg (le_of_lt hNpos) (2 / 15 : ℝ),
      Real.rpow_neg (by norm_num : 0 ≤ (4 : ℝ)) (1 / 3 : ℝ),
      Real.rpow_neg (le_of_lt hNpos) (4 / 5 : ℝ)]
    field_simp [ne_of_gt hNpos, ne_of_gt hβ, ne_of_gt ht]
    rw [htcombine]
    calc
      t ^ (2 / 3 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) =
          t ^ (2 / 3 : ℝ) *
            ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 15 : ℝ)) := by
        rw [hNcombine]
      _ = (N : ℝ) ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) *
            (N : ℝ) ^ (2 / 15 : ℝ) := by ring
  · rw [hsigned, SKPortable.pressureBudget]
    calc
      4 / ((N : ℝ) * β ^ 2 * SKPortable.endpointWidth N) =
          4 * (1 / ((N : ℝ) * β ^ 2 * SKPortable.endpointWidth N)) := by ring
      _ = 4 * (β⁻¹) ^ 2 * SKPortable.endpointWidth N ^ 4 := by
        rw [hprice]
        ring
  · rw [hcount, SKPortable.pressureBudget, hprice]
  · rw [SKPortable.firstTime]
    field_simp [ne_of_gt hNpos, ne_of_gt hβ]
