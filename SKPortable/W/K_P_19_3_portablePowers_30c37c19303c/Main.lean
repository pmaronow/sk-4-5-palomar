module
public import SKPortable.Ledger

@[expose] public section

noncomputable section

public theorem SKPortable.W.K_P_19_3_portablePowers_30c37c19303c.main :
    SKPortable.StableCostPowersStatement := by
  intro N t hN hF
  have hNpos : 0 < (N : ℝ) := by
    exact_mod_cast (by omega : 0 < N)
  have hNnonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
  have hStartPos : 0 < SKPortable.stableStart N := by
    rw [SKPortable.stableStart]
    exact Real.rpow_pos_of_pos hNpos _
  have hBudget : SKPortable.pressureBudget N = (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
    rw [SKPortable.pressureBudget, SKPortable.endpointWidth]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 5 : ℝ))) 4]
    rw [← Real.rpow_mul hNnonneg]
    congr 1
    norm_num
  have hStartPow : SKPortable.stableStart N ^ (-(6 / 5 : ℝ)) =
      (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [SKPortable.stableStart, ← Real.rpow_mul hNnonneg]
    congr 1
    norm_num
  have hAtStart : (N : ℝ)⁻¹ / SKPortable.stableStart N =
      (N : ℝ) ^ (-(5 / 6 : ℝ)) := by
    rw [div_eq_mul_inv, SKPortable.stableStart, ← Real.rpow_neg_one (N : ℝ),
      ← Real.rpow_neg hNnonneg (-(1 / 6 : ℝ)), ← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hBudgetAtStart : (N : ℝ)⁻¹ * SKPortable.stableStart N ^ (-(6 / 5 : ℝ)) =
      SKPortable.pressureBudget N := by
    rw [hStartPow, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos, hBudget]
    congr 1
    norm_num
  have hRegularRhs : SKPortable.pressureBudget N * (N : ℝ) ^ (-(1 / 30 : ℝ)) =
      (N : ℝ) ^ (-(5 / 6 : ℝ)) := by
    rw [hBudget, ← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hNegExponent : (-(6 / 5 : ℝ)) ≤ 0 := by norm_num
  have hTimePow : t ^ (-(6 / 5 : ℝ)) ≤
      SKPortable.stableStart N ^ (-(6 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hStartPos hF hNegExponent
  refine ⟨?_, ?_, hBudgetAtStart⟩
  · calc
      (N : ℝ)⁻¹ / t ≤ (N : ℝ)⁻¹ / SKPortable.stableStart N :=
        div_le_div_of_nonneg_left (by positivity) hStartPos hF
      _ = (N : ℝ) ^ (-(5 / 6 : ℝ)) := hAtStart
      _ = SKPortable.pressureBudget N * (N : ℝ) ^ (-(1 / 30 : ℝ)) :=
        hRegularRhs.symm
  · calc
      (N : ℝ)⁻¹ * t ^ (-(6 / 5 : ℝ)) ≤
          (N : ℝ)⁻¹ * SKPortable.stableStart N ^ (-(6 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hTimePow (by positivity)
      _ = SKPortable.pressureBudget N := hBudgetAtStart
