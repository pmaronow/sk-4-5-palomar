module
public import Sharp
public import HistoryLower
public import UEarlyRegimesRows
public import UNativeLongRecovery
public import USharpTrialAssembly

@[expose] public section

namespace SKSharp

theorem exactOrder_of_joint (β : ℝ) (hβ : 1 < β)
    (hL : LowerCavity β)
    (hEarly : ∀ far : ℝ, 1 ≤ far → EarlyHighNearVariance β far)
    (hMid : ∀ K : SKUpper.Constants β, NativeHighNearVarianceOn β K UpperFlank.lateNativeTime) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ)^(-(4/5 : ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n : ℝ)^(-(4/5 : ℝ)) := by
  refine allSizes (gap := fun n => SKMeanBias.finiteBias n β) ?_
    (lower_of_cavity hβ hL)
    (upper_of_trials hβ (summableTrials_of_lateNearResiduals hβ hEarly hMid))
  intro n hn
  have hpos : 0 < n := by omega
  obtain ⟨_, ha, h⟩ := SKMeanBias.finiteGapFloor_of_native β hβ n hpos
  exact ha.trans_le (h n hpos le_rfl)

end SKSharp
