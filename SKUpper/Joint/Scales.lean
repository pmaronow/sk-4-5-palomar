module
public import SKUpper.Definitions.Powers
public import SKPortable.Scales

@[expose] public section

namespace SKUpper

theorem scaleIdentities_of_portable :
    SKPortable.ScaleMassIdentitiesStatement → SKPortable.ScaleBudgetIdentitiesStatement →
    SKPortable.ScaleTiltIdentitiesStatement → ScaleIdentitiesStatement := by
  intro mass budget tilt N β ρ hN hβ hρ
  have hβpos := zero_lt_one.trans hβ
  obtain ⟨hMass, hDefect, hVariance⟩ := mass N β ρ hN hβpos hρ
  obtain ⟨hVarianceBudget, hSignedBudget, hCountBudget, _⟩ := budget N β ρ hN hβpos hρ
  exact ⟨hMass, hDefect, hVariance, hVarianceBudget, hSignedBudget, hCountBudget,
    (tilt N β hN hβpos).1⟩

theorem standingSize_of_portable : SKPortable.StandingSizeStatement → StandingSizeStatement := by
  intro standing β K hβ
  obtain ⟨N₀, hN₀⟩ := standing β K.cutoff K.tiltLimit hβ K.positive.2.1
    K.tiltRange.1 K.tiltRange.2
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN2, hFirstPos, hFirstHard, hHardMiddle, hMiddleStable, hStableHalf, hTilt,
    hFloorPos, hFloorHalf, _, hClock, hSiteLower, hSiteUpper⟩ := hN₀ N hN
  exact ⟨hN2, hFirstPos, hFirstHard, hHardMiddle, hMiddleStable, hStableHalf, hTilt,
    hFloorPos, hFloorHalf, hClock, hSiteLower, hSiteUpper⟩

end SKUpper
