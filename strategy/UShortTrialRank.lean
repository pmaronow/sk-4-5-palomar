module
public import UShortFullRank
public import UActualClock

@[expose] public section

open Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem trial_full_rank_controls (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hN : 2 ≤ D.N) (ht : D.ρ ≤ 1/2) (hp : Penalized D (trialCenter O)) :
    cdf D 0 = D.s ∧ ContinuousOn (cdf D) (Icc (0:ℝ) 1) := by
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρ hN ht hp
  have hCDF : Continuous (fun q : Level => cdf D q) := by
    have he : (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D :=
      funext fun q => (mass.1 q).1.symm
    rw [he]
    exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)
  exact ⟨freeCDF_zero D (trialCenterAtomless O D hρ hp 0),
    continuousOn_iff_continuous_domRestrict.mpr hCDF⟩

end
end SKSharp.UpperFlank
