module
public import SX.Mid.Statements.Trial

namespace SKSharp.Mid.Proofs

open SKUpper

public theorem Release : SKSharp.MidReleaseStatement := by
  intro β hβ K
  obtain ⟨Bc, hBc, chooseCut⟩ := SKSharp.nativeMiddleNearCut hβ
  obtain ⟨Bb, hBb, chooseBudget⟩ := SKSharp.nativeMiddleBudget hβ
  let K₁ : Constants β :=
    { K with
      defectFactor := max (max Bc Bb) K.defectFactor
      positive := ⟨K.positive.1, K.positive.2.1, K.positive.2.2.1, K.positive.2.2.2.1,
        K.positive.2.2.2.2.1, K.positive.2.2.2.2.2.1, K.positive.2.2.2.2.2.2.1,
        K.positive.2.2.2.2.2.2.2.1,
        (hBc.trans_le (le_max_left _ _)).trans_le (le_max_left _ _),
        K.positive.2.2.2.2.2.2.2.2.2⟩ }
  have hB₁ : Bc ≤ K₁.defectFactor := (le_max_left Bc Bb).trans (le_max_left _ _)
  have hB₂ : Bb ≤ K₁.defectFactor := (le_max_right Bc Bb).trans (le_max_left _ _)
  obtain ⟨_, _, nearCut⟩ := chooseCut K₁ hB₁
  obtain ⟨C, hC, getBudget⟩ := chooseBudget K₁ hB₂
  refine ⟨C, hC, ?_, ?_⟩
  · intro D hDB hFive
    have hFive₁ : SectionFive D (hDB.symm ▸ K₁) .middle := by
      cases hDB
      exact hFive
    obtain ⟨hDef, hWid, _⟩ := getBudget D hDB hFive₁
    exact ⟨hDef, hWid⟩
  · filter_upwards [nearCut] with n hCut
    intro D hN hDB hFive i hv
    have hFive₁ : SectionFive D (hDB.symm ▸ K₁) .middle := by
      cases hDB
      exact hFive
    obtain ⟨hMeas, hRet, _⟩ := hCut D hN hDB hFive₁ i hv
    exact ⟨hMeas, hRet⟩

end SKSharp.Mid.Proofs
