module
public import UActualPairCube
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp
noncomputable section

open private cdf_mem from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

theorem trialCenterFullCube {β : ℝ} (hβ : 1 < β) :
    ∃ W C : ℝ, 1 ≤ W ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := W*pressureWidth D
      let M := clockMass D.N D.β D.ρ
      ∀ test : MomentTest,
        (∫ q, momentPower D q test 3 ∂freeMeasure D) ≤ C*logSize n^C*(1+Δ/D.s)/M ∧
        ∀ j : ℕ, (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) ≤
          C*logSize n^C*(1+Δ/bandValue D.s j)/M := by
  obtain ⟨W,K,B,C₃,C₄,hW,hK,hB,h₃,h₄,hMoment⟩ := trialCenterMoments hβ
  obtain ⟨C,hC,hCube⟩ := closedMomentInputs.cube β K (zero_lt_one.trans hβ) hK
  refine ⟨W,C,hW,hC,?_⟩
  filter_upwards [hMoment] with n hMoment
  intro ρ hρ ht O hO hOrd μ hp
  dsimp only
  intro test
  let D := atProfile O μ
  let Δ := W*pressureWidth D
  have hN : D.N = n := hO.1
  have hTemp : D.β = β := hO.2.1
  obtain ⟨hComp,_,_⟩ := hMoment ρ hρ ht O hO hOrd μ hp
  obtain ⟨hBands,hFull⟩ := hCube D hTemp Δ hComp test
  have hU : {q : Level | D.s ≤ cdf D q} = univ := eq_univ_of_forall (fun q => (cdf_mem D q).1)
  specialize hFull D.s D.floorRange.1
  rw [hU,Measure.restrict_univ,hN] at hFull
  rw [← hN]
  exact ⟨by rwa [hN],hBands⟩

end
end SKSharp
