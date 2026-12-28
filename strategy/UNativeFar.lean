module
public import UReleaseFar
public import UNativeFarGeometry
public import UNativeMiddle

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

theorem nativeMiddleFar {β : ℝ} (hβ : 1 < β) :
    ∃ f b : ℝ, 1 ≤ f ∧ 0 < b ∧
      ∀ K : Constants β, f ≤ K.far → b ≤ K.defectFactor →
      ∀ᶠ n : ℕ in atTop, ∀ (D : Trial) (_hN : D.N = n) (hDB : D.β = β),
        SectionFive D (hDB.symm ▸ K) .middle →
        D.ρ*integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
          pressureBudget n*(D.ρ/hardStart n)^(-(1/10000:ℝ))*(defectRatio D)^(2/9:ℝ) :=
  nativeMiddleFar_of_estimates nativeFarInputs.stationarity nativeFarInputs.width
    nativeFarInputs.transport nativeFarInputs.curvature nativeFarInputs.middle hβ

theorem nativeMiddleFarAttainment {β : ℝ} (hβ : 1 < β) :
    ∃ f b : ℝ, 1 ≤ f ∧ 0 < b ∧
      ∀ K : Constants β, f ≤ K.far → b ≤ K.defectFactor →
      ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ Icc (middleStart n K.cutoff) (stableStart n),
        ∃ O : Trial, ∃ hNode : AtTimeSumNode n β ρ O, Ordinary O ∧
        ∃ μ : Profile O.s,
          let D := atProfile O μ
          Penalized D (middleCenter O) ∧
          SectionFive D (hNode.2.1.symm ▸ K : Constants D.β) .middle ∧
          rankDistanceSq O.s (canonicalFreeRank O) (middleCenter O) ≤ rampWeight n^2 ∧
          ρ*integratedVariance D ((freeMeasure D).restrict (farLevels D K.far)) ≤
            pressureBudget n*(ρ/hardStart n)^(-(1/10000:ℝ))*(defectRatio D)^(2/9:ℝ) := by
  obtain ⟨f,b,hf,hb,hFar⟩ := nativeMiddleFar hβ
  refine ⟨f,b,hf,hb,?_⟩
  intro K hK hbK
  filter_upwards [hFar K hK hbK,nativeMiddleAttainment hβ K] with n hp ha
  intro ρ hρ
  obtain ⟨O,hNode,ho,μ,hpen,hD,hrank⟩ := ha ρ hρ
  refine ⟨O,hNode,ho,μ,hpen,hD,hrank,?_⟩
  have h := hp (atProfile O μ) hNode.1 hNode.2.1 hD
  change O.ρ * _ ≤ _ * (O.ρ/hardStart n)^(-(1/10000:ℝ)) * _ at h
  simpa only [hNode.2.2.1] using h

end
end SKSharp
