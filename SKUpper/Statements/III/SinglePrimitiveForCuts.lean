module
public import SKUpper.Statements.III.SinglePrimitive

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

def SinglePrimitiveForCuts : Prop :=
  ∀ β : ℝ, 1 < β → ∃ farThreshold : ℝ, 0 < farThreshold ∧
    ∀ CΔ : ℝ, 1 ≤ CΔ →
      ∃ Cp kp Cn kn Cf kf : ℝ,
        0 < Cp ∧ 0 ≤ kp ∧ 0 < Cn ∧ 0 ≤ kn ∧ 0 < Cf ∧ 0 ≤ kf ∧
        ∃ N₀ : ℕ, ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
          β = D.β → N₀ ≤ D.N → farThreshold ≤ K.far →
          tag ≠ .ordinary → SectionFive D K tag →
          ∃ P : Level → ℝ, Measurable P ∧
          (∀ w : Level, ENNReal.ofReal |P w| + eVariationOn P univ ≤
              ENNReal.ofReal (Cp * logSize D.N ^ kp * paddedDefect D)) ∧
          (∀ (j : ℕ) (b : ℝ) (J : Set Level), 0 ≤ b → MeasurableSet J →
            J ⊆ cdfBand D j ∩ physicalInterior →
            (∀ᵐ q ∂(freeMeasure D).restrict J, |rightCurvature D (varianceMap D q)| ≤ b) →
            let e := fun q => scalarDisplacement D (varianceMap D q) - P (varianceMap D q)
            Integrable e ((freeMeasure D).restrict J) ∧
            (∫ q in J, |e q| ∂freeMeasure D) ≤
              Cn * logSize D.N ^ kn * singleForkNearCost D j b J) ∧
          ∀ (j m : ℕ), 1 ≤ m →
            let I := farShell D j m K.far
            MeasurableSet I ∧
            Integrable (singleForkFarDisplacement D) ((freeMeasure D).restrict I) ∧
            (∫ q in I, |singleForkFarDisplacement D q| ∂freeMeasure D) ≤
              Cf * logSize D.N ^ kf * singleForkFarCost D K tag CΔ j m

theorem singlePrimitiveForCuts_of_singlePrimitive (h : SinglePrimitiveStatement) :
    SinglePrimitiveForCuts := by
  intro β hβ
  obtain ⟨far, hFar, get⟩ := h β hβ
  refine ⟨far, hFar, ?_⟩
  intro CΔ hΔ
  obtain ⟨Cp, kp, Cn, kn, Cf, kf, hCp, hkp, hCn, hkn, hCf, hkf, N₀, on⟩ := get CΔ hΔ
  refine ⟨Cp, kp, Cn, kn, Cf, kf, hCp, hkp, hCn, hkn, hCf, hkf, N₀, ?_⟩
  intro D K tag hβ hN hfar ht hTrial
  obtain ⟨hMeas, _, _, _, hBV, hNear, hShell⟩ := on D K tag hβ hN hfar ht hTrial
  exact ⟨scalarPrimitive D, hMeas, hBV, hNear, fun j m hm =>
    let hI := hShell j m hm
    ⟨hI.1, hI.2.1, hI.2.2.1⟩⟩

end SKUpper
