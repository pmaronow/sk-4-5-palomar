module
public import SKUpper.Route.Marked.FiniteClosedAxisBasis
public import SKUpper.Route.Marked.SupportingClockTransport
public import SKUpper.Route.Marked.NonzeroHeatInput

@[expose] public section
noncomputable section
open Set SKUpper.Marked SKUpper.Marked.FiveScore
namespace SKUpper.Route.MarkedHeat

theorem finiteNativeAtomHeat (D : Trial) (K : Constants D.β) (tag : TrialClass) (dom : sourceTestDomain D K tag) :
    NativeInteriorAtomHeat D :=
  nativeInteriorAtomHeat_of_traceBalance D K tag dom (traceBalance_of_clockPrice D K tag dom
    (finiteClockPrice_of_supportingTransport D K tag dom (supportingClockContactTransport D K tag dom)))

theorem completeFiniteNumeratorHeat (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (ha : RealizedSourceChoices D A) {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (j : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (profileMoment D H ζ color P j) (finiteAxisScore D (A k H) ζ color P j x) (Icc 0 1) x :=
  finiteClosedAxisHeat_of_interiorAtoms D K tag dom A ha
    (interiorAtomHeatOn_of_native D K tag dom A ha (finiteNativeAtomHeat D K tag dom)) H hk ζ color P j x hx

theorem finiteFiveOnRealizedSource (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (source : SourceChoices D) (realized : RealizedSourceChoices D source) :
    FiniteFiveRemainderOn D source :=
  finiteFiveRemainderOn_of_interiorAtoms D K tag dom source realized
    (interiorAtomHeatOn_of_native D K tag dom source realized (finiteNativeAtomHeat D K tag dom))

theorem chosenFiniteFiveRemainder (D : Trial) (K : Constants D.β) (tag : TrialClass) (dom : sourceTestDomain D K tag) :
    ∃ source : SourceChoices D, RealizedSourceChoices D source ∧ FiniteFiveRemainderOn D source := by
  obtain ⟨source,realized,_⟩ := realizedRankFamilyV4 D K tag dom
  exact ⟨source,realized,finiteFiveOnRealizedSource D K tag dom source realized⟩

theorem finiteFiveRemainder : SKUpper.Marked.FiveScore.FiniteFiveRemainderV4 :=
  finiteFiveRemainder_of_oneSource chosenFiniteFiveRemainder

theorem retainedFivePointwise : SKUpper.Marked.NumeratorRetainedFivePointwiseV4 :=
  finiteFiveRemainder_iff_pointwiseV5.mp finiteFiveRemainder

theorem unnormalizedMomentHeat : SKUpper.Marked.SourceUnnormalizedMomentHeatV2 :=
  sourceUnnormalizedMomentHeat_from_finiteFiveV4 finiteFiveRemainder

theorem normalizedResponseAndComparison : NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  normalizedMarkedResponse_and_comparison_from_finiteFiveV4 finiteFiveRemainder

theorem normalizedResponse : SKUpper.NormalizedMarkedResponseV2Statement :=
  normalizedResponseAndComparison.1

theorem protectedMixedComparison : SKUpper.Marked.ProtectedMixedComparisonStatement :=
  normalizedResponseAndComparison.2

theorem nonzeroSingleForkNativeHeat :
    ∃ (D : Trial) (K : Constants D.β) (A : SourceChoices D), sourceTestDomain D K .ordinary ∧
      D.N = 4 ∧ D.β = 2 ∧ D.ρ = 1/2 ∧ D.s = 1/4 ∧ incidentVariance D = 3/2 ∧ RealizedSourceChoices D A ∧
      ∀ (j : ℕ) (x : ℝ), x ∈ Icc 0 1 →
        let H := (singleForkBaseV4 (sourceParameter (1/2))).val
        let ζ : SourceParameters := fun _ => sourceParameter (1/2)
        let σ : Fin 2 → SourceSpin D := fun _ _ => true
        HasDerivWithinAt (profileMoment D H ζ 0 (sourceSpinAtomV4 D σ) j)
          (finiteAxisScore D (A 2 H) ζ 0 (sourceSpinAtomV4 D σ) j x) (Icc 0 1) x := by
  obtain ⟨D,K,dom,hN,hβ,hρ,hs,hα⟩ := nonzeroOrdinaryHeatInput
  obtain ⟨A,ha,_⟩ := chosenFiniteFiveRemainder D K .ordinary dom
  refine ⟨D,K,A,dom,hN,hβ,hρ,hs,hα,ha,?_⟩
  intro j x hx H ζ σ
  exact completeFiniteNumeratorHeat D K .ordinary dom A ha H (by decide) ζ 0 (sourceSpinAtomV4 D σ) j x hx

end SKUpper.Route.MarkedHeat
