module
public import SKUpper.Route.Marked.ClockSupportingTransportAssembly
public import SKUpper.Route.Marked.ClockCofactorOriginalRows
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon QuantitativePaper
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.ClockRetained

namespace SKUpper.Route.MarkedHeat

open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem pricedContractedClockOnlyAtom (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    let M := sourceMesh H.original
    let G := (sourceClockRefinement H.original j).refine H.original
    let R := M.row (compensatingOnlyRow D ζ color x) j
    let P := sourceSpinAtomV4 D σ
    let E := roundedTrialV5 D M j
    let A := gridSource D H j
    finiteContractedClockAtom D H G ζ color σ j x =
      -(rootNormalizer R * (incidentVariance D / 2 *
        (D.s * rowTestValue D R H.original P + nativeFiveSum E A (clockGraftValue D R P color)))) := by
  intro M G R P E A
  let R₀ := compensatingOnlyRow D ζ color x
  have hR : AdmissibleRow R := admissible_rounded _
    (PartialVarianceDirection.clock.admissible D K tag dom ζ color x) M j
  have support := (sourceClockRefinement_support H.original j).2.2
  have hNative := finiteContractedClockAtom_eq_native D K tag dom H G ζ color σ j support hx
  change finiteContractedClockAtom D H G ζ color σ j x =
    -((1/2 : ℝ) * (rootNormalizer R * clockSupportingIntegral D R H j P color)) at hNative
  have hOriginal := clockSupportingIntegral_eq_originalRows D H hk R₀ j hR color σ
    (clockObservedContactScore_eq_originalPhysical D H R₀ rfl rfl j hR color (incidentVariance D))
  change clockSupportingIntegral D R H j P color =
    incidentVariance D * (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color)
    at hOriginal
  have hFive := (clockNativeContactIntegral_eq_nativeFive D H hk j R hR P color A
    (gridSource_geometry D H j)).2
  rw [hNative, hOriginal, hFive]
  ring

theorem pricedClockOnlyAtom (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let G := (sourceClockRefinement H.original j).refine H.original
    let R := M.row (compensatingOnlyRow D ζ color x) j
    let P := sourceSpinAtomV4 D σ
    let E := roundedTrialV5 D M j
    let A := gridSource D H j
    finiteClockAtomTrace D H G ζ color σ j x =
      -(rootNormalizer R * (incidentVariance D / 2 *
        (D.s * rowTestValue D R H.original P + nativeFiveSum E A (clockGraftValue D R P color)))) := by
  intro M G R P E A
  have htop := (sourceClockRefinement_support H.original j).1
  rw [finiteClockAtomTrace_eq_contracted D K tag dom H G ζ color σ j htop hx]
  exact pricedContractedClockOnlyAtom D K tag dom H hk ζ color σ j (Ioo_subset_Icc_self hx)

theorem roundedClockOnlyAtom_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let R := fun t => M.row (compensatingOnlyRow D ζ color t) j
    let P := sourceSpinAtomV4 D σ
    let E := roundedTrialV5 D M j
    let A := gridSource D H j
    HasDerivAt (fun t => rootNormalizer (R t) * rowTestValue D (R t) H.original P)
      (-(rootNormalizer (R x) * (incidentVariance D / 2 *
        (D.s * rowTestValue D (R x) H.original P +
          nativeFiveSum E A (clockGraftValue D (R x) P color))))) x := by
  intro M R P E A
  let G := (sourceClockRefinement H.original j).refine H.original
  obtain ⟨_, meets, support⟩ := sourceClockRefinement_support H.original j
  have hHeat := roundedClockAtom_hasDerivAt D K tag dom ζ color H σ j G meets support hx
  change HasDerivAt (fun t => rootNormalizer (R t) * rowTestValue D (R t) (M.tree H.original j) P)
    (finiteClockAtomTrace D H G ζ color σ j x) x at hHeat
  rw [sourceMesh_tree_eq H.original j, pricedClockOnlyAtom D K tag dom H hk ζ color σ j hx] at hHeat
  exact hHeat

end SKUpper.Route.MarkedHeat
