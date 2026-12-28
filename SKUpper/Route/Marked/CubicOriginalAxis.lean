module
public import SKUpper.Route.Marked.CubicReachableAxis
public import SKUpper.Route.PureCubicAxis

@[expose] public section
noncomputable section
open Set
open scoped Topology ContDiff

namespace SKUpper.Route.MarkedHeat

def MixedCubicOriginalRankSections (D : Trial) (A : SourceChoices D) : Prop :=
  (∀ p : Level, prescribedOriginal D p → ∀ h : Nonempty (singleForkAppendsChoice D p),
    MixedCubicRankSections A (mixedCubicOneOriginalFactors D (Classical.choice h).val.base)) ∧
  (∀ p q : Level, orderedOriginals D p q → ∀ h : Nonempty (protectedAppendsChoice D p q),
    MixedCubicRankSections A (mixedCubicProtectedFactors D q (Classical.choice h).val.base false) ∧
    MixedCubicRankSections A (mixedCubicProtectedFactors D q (Classical.choice h).val.base true))

theorem mixedCubicAxis_of_originalRankSections
    (sections : ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
      ∀ h : Nonempty (realizedChoices D), MixedCubicOriginalRankSections D (Classical.choice h).val) :
    MixedCubicAxisV1Statement := by
  intro D K trial dom tag p q original
  by_cases hc : Nonempty (realizedChoices D)
  · have realized : RealizedSourceChoices D (Classical.choice hc).val := (Classical.choice hc).property
    have hs := sections D K trial dom hc
    cases tag with
    | oneOriginal =>
        by_cases h : Nonempty (singleForkAppendsChoice D p)
        · have smooth := oneOriginalMixedCubicAxis_of_sections dom realized (Classical.choice h).val.base
            (hs.1 p original h)
          simpa only [activeSplitCorner, chooseSourceValue, dite_eq_left hc, dite_eq_left h,
            mixedCubicOneOriginalFactors] using smooth
        · simpa only [activeSplitCorner, chooseSourceValue, dite_eq_left hc, dite_eq_right h] using
            (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))
    | protectedPair =>
        by_cases h : Nonempty (protectedAppendsChoice D p q)
        · obtain ⟨joint, separate⟩ := hs.2 p q original h
          have smooth := protectedMixedCubicAxis_of_sections dom realized q (Classical.choice h).val.base
            joint separate
          simpa only [activeSplitCorner, chooseSourceValue, dite_eq_left hc, dite_eq_left h,
            mixedCubicProtectedFactors, Bool.false_eq_true, ite_false, ite_true] using smooth
        · simpa only [activeSplitCorner, chooseSourceValue, dite_eq_left hc, dite_eq_right h] using
            (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))
  · simpa only [activeSplitCorner, chooseSourceValue, dite_eq_right hc] using
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Icc 0 1))

end SKUpper.Route.MarkedHeat
