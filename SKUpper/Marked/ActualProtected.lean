module
public import SKUpper.Marked.ExteriorSlopes
public import SKUpper.Marked.ProtectedZeroMeasurable
public import SKUpper.Marked.RankedRealization
public import SKUpper.Marked.PhysicalComparison
public import SKUpper.Marked.DyadicRowLimit

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper.Marked

theorem protectedExteriorSections {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (rows : ∀ ζ, AdmissibleRow (twoProbeRow D ζ)) (slopes : SourceSlopesStatement)
    (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ) (hw : Integrable w π)
    (ζ : SourceParameters) (moves : List (Fin 2)) (len : moves.length ≤ 1) :
    AEStronglyMeasurable (protectedJet A Z w ζ moves) π := by
  have zero (ξ : SourceParameters) := measurable_protectedJet_nil A Z ξ (rows ξ)
  have hm : Measurable (protectedJet A Z (fun _ => 1) ζ moves) := by
    cases moves with
    | nil => exact zero ζ
    | cons c rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
      subst rest
      exact protectedOneMove_measurable K tag hD A hA slopes Z zero ζ c
  have eqw : protectedJet A Z w ζ moves = w * protectedJet A Z (fun _ => 1) ζ moves := by
    funext z
    simp only [Pi.mul_apply,protectedJet,one_mul]
  rw [eqw]
  exact hw.aestronglyMeasurable.mul hm.aestronglyMeasurable

theorem actualProtectedComparison (rows : TrialRowsAdmissibleStatement)
    (norm : RawNormalizationStatement) (realize : SourceRealizationStatement)
    (slopes : SourceSlopesStatement) (third : SourceThirdSlopesStatement) : ProtectedMixedComparisonStatement := by
  intro D K tag hD
  obtain ⟨A,hA⟩ := chooseRealizedSource realize K tag hD
  refine ⟨A,hA,?_⟩
  intro π Z w hw
  exact protectedMixedDerivative K tag hD A hA norm slopes third π Z w hw
    (protectedExteriorSections K tag hD A hA (rows D K tag hD.2.1 hD.2.2).1 slopes π Z w hw)

end SKUpper.Marked
