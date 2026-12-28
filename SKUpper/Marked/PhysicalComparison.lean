module
public import SKUpper.Marked.GenealogySourceSectionAssembly
public import SKUpper.Marked.MixedComparison

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked

def ProtectedMixedComparisonStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ A : SourceChoices D, RealizedSourceChoices D A ∧
    ∀ (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ), Integrable w π →
      let I := Icc (0:ℝ) 1
      let value := fun x y => ∫ z, protectedJet A Z w (squareParameters x y) [] z ∂π
      let J := fun moves => ∫ z, protectedJet A Z w (squareParameters 0 0) moves z ∂π
      derivWithin (fun y => derivWithin (fun x => value x y) I 0) I 0 = J [0,1] ∧
      derivWithin (fun x => derivWithin (value x) I 0) I 0 = J [1,0] ∧ J [0,1] = J [1,0]

theorem protectedMixedComparison (norm : RawNormalizationStatement) (charts : ChosenSourceChartsStatement)
    (slopes : SourceSlopesStatement) (third : SourceThirdSlopesStatement) : ProtectedMixedComparisonStatement := by
  intro D K tag hD
  obtain ⟨A,hA,sections⟩ := protectedMixedSourceInputs_of_charts norm charts D K tag hD
  refine ⟨A,hA,?_⟩
  intro π Z w hw
  exact protectedMixedDerivative K tag hD A hA norm slopes third π Z w hw (sections π Z w hw)

end SKUpper.Marked
