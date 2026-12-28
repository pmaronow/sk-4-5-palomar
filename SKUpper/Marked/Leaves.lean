module
public import SKUpper.Definitions.Local.III.Source

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SKUpper.Marked
open QuantitativePaper

def PositiveEdgeStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ g a b x, a < b → IsProbabilityMeasure (freshEdge R g a b x)

def RootTiltStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    Integrable (fun g => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m)

def squareParameters (x y : ℝ) : SourceParameters := ![sourceParameter x, sourceParameter y]

def CornerContinuityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
    ∀ i j : Fin 2, i ≠ j →
      ContinuousWithinAt (fun z : ℝ × ℝ => sourceJet A (squareParameters z.1 z.2) [i,j] factors)
        (Icc 0 1 ×ˢ Icc 0 1) (0,0)

def SourceSlopesStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
    ∀ (moves : List (Fin 2)) (ζ : SourceParameters) (color : Fin 2), moves.length ≤ 1 →
      HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
        (sourceJet A ζ (moves ++ [color]) factors) (Icc 0 1) (ζ color : ℝ)

def MixedSourceCornerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
      sourceJet A (squareParameters 0 0) [0,1] factors =
        sourceJet A (squareParameters 0 0) [1,0] factors

end SKUpper.Marked
