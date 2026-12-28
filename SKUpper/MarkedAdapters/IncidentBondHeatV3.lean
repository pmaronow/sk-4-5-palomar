module
public import SKUpper.Statements.III.CompensatedSourceParts

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper

namespace SKUpper.Marked

def IncidentBondPotentialHeatV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (i : Fin (D.N-1))
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ),
    let R := twoProbeRow D ζ
    let f := sourceIncidentFeature D color i
    let edge := sourceEdge D color i
    let U := fun u : ℝ => rowPotential (rowBondPerturbation R edge u) g a x
    let m := sourceConditionalMean R g a x f
    HasDerivAt U m 0 ∧
      HasDerivAt (deriv U) (1 - cdf D a * m^2 -
        ∫ r in Ioi a, sourceFutureSquare R g a r x f ∂freeMeasure D) 0

def IncidentBondVarianceTreeHeatV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
  ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
    HasDerivWithinAt (fun x => rowTestValue D (incidentOnlyRow D ζ color x) X.history.original X.test)
      (incidentVariance D / 2 * sourceEvaluationFor X A
        (sourcePairTest D color (fun _ => sourceRestOverlap D))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ)

theorem incidentBondHeatV3_of_parts (potential : IncidentBondPotentialHeatV3Statement)
    (terminal : IncidentBondVarianceTreeHeatV3Statement) : CompensatedSourceIncidentBondHeatStatement := by
  intro D K tag domain ζ color
  exact ⟨potential D K tag domain ζ color, terminal D K tag domain ζ color⟩

end SKUpper.Marked
