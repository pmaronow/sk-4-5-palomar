module
public import SKUpper.Statements.III.CompensatedSourceParts

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper

namespace SKUpper.Marked

def CompensatingProbeFeatureHeatV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2))
    (a : Level) (x : Fin ((D.N-1)+2) → ℝ),
    let R := twoProbeRow D ζ
    let f := sourceProbeFeature D color
    let U := fun u : ℝ => rowPotential R g a (rowFieldPerturbation x (probeSite D color) u)
    let m := sourceConditionalMean R g a x f
    HasDerivAt U m 0 ∧
      HasDerivAt (deriv U) (1 - cdf D a * m^2 -
        ∫ r in Ioi a, sourceFutureSquare R g a r x f ∂freeMeasure D) 0

def CompensatingClockPotentialHeatV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2))
    (a : Level) (x : Fin ((D.N-1)+2) → ℝ),
    let R := twoProbeRow D ζ
    let f := sourceProbeFeature D color
    let U := fun u : ℝ => rowPotential R g a (rowFieldPerturbation x (probeSite D color) u)
    let m := sourceConditionalMean R g a x f
    HasDerivWithinAt (fun u => rowPotential (compensatingOnlyRow D ζ color u) g a x)
      (-incidentVariance D / 2 * (1 - extendedMean D a * (deriv (deriv U) 0 + cdf D a * m^2) -
        ∫ r in Ioi a, extendedMean D r * sourceFutureSquare R g a r x f ∂freeMeasure D))
      (Icc 0 1) (ζ color : ℝ)

def CompensatingClockRawTreeHeatV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
  ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
    HasDerivWithinAt (fun x => rowTestValue D (compensatingOnlyRow D ζ color x) X.history.original X.test)
      (-(incidentVariance D / 2) * sourceEvaluationFor X A
        (sourcePairTest D color (fun q _ _ => extendedMean D q))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ)

theorem compensatingFieldHeatV3_of_parts (feature : CompensatingProbeFeatureHeatV3Statement)
    (clock : CompensatingClockPotentialHeatV3Statement) (terminal : CompensatingClockRawTreeHeatV3Statement) :
    CompensatedSourceCompensatingFieldHeatStatement := by
  intro D K tag domain ζ color
  refine ⟨?_, terminal D K tag domain ζ color⟩
  intro g a x
  obtain ⟨first, second⟩ := feature D K tag domain ζ color g a x
  exact ⟨first, second, clock D K tag domain ζ color g a x⟩

end SKUpper.Marked
