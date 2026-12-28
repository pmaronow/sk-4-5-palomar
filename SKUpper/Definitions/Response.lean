module
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Geometry
public import QuantitativeFollowup.FollowupCavityThreeEndpointLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

open QuantitativePaper

def clip (b x : ℝ) := max (-b) (min b x)

def jointSpinWeight (D : Trial) (q : Level) (z : Sample D) (σ : Configuration D.N) : ℝ :=
  restartSpinWeight D q z.1 σ

def pairClip (D : Trial) (q : Level) (z : Sample D) :=
  ∑ σ : Configuration D.N, ∑ τ : Configuration D.N,
    jointSpinWeight D q z σ * jointSpinWeight D q z τ *
      clip (endpointWidth D.N) (overlap D.N σ τ - expectedSelfOverlap D q)

def clipMean (D : Trial) (q : Level) := ∫ z, pairClip D q z ∂physicalLaw D

def centeredPairClip (D : Trial) (q : Level) (σ τ : Configuration D.N) :=
  clip (endpointWidth D.N) (overlap D.N σ τ - expectedSelfOverlap D q) - clipMean D q

def projectedClip (D : Trial) (q : Level) (z : Sample D) := pairClip D q z - clipMean D q

def clipResidual (D : Trial) (q : Level) (z : Sample D) (σ τ : Configuration D.N) :=
  centeredPairClip D q σ τ - projectedClip D q z

def clippedCovariance (D : Trial) (p q : Level) :=
  ∫ z, centeredSelf D p z * projectedClip D q z ∂physicalLaw D

def windowSelf (D : Trial) (π : Measure Level) (z : Sample D) := ∫ q, centeredSelf D q z ∂π

def windowScore (D : Trial) (π : Measure Level) (z : Sample D) :=
  ∫ q, 2*spinScore D q z - expectedSelfOverlap D q ∂π

def pinEnergy (D : Trial) (r : ℝ) (π : Measure Level) (z : Sample D) :=
  (4/r)* ∫ q, (∑ σ : Configuration D.N, jointSpinWeight D q z σ *
    (centeredScore D q (z.1,σ))^2) ∂π

def occurrenceVariation (Λ : List (SignedMeasure (Level × Level))) :=
  (Λ.map (fun signed => signed.totalVariation)).sum

def JointDomination (π : Measure (Level × Level)) (C : ℝ)
    (selectors : ℕ → ℕ → List (SignedMeasure (Level × Level))) : Prop :=
  ∀ j k, occurrenceVariation (selectors j k) ≤ ENNReal.ofReal C • π

def OccurrenceBounds (D : Trial) (i : ℕ) (C : ℝ)
    (Λ : List (SignedMeasure (Level × Level))) : Prop :=
  let ν := (freeMeasure D).restrict (cdfBand D i)
  (occurrenceVariation Λ).map Prod.fst ≤ ENNReal.ofReal C • ν ∧
  (occurrenceVariation Λ).map Prod.snd ≤ ENNReal.ofReal C • ν

def signedIntegral {E : Type} [MeasurableSpace E] (signed : SignedMeasure E) (f : E → ℝ) :=
  (∫ x, f x ∂signed.toJordanDecomposition.posPart) - ∫ x, f x ∂signed.toJordanDecomposition.negPart

def protectedTree : FourPapersCommon.FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance (.fork (.advance .leaf) (.advance .leaf)))
    (.fork (.advance (.advance .leaf)) (.advance (.advance .leaf))))

def protectedSchedule (p q : Level) : ℕ → Level
  | 0 => 1
  | 1 => p
  | 2 => q
  | _ => 0

abbrev ColumnSample (D : Trial) := QuantitativePaper.Couplings (D.N+1) ×
  FourPapersCommon.FiniteTerminalGenealogy.Records
    (QuantitativePaper.VectorBrownianSample (D.N+1)) (Configuration (D.N+1)) protectedTree

def columnCovariance (D : Trial) (p q : Level) (θ : Fin D.N → ℝ) :=
  let P := rawLaw (columnRow D θ) (protectedSchedule p q) protectedTree
  let spins := FourPapersCommon.FiniteTerminalGenealogy.spins
    (E := QuantitativePaper.VectorBrownianSample (D.N+1))
    (S := Configuration (D.N+1)) protectedTree
  let active := fun z : ColumnSample D => Paper.spinSign ((spins z.2).1.1 ⟨D.N,by omega⟩) *
    Paper.spinSign ((spins z.2).1.2 ⟨D.N,by omega⟩)
  let prior := fun z : ColumnSample D => centeredPairClip D q
    (fun i => (spins z.2).2.1 ⟨i.val,by omega⟩)
    (fun i => (spins z.2).2.2 ⟨i.val,by omega⟩)
  (∫ z, active z * prior z ∂P) - (∫ z, active z ∂P)*(∫ z, prior z ∂P)

def columnResponse (D : Trial) (p q : Level) :=
  let P := incidentVariance D/(2*(D.N:ℝ)) * ∑ i : Fin D.N,
    deriv (deriv (fun x : ℝ => columnCovariance D p q (fun j => if j = i then x else 0))) 0
  (((D.N:ℝ)-1)/(D.N:ℝ))*P -
    responseFactor D*imageMultiplier D (varianceMap D p)*clippedCovariance D p q

def commonDifference (D : Trial) (X : IndexedTest) (F : Level → Level → ℝ) :=
  ∫ z, D.ρ / multiplierGap D z.2 * (F z.2 z.2 - F z.1 z.2) ∂orderedTest X

def recoveryTerm (D : Trial) (X : IndexedTest) :=
  commonDifference D X (fun p q => multiplierGap D p * clippedCovariance D p q)

def orderedOverflow (D : Trial) (π : Measure (Level × Level)) (b : ℝ) :=
  ∫ z, (∫ y, (max 0 (|centeredSelf D z.1 y| - 2*|centeredSelf D z.2 y| - b))^2
    ∂physicalLaw D) ∂π

def reservedClip (D : Trial) (q : Level) (b x y : ℝ) :=
  clip (endpointWidth D.N) x * clip (2*|x|+b) y - clipMean D q*y

def JointSpinVersionStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ →
    (∀ σ, Measurable (fun z : Level × Sample D => jointSpinWeight D z.1 z.2 σ)) ∧
    ∀ (q : Level) (σ : Configuration D.N), ∀ᵐ z ∂physicalLaw D,
      jointSpinWeight D q z σ = (terminalKernel D q z).real {σ}

end SKUpper
