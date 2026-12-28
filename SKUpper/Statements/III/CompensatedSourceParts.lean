module
public import SKUpper.Definitions.Local.III.Source

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def CompensatedSourceLabelledRowLikelihoodStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ ζ : SourceParameters,
    let R := twoProbeRow D ζ
    let G := H.original
    let μ := referenceTreeLaw ((D.N-1)+2) k H
    Measurable (sourceLogDensity D ζ H) ∧
    Integrable (fun z => Real.exp (sourceLogDensity D ζ H z)) μ ∧
    rawLaw R G.level G.tree = μ.withDensity (fun z => ENNReal.ofReal (Real.exp (sourceLogDensity D ζ H z))) ∧
    IsProbabilityMeasure (rawLaw R G.level G.tree) ∧ 0 < rootNormalizer R

def CompensatedSourceVertexAtomChargesStatement : Prop :=
  FieldClusterDegreeStatement ∧ AddressRankMeasureStatement ∧ AddressMassStatement ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k) (i : Fin (H.vertices+1)), 0 < k →
    let q := H.skeleton.level i
    let j := outgoingCount H.skeleton i
    let atom := (freeMeasure D).real {q}
    vertexCharge D H.skeleton i = (j : ℝ) * cdf D q - (cdf D q - atom) ∧
    (q = 0 → cdf D q - atom = D.s) ∧
    (q = 1 → vertexCharge D H.skeleton i = (j : ℝ) - (D.profile.val : Measure Level).real (Iio q)) ∧
    (tag ≠ .ordinary → atom = 0 ∧ (q = 0 → cdf D q = D.s) ∧
      (q = 1 → (D.profile.val : Measure Level).real (Iio q) = 1))

def CompensatedSourceIncidentBondHeatStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2),
    let R := twoProbeRow D ζ
    (∀ (i : Fin (D.N-1)) (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ),
      let f := sourceIncidentFeature D color i
      let edge := sourceEdge D color i
      let U := fun u : ℝ => rowPotential (rowBondPerturbation R edge u) g a x
      let m := sourceConditionalMean R g a x f
      HasDerivAt U m 0 ∧
      HasDerivAt (deriv U) (1 - cdf D a*m^2 -
        ∫ r in Ioi a, sourceFutureSquare R g a r x f ∂freeMeasure D) 0) ∧
    ∀ (X : RawTreeTest D), 0 < X.arity → ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
      HasDerivWithinAt (fun x => rowTestValue D (incidentOnlyRow D ζ color x) X.history.original X.test)
        (incidentVariance D / 2 * sourceEvaluationFor X A
          (sourcePairTest D color (fun _ => sourceRestOverlap D))
          (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ)

def CompensatedSourceCompensatingFieldHeatStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (ζ : SourceParameters) (color : Fin 2),
    let R := twoProbeRow D ζ
    (∀ (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ),
      let f := sourceProbeFeature D color
      let U := fun u : ℝ => rowPotential R g a (rowFieldPerturbation x (probeSite D color) u)
      let m := sourceConditionalMean R g a x f
      HasDerivAt U m 0 ∧
      HasDerivAt (deriv U) (1 - cdf D a*m^2 -
        ∫ r in Ioi a, sourceFutureSquare R g a r x f ∂freeMeasure D) 0 ∧
      HasDerivWithinAt (fun u => rowPotential (compensatingOnlyRow D ζ color u) g a x)
        (-incidentVariance D / 2 * (1 - extendedMean D a * (deriv (deriv U) 0 + cdf D a*m^2) -
          ∫ r in Ioi a, extendedMean D r * sourceFutureSquare R g a r x f ∂freeMeasure D))
        (Icc 0 1) (ζ color : ℝ)) ∧
    ∀ (X : RawTreeTest D), 0 < X.arity → ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
      HasDerivWithinAt (fun x => rowTestValue D (compensatingOnlyRow D ζ color x) X.history.original X.test)
        (-(incidentVariance D / 2) * sourceEvaluationFor X A
          (sourcePairTest D color (fun q _ _ => extendedMean D q))
          (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ)

def CompensatedSourceOldAndFreshAttachmentsStatement : Prop :=
  PrescribedHistoryExistenceStatement ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∃ A : SourceChoices D, RealizedSourceChoices D A

def CompensatedSourceStrictFutureAttachmentsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
    let ω := addressRankMeasure D H.skeleton
    (∀ᵐ a ∂ω, let q := (choiceAddress D H.skeleton a).2
      cdf D q + (freeMeasure D).real (Ioi q) = 1) ∧
    Integrable (fun a => cdf D (choiceAddress D H.skeleton a).2) ω ∧
    Integrable (fun a => (freeMeasure D).real (Ioi (choiceAddress D H.skeleton a).2)) ω ∧
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 ∂ω) +
      (∫ a, (freeMeasure D).real (Ioi (choiceAddress D H.skeleton a).2) ∂ω) = (k : ℝ)-D.s

def CompensatedSourceIndependentNormalizerStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ (A : AddressedSource D H), CanonicalAppendGeometry A →
  ∀ (ζ : SourceParameters) (color : Fin 2),
    (∀ P : SourceTest D k,
      let F := rankedSourceTests D A ζ color P
      RankedSourceIntegrable D H.skeleton F ∧
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
        (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) (ζ color : ℝ)) ∧
    ∀ (j : ℕ) (P : Fin j → SourceTest D k), 0 < j →
      let insert := fun B : AddressedAppend H =>
        let X : RawTreeTest D := ⟨k, H, fun _ => 1⟩
        let G := X.insert B (sourcePairTest D color (sourceDefect D))
        sourceConnectedValue B.after ζ (Fin.lastCases G.test (fun i σ => P i (σ ∘ B.keep.spin)))
      let F : RankedSourceTests H.vertices k := {
        oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
        oldFresh := fun i b => insert (A.oldFresh i b)
        separate := fun b c => insert (A.separate b c)
        same := fun b => insert (A.same b)
        branch := fun b w => insert (A.branch b w)
        independent := fun _ => 0 }
      RankedSourceIntegrable D H.skeleton F ∧
      HasDerivWithinAt (fun x => sourceConnectedValue H (sourceAxis ζ color x) P)
        (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) (ζ color : ℝ)

def CompensatedSourcePrunedRecordLawStatement : Prop :=
  SkeletonExistenceStatement ∧ SameOriginalTerminalStatement ∧ RowPathCompositionStatement ∧
    OriginalMarginalStatement ∧ OldObservationLawStatement ∧ ObservedAddressStatement

def CompensatedSourceMarkedLimitWithAtomsStatement : Prop :=
  RetainedMeshExistenceStatement ∧ RetainedGridConvergenceStatement ∧ RetainedGridRankFiberStatement ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag → tag ≠ .ordinary →
    (∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) ∧
    (∀ᵐ ww ∂(freeRanks D.s).prod (freeRanks D.s), freeQuantile D ww.1 ≠ freeQuantile D ww.2)

def CompensatedSourceRepeatedSourceJetStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  ∀ (A : SourceChoices D), RealizedSourceChoices D A →
  ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
  ∀ (moves : List (Fin 2)) (ζ : SourceParameters) (color : Fin 2), moves.length < 4 →
    let value := fun x => sourceJet A (sourceAxis ζ color x) moves factors
    let slope := fun x => sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors
    ContinuousOn slope (Icc 0 1) ∧
    (∀ a b : Level, a ≤ b → value b - value a = ∫ x in (a : ℝ)..(b : ℝ), slope x) ∧
    HasDerivWithinAt value (slope (ζ color : ℝ)) (Icc 0 1) (ζ color : ℝ)

def CompensatedSourcePositiveTreeComparisonStatement : Prop :=
  ∀ (β : ℝ), 1 < β → ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β → sourceTestDomain D K tag →
  ∀ (H : HistoryTree k) (P : SourceTest D k), (∀ σ, 0 ≤ P σ) →
    (∀ (ζ : SourceParameters) (color : Fin 2), ∃ d : ℝ,
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P) d
        (Icc 0 1) (ζ color : ℝ) ∧ |d| ≤ C * originalTestValue D ζ H.original P) ∧
    (∀ (ζ : SourceParameters) (color : Fin 2) (x y : Level),
      originalTestValue D (sourceAxis ζ color x) H.original P ≤
        Real.exp C * originalTestValue D (sourceAxis ζ color y) H.original P) ∧
    ∀ ζ η : SourceParameters, originalTestValue D ζ H.original P ≤
      Real.exp (2*C) * originalTestValue D η H.original P

end SKUpper
