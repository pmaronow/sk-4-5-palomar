module
public import SKUpper.Route.Marked.ThirdNativeLast
public import SKUpper.Route.RestorationSlopeExteriorTerms
public import SKUpper.Statements.III.CompensatedSourceParts

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

open SKUpper.Route.RestorationNative (Protection)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def restoredScalarPair (D : Trial) {k : ℕ} {H : HistoryTree k}
    (B : AddressedAppend H) (color : Fin 2) : ℝ :=
  originalTestValue D (sourceFace 0 0) B.after.original (fun σ =>
    sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second))

def restoredRestValue {D : Trial} (X : SplitRawTreeTest D) (B : AddressedAppend X.history) : ℝ :=
  originalTestValue D (sourceFace 0 1) B.after.original
    (insertedTest B X.restTest (restoredDefect D true))

def unrestoredRestValue {D : Trial} (X : SplitRawTreeTest D) : ℝ :=
  originalTestValue D (sourceFace 0 1) X.history.original X.restTest

theorem insertedRestorationEndpoint_eq {D : Trial} (X : SplitRawTreeTest D)
    (B : AddressedAppend X.history) (color : Fin 2) (hX : X.scalarTest = fun _ => 1) :
    (X.insert B color true).value 1 = restoredScalarPair D B color * restoredRestValue X B := by
  unfold SplitRawTreeTest.value SplitRawTreeTest.insert restoredScalarPair restoredRestValue
  have hEq : insertedTest B X.scalarTest (sourcePairTest D color (fun _ _ _ => 1)) =
      fun σ => sourceProbeFeature D color (σ B.first) * sourceProbeFeature D color (σ B.second) := by
    funext σ
    simp [insertedTest, sourcePairTest, hX]
  exact congrArg (· * restoredRestValue X B) (congrArg (originalTestValue D (sourceFace 0 0) B.after.original) hEq)

theorem unrestoredEndpoint_eq (normal : RawNormalizationStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (dom : sourceTestDomain D K tag) (X : SplitRawTreeTest D) (hX : X.scalarTest = fun _ => 1) :
    X.value 1 = unrestoredRestValue X := by
  let G := X.history.original
  let μ := rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree
  let : IsProbabilityMeasure μ := (normal D K tag dom.2.1 dom.2.2 (sourceFace 0 0)).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hs : originalTestValue D (sourceFace 0 0) G (fun _ => 1) = 1 := by
    change (∫ _, (1 : ℝ) ∂μ) = 1
    rw [integral_const, probReal_univ, one_smul]
  unfold SplitRawTreeTest.value unrestoredRestValue
  rw [hX, show originalTestValue D (sourceFace 0 0) X.history.original (fun _ => 1) = 1 from hs, one_mul]

theorem restoredEndpoint_single_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (X : SplitRawTreeTest D)
    (color : Fin 2) (hX : X.scalarTest = fun _ => 1) :
    splitSourceJet A 1 true [color] [X] = incidentVariance D / 2 *
      withinMoveIntegral (D := D) X.history (fun v =>
        let B := v.apply (A X.arity X.history)
        restoredScalarPair D B color * restoredRestValue X B) := by
  rw [endpointJet_eq dom A [color]]
  simp only [endpointJet, endpointLast, List.nil_append, List.append_nil, add_zero, endpointFactors,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, insertedRestorationEndpoint_eq X _ color hX]

theorem restoredEndpoint_pair_eq (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    (A : SourceChoices D) (X Y : SplitRawTreeTest D) (color : Fin 2)
    (hX : X.scalarTest = fun _ => 1) (hY : Y.scalarTest = fun _ => 1) :
    splitSourceJet A 1 true [color] [X,Y] = incidentVariance D / 2 * (
      withinMoveIntegral (D := D) X.history (fun v =>
        let B := v.apply (A X.arity X.history)
        (restoredScalarPair D B color * restoredRestValue X B) * unrestoredRestValue Y) +
      withinMoveIntegral (D := D) Y.history (fun v =>
        let B := v.apply (A Y.arity Y.history)
        unrestoredRestValue X * (restoredScalarPair D B color * restoredRestValue Y B))) := by
  rw [endpointJet_eq dom A [color]]
  simp only [endpointJet, endpointLast, List.nil_append, List.append_nil, List.cons_append, add_zero,
    endpointFactors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    insertedRestorationEndpoint_eq X _ color hX, insertedRestorationEndpoint_eq Y _ color hY,
    unrestoredEndpoint_eq normal dom X hX, unrestoredEndpoint_eq normal dom Y hY]

end SKUpper.Route.MarkedHeat.ThirdNative
