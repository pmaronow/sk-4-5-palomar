module
public import SKUpper.Route.Marked.ThirdNativeSingleton

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative

def endpointFactors {D : Trial} (xs : List (SplitRawTreeTest D)) : ℝ :=
  (xs.map (fun X => X.value 1)).prod

theorem lastEvaluation_eq_within {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (pre post : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D)
    (A : AddressedSource D X.history) (c : Fin 2) :
    splitEvaluationFor X A c true (fun ys => endpointFactors (pre ++ (ys ++ post))) =
      withinMoveIntegral (D := D) X.history (fun v => endpointFactors
        (pre ++ ([X.insert (v.apply A) c true] ++ post))) := by
  have hz (w : ℝ) : endpointFactors (pre ++ ([X,splitIndependentRawTest D (A.independent w) c true] ++ post)) = 0 := by
    simp [endpointFactors,List.prod_append,splitIndependent_endpoint_zero dom]
  simp only [splitEvaluationFor,hz,withinMoveIntegral,WithinMove.apply]

def endpointLast {D : Trial} (A : SourceChoices D) (c : Fin 2) :
    List (SplitRawTreeTest D) → List (SplitRawTreeTest D) → ℝ
  | _, [] => 0
  | pre, X::post =>
    withinMoveIntegral (D := D) X.history (fun v => endpointFactors
      (pre ++ ([X.insert (v.apply (A X.arity X.history)) c true] ++ post))) +
    endpointLast A c (pre ++ [X]) post

theorem endpointLast_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (c : Fin 2)
    (pre post : List (SplitRawTreeTest D)) :
    splitSourceProduct A c true (fun ys => endpointFactors (pre ++ ys)) post =
      endpointLast A c pre post := by
  induction post generalizing pre with
  | nil => rfl
  | cons X xs ih =>
    simp only [splitSourceProduct,endpointLast]
    rw [lastEvaluation_eq_within dom]
    congr 1
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (pre ++ [X])

def endpointJet {D : Trial} (A : SourceChoices D) : List (Fin 2) → List (SplitRawTreeTest D) → ℝ
  | [], xs => endpointFactors xs
  | [c], xs => incidentVariance D / 2 * endpointLast A c [] xs
  | c::d::cs, xs => incidentVariance D / 2 * splitSourceProduct A c true (endpointJet A (d::cs)) xs

theorem endpointJet_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (cs : List (Fin 2)) :
    ∀ xs, splitSourceJet A 1 true cs xs = endpointJet A cs xs := by
  induction cs with
  | nil => intro xs; rfl
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro xs
      exact congrArg (incidentVariance D / 2 * ·) (endpointLast_eq dom A c [] xs)
    | cons d ds =>
      intro xs
      change incidentVariance D / 2 * splitSourceProduct A c true (splitSourceJet A 1 true (d::ds)) xs = _
      rw [funext ih]
      rfl

end SKUpper.Route.MarkedHeat.ThirdNative
