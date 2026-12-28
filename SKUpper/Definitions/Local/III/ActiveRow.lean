module
public import SKUpper.Definitions.Local.III.Source
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators Classical
namespace SKUpper

def prescribedOriginal (D : Trial) (p : Level) : Prop := p ∈ physicalInterior ∩ freeSupport D

def orderedOriginals (D : Trial) (p q : Level) : Prop :=
  prescribedOriginal D p ∧ prescribedOriginal D q ∧ q ≤ p

def sourceFace (x y : ℝ) : SourceParameters := ![sourceParameter x, sourceParameter y]

def activeRowValue (D : Trial) (tag : MarkedTest) (p q : Level) (x y : ℝ) : ℝ :=
  probeTest D tag p q (sourceFace x y)

def activePureRow (D : Trial) (tag : MarkedTest) (p q : Level) (x : ℝ) : ℝ :=
  activeRowValue D tag p q x 0

def activeMixedRow (D : Trial) (tag : MarkedTest) (p q : Level) (y : ℝ) : ℝ :=
  derivWithin (fun x => activeRowValue D tag p q x y) (Icc 0 1) 0

def activeRowPrefactor (D : Trial) : MarkedTest → ℝ
  | .oneOriginal => 1
  | .protectedPair => ((D.N : ℝ)-1)/(D.N : ℝ)

def quadraticCorner (D : Trial) (tag : MarkedTest) (p q : Level) : ℝ :=
  match tag with
  | .oneOriginal => oneOriginalQuadratic D p
  | .protectedPair => orderedQuadratic D p q

def rawProtectedTest (D : Trial) (q : Level) (full : Bool) (σ τ : SourceSpin D) : ℝ :=
  clip (endpointWidth D.N)
    ((if full then sourceFullOverlap D 1 σ τ else sourceRestOverlap D σ τ) - expectedSelfOverlap D q) -
    clipMean D q

def restoredDefect (D : Trial) (full : Bool) (z : Level) (σ τ : SourceSpin D) : ℝ :=
  if full then sourceFullOverlap D 1 σ τ - expectedSelfOverlap D z else sourceDefect D z σ τ

def appendRestMoment {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (full : Bool) (σ : Fin X.arity → SourceSpin D) : ℝ :=
  let G := X.history.original
  let value := fun ab : Fin X.arity × Fin X.arity =>
    restoredDefect D full (meetLevel G.level (G.labels ab.1) (G.labels ab.2)) (σ ab.1) (σ ab.2)
  value X.first * value X.second

def restCovarianceAt {D : Trial} {k : ℕ} (H : HistoryTree k) (f h : SourceTest D k)
    (x : ℝ) : ℝ :=
  originalTestValue D (sourceFace 0 x) H.original (fun σ => f σ * h σ) -
    originalTestValue D (sourceFace 0 x) H.original f * originalTestValue D (sourceFace 0 x) H.original h

def activeQuadratic (D : Trial) (tag : MarkedTest) (p q : Level) (x : ℝ) : ℝ :=
  match tag with
  | .oneOriginal =>
    if h : Nonempty (singleForkAppendsChoice D p) then
      let A := (Classical.choice h).val
      connectedQuadraticWith D false A 0 1 (fun X =>
        originalTestValue D (sourceFace 0 x) X.history.original (appendRestMoment X false))
    else 0
  | .protectedPair =>
    if h : Nonempty (protectedAppendsChoice D p q) then
      let A := (Classical.choice h).val
      connectedQuadraticWith D true A 0 1 (fun X =>
        restCovarianceAt X.history (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
          (appendRestMoment X false) x)
    else 0

structure SplitRawTreeTest (D : Trial) where
  arity : ℕ
  history : HistoryTree arity
  scalarTest : SourceTest D arity
  restTest : SourceTest D arity

def SplitRawTreeTest.value {D : Trial} (X : SplitRawTreeTest D) (x : ℝ) : ℝ :=
  originalTestValue D (sourceFace 0 0) X.history.original X.scalarTest *
    originalTestValue D (sourceFace 0 x) X.history.original X.restTest

def SplitRawTreeTest.insert {D : Trial} (X : SplitRawTreeTest D)
    (B : AddressedAppend X.history) (color : Fin 2) (full : Bool) : SplitRawTreeTest D :=
  ⟨B.arity, B.after, insertedTest B X.scalarTest (sourcePairTest D color (fun _ _ _ => 1)),
    insertedTest B X.restTest (restoredDefect D full)⟩

def splitIndependentRawTest (D : Trial) (G : HistoryTree 2) (color : Fin 2) (full : Bool) : SplitRawTreeTest D :=
  ⟨2, G, (rawIndependentTest D G (sourcePairTest D color (fun _ _ _ => 1))).test,
    (rawIndependentTest D G (restoredDefect D full)).test⟩

def splitEvaluationFor {D : Trial} (X : SplitRawTreeTest D) (A : AddressedSource D X.history)
    (color : Fin 2) (full : Bool) (receive : List (SplitRawTreeTest D) → ℝ) : ℝ :=
  let insert := fun B => receive [X.insert B color full]
  rankedSourceEvaluation D X.history.skeleton {
    oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
    oldFresh := fun i b => insert (A.oldFresh i b)
    separate := fun b c => insert (A.separate b c)
    same := fun b => insert (A.same b)
    branch := fun b w => insert (A.branch b w)
    independent := fun w => receive [X, splitIndependentRawTest D (A.independent w) color full] }

def splitSourceProduct {D : Trial} (A : SourceChoices D) (color : Fin 2) (full : Bool)
    (receive : List (SplitRawTreeTest D) → ℝ) : List (SplitRawTreeTest D) → ℝ
  | [] => 0
  | X :: Xs => splitEvaluationFor X (A X.arity X.history) color full (fun Ys => receive (Ys ++ Xs)) +
    splitSourceProduct A color full (fun Ys => receive (X :: Ys)) Xs

def splitSourceJet {D : Trial} (A : SourceChoices D) (x : ℝ) (full : Bool) :
    List (Fin 2) → List (SplitRawTreeTest D) → ℝ
  | [], factors => (factors.map (fun f => f.value x)).prod
  | color :: colors, factors => incidentVariance D / 2 *
    splitSourceProduct A color full (splitSourceJet A x full colors) factors

def realizedChoices (D : Trial) := {A : SourceChoices D // RealizedSourceChoices D A}

def chooseSourceValue (D : Trial) (f : SourceChoices D → ℝ) : ℝ :=
  if h : Nonempty (realizedChoices D) then f (Classical.choice h).val else 0

def activeSplitCorner (D : Trial) (tag : MarkedTest) (p q : Level) (moves : List (Fin 2))
    (x : ℝ) (full : Bool) : ℝ :=
  chooseSourceValue D fun A =>
    match tag with
    | .oneOriginal =>
      if h : Nonempty (singleForkAppendsChoice D p) then
        let H := (Classical.choice h).val.base
        let e := fun σ : Fin 2 → SourceSpin D => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
        splitSourceJet A x full moves [⟨2, H, e, fun _ => 1⟩]
      else 0
    | .protectedPair =>
      if h : Nonempty (protectedAppendsChoice D p q) then
        let H := (Classical.choice h).val.base
        let e := fun σ : Fin 4 → SourceSpin D => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
        let F := fun σ : Fin 4 → SourceSpin D => rawProtectedTest D q full (σ 2) (σ 3)
        splitSourceJet A x full moves [⟨4, H, e, F⟩] -
          splitSourceJet A x full moves [⟨4, H, e, fun _ => 1⟩, ⟨4, H, fun _ => 1, F⟩]
      else 0

def quadraticRestorationSlope (D : Trial) (tag : MarkedTest) (p q : Level) (x : ℝ) (full : Bool) : ℝ :=
  chooseSourceValue D fun A =>
    let derivative := fun X => splitSourceJet A x full [1] X
    match tag with
    | .oneOriginal =>
      if h : Nonempty (singleForkAppendsChoice D p) then
        let C := (Classical.choice h).val
        connectedQuadraticWith D false C 0 1 (fun X =>
          derivative [⟨X.arity, X.history, fun _ => 1, appendRestMoment X full⟩])
      else 0
    | .protectedPair =>
      if h : Nonempty (protectedAppendsChoice D p q) then
        let C := (Classical.choice h).val
        connectedQuadraticWith D true C 0 1 (fun X =>
          let F := fun σ : Fin X.arity → SourceSpin D => rawProtectedTest D q full (σ (X.original 2)) (σ (X.original 3))
          let f := appendRestMoment X full
          derivative [⟨X.arity, X.history, fun _ => 1, fun σ => F σ * f σ⟩] -
            derivative [⟨X.arity, X.history, fun _ => 1, F⟩, ⟨X.arity, X.history, fun _ => 1, f⟩])
      else 0

def activeCubic (D : Trial) (tag : MarkedTest) (p q : Level) (x : ℝ) (full : Bool) : ℝ :=
  activeRowPrefactor D tag *
    (activeSplitCorner D tag p q [0,0,0] x full / 6 - activeSplitCorner D tag p q [0,1,1] x full / 2) -
    quadraticRestorationSlope D tag p q x full

def pureFourthTaylorPrice (D : Trial) (tag : MarkedTest) (p q : Level) : ℝ :=
  activeRowPrefactor D tag * fourthTaylorTerms
    (iteratedDerivWithin 4 (activePureRow D tag p q) (Icc 0 1))
    (iteratedDerivWithin 3 (activeMixedRow D tag p q) (Icc 0 1))

def restoredFourthTaylorPrice (D : Trial) (tag : MarkedTest) (p q : Level) : ℝ :=
  quadraticRestoration 0 (iteratedDerivWithin 2 (activeQuadratic D tag p q) (Icc 0 1)) +
    cubicRestoration (derivWithin (fun x => activeCubic D tag p q x false) (Icc 0 1))

def signedHigherRemainder (D : Trial) (tag : MarkedTest) (p q : Level) : ℝ :=
  activeCubic D tag p q 1 true + pureFourthTaylorPrice D tag p q + restoredFourthTaylorPrice D tag p q

end SKUpper
