module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

abbrev SourceParameters := Fin 2 → Level

abbrev SourceSpin (D : Trial) := Configuration ((D.N - 1) + 2)

abbrev SourceTest (D : Trial) (k : ℕ) := (Fin k → SourceSpin D) → ℝ

abbrev SourceChoices (D : Trial) :=
  ∀ (k : ℕ) (H : HistoryTree k), AddressedSource D H

def RealizedSourceChoices (D : Trial) (A : SourceChoices D) : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → CanonicalAppendGeometry (A k H) ∧
    ∀ ζ color P, RankedSourceIntegrable D H.skeleton (rankedSourceTests D (A k H) ζ color P)

def sourceParameter (x : ℝ) : Level := projIcc 0 1 (by norm_num) x

def sourceAxis (ζ : SourceParameters) (color : Fin 2) (x : ℝ) : SourceParameters :=
  Function.update ζ color (sourceParameter x)

def sourceTestDomain (D : Trial) (K : Constants D.β) (tag : TrialClass) : Prop :=
  1 < D.β ∧ 2 ≤ D.N ∧ SectionFive D K tag

def referenceContinuation (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Measure (FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T) :=
  match T with
  | .leaf => Measure.count
  | .fork S U => (referenceContinuation m S).prod (referenceContinuation m U)
  | .advance U => (vectorBrownianMeasure m).prod (referenceContinuation m U)
termination_by structural T

abbrev RowRecord (m k : ℕ) (H : HistoryTree k) :=
  Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) H.original.tree

def referenceTreeLaw (m k : ℕ) (H : HistoryTree k) : Measure (RowRecord m k H) :=
  (couplingLaw m).prod (referenceContinuation m H.original.tree)

def sourceAddressField {m k : ℕ} (R : CascadeRow m) (H : HistoryTree k)
    (a : TreeAddress H.vertices) (z : RowRecord m k H) : Fin m → ℝ :=
  if h : ∃ i : Fin k, onAncestry H.skeleton a.1 (H.skeleton.terminal i) then
    fieldAlong R H.original.level H.original.tree (H.original.labels h.choose) 0 z.2 a.2
  else 0

def sourceLogDensity (D : Trial) (ζ : SourceParameters) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) : ℝ :=
  let R := twoProbeRow D ζ
  (∑ i : Fin k, rowEnergy R z.1
    (fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 1)
    (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2)) -
  (∫ a, rowPotential R z.1 a.2 (sourceAddressField R H a z) ∂addressMeasure D H.skeleton) -
  Real.log (rootNormalizer R)

def sourceEdge (D : Trial) (color : Fin 2) (i : Fin (D.N-1)) : Edge ((D.N-1)+2) :=
  ⟨(⟨i.val, by omega⟩, ⟨(D.N-1)+color.val, by omega⟩), by
    change i.val < (D.N-1)+color.val
    omega⟩

def rowBondPerturbation {m : ℕ} (R : CascadeRow m) (e : Edge m) (x : ℝ) : CascadeRow m :=
  { R with bondShift := fun j => if j = e then R.bondShift j + x else R.bondShift j }

def rowFieldPerturbation {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (u : ℝ) :=
  Function.update x i (x i + u)

def incidentOnlyRow (D : Trial) (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :=
  { twoProbeRow D ζ with bondVar := (twoProbeRow D (sourceAxis ζ color x)).bondVar }

def compensatingOnlyRow (D : Trial) (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :=
  { twoProbeRow D ζ with clock := (twoProbeRow D (sourceAxis ζ color x)).clock }

def sourcePathLaw {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) : Measure (VectorBrownianSample m × Configuration m) :=
  (freshEdge R g a 1 x).bind (fun w =>
    (rowGibbs R g (edgeField R a x w 1)).map (fun σ => (w, σ)))

def sourceConditionalMean {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) (F : Configuration m → ℝ) : ℝ :=
  ∫ z, F z.2 ∂sourcePathLaw R g a x

def sourceFutureSquare {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a r : Level)
    (x : Fin m → ℝ) (F : Configuration m → ℝ) : ℝ :=
  ∫ w, (sourceConditionalMean R g r (edgeField R a x w r) F)^2 ∂freshEdge R g a r x

def probeSite (D : Trial) (color : Fin 2) : Fin ((D.N-1)+2) :=
  ⟨(D.N-1)+color.val, by omega⟩

def sourceIncidentFeature (D : Trial) (color : Fin 2) (i : Fin (D.N-1)) (σ : SourceSpin D) : ℝ :=
  Paper.spinSign (σ (probeSite D color)) * Paper.spinSign (σ ⟨i.val, by omega⟩)

def sourceProbeFeature (D : Trial) (color : Fin 2) (σ : SourceSpin D) : ℝ :=
  Paper.spinSign (σ (probeSite D color))

def sourceRestOverlap (D : Trial) (σ τ : SourceSpin D) : ℝ :=
  overlap (D.N-1) (fun i => σ ⟨i.val, by omega⟩) (fun i => τ ⟨i.val, by omega⟩)

def sourceFullOverlap (D : Trial) (color : Fin 2) (σ τ : SourceSpin D) : ℝ :=
  (((D.N-1 : ℕ) : ℝ) * sourceRestOverlap D σ τ +
    sourceProbeFeature D color σ * sourceProbeFeature D color τ) / (D.N : ℝ)

def sourceDefect (D : Trial) (z : Level) (σ τ : SourceSpin D) : ℝ :=
  sourceRestOverlap D σ τ - extendedMean D z

def rowTestValue (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) : ℝ :=
  ∫ y, P (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2)
    ∂rawLaw R G.level G.tree

def insertedTest {D : Trial} {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (P : SourceTest D k) (F : Level → SourceSpin D → SourceSpin D → ℝ) : SourceTest D A.arity :=
  let G := A.after.original
  let z := meetLevel G.level (G.labels A.first) (G.labels A.second)
  fun σ => P (σ ∘ A.keep.spin) * F z (σ A.first) (σ A.second)

def sourcePairTest (D : Trial) (color : Fin 2) (F : Level → SourceSpin D → SourceSpin D → ℝ)
    (z : Level) (σ τ : SourceSpin D) : ℝ :=
  sourceProbeFeature D color σ * sourceProbeFeature D color τ * F z σ τ

structure RawTreeTest (D : Trial) where
  arity : ℕ
  history : HistoryTree arity
  test : SourceTest D arity

def RawTreeTest.value {D : Trial} (X : RawTreeTest D) (ζ : SourceParameters) : ℝ :=
  originalTestValue D ζ X.history.original X.test

def RawTreeTest.insert {D : Trial} (X : RawTreeTest D) (B : AddressedAppend X.history)
    (F : Level → SourceSpin D → SourceSpin D → ℝ) : RawTreeTest D :=
  ⟨B.arity, B.after, insertedTest B X.test F⟩

def rawIndependentTest (D : Trial) (G : HistoryTree 2)
    (F : Level → SourceSpin D → SourceSpin D → ℝ) : RawTreeTest D :=
  ⟨2, G, fun σ => F (meetLevel G.original.level (G.original.labels 0) (G.original.labels 1))
    (σ 0) (σ 1)⟩

def sourceEvaluationFor {D : Trial} (X : RawTreeTest D) (A : AddressedSource D X.history)
    (F : Level → SourceSpin D → SourceSpin D → ℝ) (receive : List (RawTreeTest D) → ℝ) : ℝ :=
  let insert := fun B => receive [X.insert B F]
  rankedSourceEvaluation D X.history.skeleton {
    oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
    oldFresh := fun i b => insert (A.oldFresh i b)
    separate := fun b c => insert (A.separate b c)
    same := fun b => insert (A.same b)
    branch := fun b w => insert (A.branch b w)
    independent := fun w => receive [X, rawIndependentTest D (A.independent w) F] }

def differentiateSourceProduct {D : Trial} (A : SourceChoices D) (color : Fin 2)
    (receive : List (RawTreeTest D) → ℝ) : List (RawTreeTest D) → ℝ
  | [] => 0
  | X :: Xs => sourceEvaluationFor X (A X.arity X.history)
      (sourcePairTest D color (sourceDefect D)) (fun Ys => receive (Ys ++ Xs)) +
    differentiateSourceProduct A color (fun Ys => receive (X :: Ys)) Xs

def sourceJet {D : Trial} (A : SourceChoices D) (ζ : SourceParameters) :
    List (Fin 2) → List (RawTreeTest D) → ℝ
  | [], factors => (factors.map (fun f => f.value ζ)).prod
  | color :: colors, factors => incidentVariance D / 2 *
    differentiateSourceProduct A color (sourceJet A ζ colors) factors

def sourceConnectedValue {D : Trial} {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters)
    {j : ℕ} (P : Fin j → SourceTest D k) : ℝ :=
  let M := fun u : Finset (Fin j) => originalTestValue D ζ H.original (fun σ => ∏ i ∈ u, P i σ)
  ∑ π ∈ (Finset.univ : Finset (Fin j)).powerset.powerset.filter (fun π =>
    ∅ ∉ π ∧ (∀ a ∈ π, ∀ b ∈ π, a ≠ b → Disjoint a b) ∧
      ∀ i : Fin j, ∃ a ∈ π, i ∈ a),
    (-1 : ℝ)^(π.card-1) * ((π.card-1).factorial : ℝ) * ∏ u ∈ π, M u

end SKUpper
