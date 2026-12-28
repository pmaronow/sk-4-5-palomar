module
public import SKUpper.Definitions.MarkedReceiving

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace SKUpper
open FourPapersCommon QuantitativePaper

abbrev RepresentativeNativeSample (m : ℕ) {k : ℕ} (G : OriginalTree k) :=
  Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) G.tree

structure RepresentativeHistory {Γ : Type} [MeasurableSpace Γ] {m : ℕ}
    (Q : ProbabilityMeasure Γ) (row : CascadeRow m) (E : Type) [MeasurableSpace E] where
  arity : ℕ
  tree : OriginalTree arity
  stem : Fin arity
  auxiliaryLaw : ProbabilityMeasure E
  main : Γ → RepresentativeNativeSample m tree
  auxiliary : Γ → E
  sampleMeasurable : Measurable (fun x => (main x, auxiliary x))
  genuineLaw : (Q : Measure Γ).map (fun x => (main x, auxiliary x)) =
    (rawLaw row tree.level tree.tree).prod (auxiliaryLaw : Measure E)
  sideCount : ℕ
  side : Fin sideCount → Fin arity
  sideLeavesStem : ∀ i, side i ≠ stem
  auxiliaryRevealCount : ℕ
  auxiliaryRevealAt : Fin auxiliaryRevealCount → Level
  auxiliaryReveal : Fin auxiliaryRevealCount → E → E
  auxiliaryRevealMeasurable : ∀ i, Measurable (auxiliaryReveal i)

abbrev RepresentativeHistory.Sample {Γ E : Type} [MeasurableSpace Γ] [MeasurableSpace E]
    {m : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow m}
    (H : RepresentativeHistory Q row E) := RepresentativeNativeSample m H.tree × E

def RepresentativeHistory.sample {Γ E : Type} [MeasurableSpace Γ] [MeasurableSpace E]
    {m : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow m}
    (H : RepresentativeHistory Q row E) (x : Γ) : H.Sample := (H.main x, H.auxiliary x)

def RepresentativeHistory.rawPrefix {Γ E : Type} [MeasurableSpace Γ] [MeasurableSpace E]
    {m : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow m}
    (H : RepresentativeHistory Q row E) (q : Level) : MeasurableSpace Γ :=
  revealedRawPrefix (fun x => (H.main x).1)
    (fun r x => fieldAlong row H.tree.level H.tree.tree (H.tree.labels H.stem) 0 (H.main x).2 r)
    H.sideCount (fun i => meetLevel H.tree.level (H.tree.labels H.stem) (H.tree.labels (H.side i)))
    (fun i x => spinAt (E := VectorBrownianSample m) (S := Configuration m)
      (H.tree.labels (H.side i)) (H.main x).2) q ⊔
  (⨆ i : {i : Fin H.auxiliaryRevealCount // H.auxiliaryRevealAt i ≤ q},
    MeasurableSpace.comap (fun x => H.auxiliaryReveal i.val (H.auxiliary x)) inferInstance)

def RepresentativeReceiverOn {I J Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    (R : RetainedData (I × J) Ω Γ B) {m : ℕ} (row : CascadeRow m)
    (H : RepresentativeHistory R.model row E) (S : Set (I × J))
    (data : I × J → H.Sample → B) (pay : I → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (U : I → Γ → ℝ) (V : J → Γ → ℝ) : Prop :=
  R.modelRawPrefix = H.rawPrefix ∧
  Measurable (Function.uncurry data) ∧ Measurable (Function.uncurry pay) ∧
  Measurable (Function.uncurry test) ∧
  (∀ i x, U i x = pay i (H.sample x)) ∧
  (∀ j x, V j x = test j (H.sample x)) ∧
  ∀ ij ∈ S, ∀ x, R.represent ij x = data ij (H.sample x)

def BoundFixedReceiverOn {I Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    (R : RetainedData I Ω Γ B) (S : Set I) {m n k u l : ℕ}
    (row : CascadeRow m) (modelRow : CascadeRow n)
    (G : I → OriginalTree k) (draw : I → Fin u → Fin k) (path : Fin l → Fin u)
    (mark : I → Fin l → Level) (X : I → Ω → ObservedTreeSample m u l)
    (actualData : I → ObservedTreeSample m u l → B)
    (actualTest : I → ObservedTreeSample m u l → ℝ)
    (H : RepresentativeHistory R.model modelRow E) (data : I → H.Sample → B)
    (terminal : H.Sample → ℝ) (Y : I → Ω → ℝ) (Z : Γ → ℝ) (v : I → B → ℝ) : Prop :=
  FixedReceiverOn R S Y Z v ∧ R.modelRawPrefix = H.rawPrefix ∧
  Measurable (Function.uncurry X) ∧ Measurable (Function.uncurry actualData) ∧
  Measurable (Function.uncurry actualTest) ∧ Measurable (Function.uncurry data) ∧
  Measurable terminal ∧ (∀ x, Z x = terminal (H.sample x)) ∧
  ∀ i ∈ S, (R.actual : Measure Ω).map (X i) =
    (observedTreeLaw row (G i) (draw i ∘ path) (mark i)).map
      (fun z => (z.1, z.2.1 ∘ draw i, z.2.2)) ∧
    (∀ x, R.observe i x = actualData i (X i x) ∧ Y i x = actualTest i (X i x)) ∧
    ∀ x, R.represent i x = data i (H.sample x)

def BoundForwardChartReceives {D : Trial} {I Ω Γ B E Y₀ : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace Y₀] {k m n : ℕ} (A : TwoAppendChart D I k) (R : RetainedData (I × ℝ) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n) (u l : ℕ)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : I × ℝ → H.Sample → B) (modelPay : I → H.Sample → ℝ)
    (modelTest : ℝ → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : I × ℝ → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (I × ℝ) → B → ℝ) : Prop :=
  A.Realizes piece record (fun iw => (R.actual : Measure Ω).map (fun x =>
    (R.observe iw x, a iw (R.observe iw x), Y iw x))) ∧
  A.Selectors payBand rankBand π price variation .forward C ∧
  ChartReceiverObservations A R row u l X actualData actualTest Y ∧
  RepresentativeReceiverOn R modelRow H A.orderPiece modelData modelPay modelTest U V ∧
  ForwardChartReceives A R C rankBand ε Y U V v a

def BoundReverseChartReceives {D : Trial} {I Ω Γ B E Y₀ : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    [MeasurableSpace Y₀] {k m n : ℕ} (A : TwoAppendChart D I k) (R : RetainedData (ℝ × I) Ω Γ B)
    (piece : PayingHistory Y₀ B) (record : I × ℝ → Y₀)
    (row : CascadeRow m) (modelRow : CascadeRow n) (u l : ℕ)
    (X : ChartObservation A R.actual row u l) (H : RepresentativeHistory R.model modelRow E)
    (actualData : I × ℝ → ObservedTreeSample m u l → B)
    (actualTest : I × ℝ → ObservedTreeSample m u l → ℝ)
    (modelData : ℝ × I → H.Sample → B) (modelPay : ℝ → H.Sample → ℝ)
    (modelTest : I → H.Sample → ℝ) (C : ChronologyChoice I) (payBand rankBand : ℕ)
    (π : Measure (Level × Level)) (price variation ε : ℝ)
    (Y : ℝ × I → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (ℝ × I) → B → ℝ) : Prop :=
  let S := {wi : ℝ × I | (wi.2,wi.1) ∈ A.orderPiece}
  A.Realizes piece record (fun iw =>
    let wi := (iw.2, iw.1)
    (R.actual : Measure Ω).map (fun x => (R.observe wi x, Y wi x, a wi (R.observe wi x)))) ∧
  A.Selectors payBand rankBand π price variation .reverse C ∧
  ReverseChartReceiverObservations A R row u l X actualData actualTest Y ∧
  RepresentativeReceiverOn R modelRow H S modelData modelPay modelTest V U ∧
  ReverseChartReceives A R C rankBand ε Y U V v a

end SKUpper
