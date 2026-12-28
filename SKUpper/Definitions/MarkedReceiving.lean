module
public import SKUpper.Definitions.MarkedHistory
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper
open QuantitativePaper

def revealedRawPrefix {Ω W X B : Type} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace B] (g : Ω → W) (path : Level → Ω → X)
    (n : ℕ) (time : Fin n → Level) (reveal : Fin n → Ω → B) (q : Level) : MeasurableSpace Ω :=
  MeasurableSpace.comap g inferInstance ⊔
    (⨆ r : {r : Level // r ≤ q}, MeasurableSpace.comap (path r.val) inferInstance) ⊔
    (⨆ i : {i : Fin n // time i ≤ q}, MeasurableSpace.comap (reveal i.val) inferInstance)

structure TwoAppendChart (D : Trial) (I : Type) [MeasurableSpace I] (k : ℕ) where
  base : Measure I
  original : I → Level × Level
  originalMeasurable : Measurable original
  history : I → HistoryTree k
  firstSource : (i : I) → AddressedSource D (history i)
  firstMove : (i : I) → ℝ → WithinMove (history i).vertices k
  secondSource : (i : I) → (w : ℝ) →
    AddressedSource D (((firstMove i w).apply (firstSource i)).after)
  secondMove : (i : I) → (w : ℝ) →
    WithinMove (((firstMove i w).apply (firstSource i)).after.vertices)
      (((firstMove i w).apply (firstSource i)).arity)
  orderPiece : Set (I × ℝ)
  orderMeasurable : MeasurableSet orderPiece
  outside : I → ℝ → ℝ
  firstCanonical : ∀ i, CanonicalAppendGeometry (firstSource i)
  secondCanonical : ∀ i w, (i,w) ∈ orderPiece → CanonicalAppendGeometry (secondSource i w)

def TwoAppendChart.coefficient {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (i : I) (w : ℝ) : ℝ :=
  if (i,w) ∈ A.orderPiece ∧ w ∈ Ioo 0 (1-D.s) then
    let B := (A.firstMove i w).apply (A.firstSource i)
    A.outside i w * (A.firstMove i w).coefficient D (A.history i).skeleton *
      (A.secondMove i w).coefficient D B.after.skeleton
  else 0

def TwoAppendChart.OnRankBand {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (band : ℕ) : Prop :=
  ∀ iw ∈ A.orderPiece, A.coefficient iw.1 iw.2 ≠ 0 → freeQuantile D iw.2 ∈ cdfBand D band

structure PayingHistory (Y B : Type) [MeasurableSpace Y] [MeasurableSpace B] where
  law : Measure Y
  coefficient : Y → ℝ
  exterior : Y → Level × Level
  rank : Y → ℝ
  testLaw : Y → Measure (B × ℝ × ℝ)
  measurableTestLaw : ∀ s : Set (B × ℝ × ℝ), MeasurableSet s → Measurable (fun y => testLaw y s)

def TwoAppendChart.Realizes {D : Trial} {I Y B : Type} [MeasurableSpace I] [MeasurableSpace Y]
    [MeasurableSpace B] {k : ℕ} (A : TwoAppendChart D I k) (P : PayingHistory Y B)
    (record : I × ℝ → Y) (experiment : I × ℝ → Measure (B × ℝ × ℝ)) : Prop :=
  let ν := (A.base.prod (freeRanks D.s)).restrict A.orderPiece
  Measurable record ∧ Measurable P.coefficient ∧ Measurable P.exterior ∧ Measurable P.rank ∧
  ν.map record = P.law ∧ ∀ᵐ iw ∂ν,
    A.coefficient iw.1 iw.2 = P.coefficient (record iw) ∧
    A.original iw.1 = P.exterior (record iw) ∧ iw.2 = P.rank (record iw) ∧
    experiment iw = P.testLaw (record iw)

structure ChartObservation {D : Trial} {I Ω : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    {k : ℕ} (A : TwoAppendChart D I k) (P : ProbabilityMeasure Ω)
    {m : ℕ} (R : CascadeRow m) (u l : ℕ) where
  draw : (i : I) → (w : ℝ) → Fin u → Fin (((A.secondMove i w).apply (A.secondSource i w)).arity)
  path : Fin l → Fin u
  mark : I → ℝ → Fin l → Level
  sample : I × ℝ → Ω → ObservedTreeSample m u l
  measurable : Measurable (Function.uncurry sample)
  actualLaw : ∀ i w, (i,w) ∈ A.orderPiece →
    let J := ((A.secondMove i w).apply (A.secondSource i w)).after
    (P : Measure Ω).map (sample (i,w)) =
      (observedTreeLaw R J.original (draw i w ∘ path) (mark i w)).map
        (fun z => (z.1, z.2.1 ∘ draw i w, z.2.2))

def ChartReceiverObservations {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k m : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (I × ℝ) Ω Γ B) (row : CascadeRow m)
    (u l : ℕ) (X : ChartObservation A R.actual row u l)
    (data : I × ℝ → ObservedTreeSample m u l → B)
    (test : I × ℝ → ObservedTreeSample m u l → ℝ) (Y : I × ℝ → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry data) ∧ Measurable (Function.uncurry test) ∧
  ∀ iw ∈ A.orderPiece, (∀ x, R.observe iw x = data iw (X.sample iw x)) ∧
    (∀ x, Y iw x = test iw (X.sample iw x))

def ReverseChartReceiverObservations {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k m : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (ℝ × I) Ω Γ B) (row : CascadeRow m)
    (u l : ℕ) (X : ChartObservation A R.actual row u l)
    (data : I × ℝ → ObservedTreeSample m u l → B)
    (test : I × ℝ → ObservedTreeSample m u l → ℝ) (Y : ℝ × I → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry data) ∧ Measurable (Function.uncurry test) ∧
  ∀ iw ∈ A.orderPiece,
    (∀ x, R.observe (iw.2,iw.1) x = data iw (X.sample iw x)) ∧
    (∀ x, Y (iw.2,iw.1) x = test iw (X.sample iw x))

inductive ReceivingOrder where
  | unprojected | forward | reverse
  deriving DecidableEq

def rankContrast (s : ℝ) {I : Type} (k : I → ℝ → ℝ) (depth : Option ℕ)
    (cell : ℕ) (i : I) : ℝ :=
  match depth with
  | none => (∫ w in Ioo (0:ℝ) (1-s), k i w) / (1-s)
  | some j =>
    let len := (1-s)/(2:ℝ)^j
    let a := (cell:ℝ)*len
    ((∫ w in Ioo a (a+len/2), k i w) - (∫ w in Ioo (a+len/2) (a+len), k i w)) / len

def rankCells : Option ℕ → List ℕ
  | none => [0]
  | some j => List.range (2^j)

def rankBasis (D : Trial) (band : ℕ) (depth : Option ℕ) (cell : ℕ) (w : ℝ) : ℝ :=
  if freeQuantile D w ∉ cdfBand D band then 0 else
  match depth with
  | none => if w ∈ Ioo 0 (1-D.s) then 1 else 0
  | some j =>
    let len := (1-D.s)/(2:ℝ)^j
    let a := (cell:ℝ)*len
    if w ∈ Ioo a (a+len/2) then 1 else if w ∈ Ioo (a+len/2) (a+len) then -1 else 0

def RankVariationBound {I : Type} (k : I → ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ S V : ℝ, 0 ≤ S ∧ 0 ≤ V ∧ S+V ≤ B ∧ (∀ i w, |k i w| ≤ S) ∧
    ∀ i n (t : ℕ → ℝ), Monotone t →
      (∑ h ∈ Finset.range n, |k i (t (h+1)) - k i (t h)|) ≤ V

structure ChronologyChoice (I : Type) where
  last : Option ℕ → ℕ → ℕ
  level : Option ℕ → ℕ → ℕ → Level
  levelMono : ∀ depth h, Monotone (level depth h)
  approx : Option ℕ → ℕ → Level → ℕ
  approxValid : ∀ depth h q, approx depth h q ≤ last depth h
  exteriorDeparture : I → Level
  rankDeparture : ℝ → Level

def chronologicalBlock (u j : ℕ) : Option ℕ :=
  if (u / (2^j)) % 2 = 1 then some (u / (2^(j+1))) else none

def ChronologyChoice.count {I : Type} (B : ChronologyChoice I) (depth : Option ℕ)
    (h j : ℕ) : ℕ := B.last depth h / (2^(j+1)) + 1

def ChronologyChoice.exterior {I : Type} (B : ChronologyChoice I) (depth : Option ℕ)
    (h j : ℕ) (i : I) : Option ℕ :=
  chronologicalBlock (B.approx depth h (B.exteriorDeparture i)) j

def ChronologyChoice.rank {I : Type} (B : ChronologyChoice I) (depth : Option ℕ)
    (h j : ℕ) (w : ℝ) : Option ℕ :=
  chronologicalBlock (B.approx depth h (B.rankDeparture w)) j

def selectorSections {I : Type} (s : ℝ) (k : I → ℝ → ℝ) (depth : Option ℕ)
    (order : ReceivingOrder) (B : ChronologyChoice I) (j : ℕ) : List (I → ℝ) :=
  (rankCells depth).flatMap (fun h =>
    if order = .forward then
      (List.range (B.count depth h j)).map (fun b i =>
        if B.exterior depth h j i = some b then rankContrast s k depth h i else 0)
    else [rankContrast s k depth h])

def exteriorOccurrences {I : Type} [MeasurableSpace I] (x : I → Level × Level)
    (Λ : List (SignedMeasure I)) : Measure (Level × Level) :=
  (Λ.map (fun σ => σ.totalVariation.map x)).sum

def reverseSelectorRank {I : Type} (D : Trial) (band : ℕ) (B : ChronologyChoice I)
    (depth : Option ℕ) (h j b : ℕ) : Measure ℝ :=
  ((freeRanks D.s).restrict {w | B.rank depth h j w = some b}).withDensity
    (fun w => ENNReal.ofReal |rankBasis D band depth h w|)

def SelectorCertificate {I : Type} [MeasurableSpace I] (D : Trial) (payBand rankBand : ℕ)
    (μ : Measure I) (original : I → Level × Level) (π : Measure (Level × Level))
    (C V : ℝ) (k : I → ℝ → ℝ) (order : ReceivingOrder) (B : ChronologyChoice I) : Prop :=
  0 ≤ C ∧ Measurable original ∧ Measurable (Function.uncurry k) ∧
  (∀ i w, w ∉ Ioo 0 (1-D.s) → k i w = 0) ∧ RankVariationBound k V ∧
  (order = .forward → Measurable B.exteriorDeparture) ∧
  (order = .reverse → Measurable B.rankDeparture) ∧
  (∀ depth h, h ∈ rankCells depth → Measurable (B.approx depth h)) ∧
  ∀ depth j,
    (∀ h ∈ rankCells depth, ∀ b < B.count depth h j,
      (order = .forward → MeasurableSet {i | B.exterior depth h j i = some b}) ∧
      (order = .reverse → MeasurableSet {w | B.rank depth h j w = some b})) ∧
    let sections := selectorSections D.s k depth order B j
    let uncensored := selectorSections D.s k depth .unprojected B j
    (∀ f ∈ sections ++ uncensored, Measurable f ∧ Integrable f μ) ∧
    let Λ := sections.map (fun f => μ.withDensityᵥ f)
    let Λ₀ := uncensored.map (fun f => μ.withDensityᵥ f)
    let ν := ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D payBand)
    let ov₀ := exteriorOccurrences original Λ₀
    let tv₀ := exteriorOccurrences (diagonalMap ∘ original) Λ₀
    let ov := exteriorOccurrences original Λ
    let tv := exteriorOccurrences (diagonalMap ∘ original) Λ
    ov₀ ≤ ENNReal.ofReal C • π ∧ ov₀.map Prod.fst ≤ ν ∧ ov₀.map Prod.snd ≤ ν ∧
    tv₀.map Prod.fst ≤ ν ∧ tv₀.map Prod.snd ≤ ν ∧
    ov ≤ ENNReal.ofReal C • π ∧ ov.map Prod.fst ≤ ν ∧ ov.map Prod.snd ≤ ν ∧ tv.map Prod.fst ≤ ν ∧ tv.map Prod.snd ≤ ν ∧
    (order = .reverse →
      let J := (rankCells depth).flatMap (fun h =>
        let signed : SignedMeasure I := μ.withDensityᵥ (rankContrast D.s k depth h)
        (List.range (B.count depth h j)).map (fun b =>
          (signed.totalVariation.prod (reverseSelectorRank D rankBand B depth h j b)).map
            (original ∘ Prod.fst)))
      J.sum ≤ ENNReal.ofReal C • π)

def TwoAppendChart.Selectors {D : Trial} {I : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (payBand rankBand : ℕ) (π : Measure (Level × Level))
    (C V : ℝ) (order : ReceivingOrder) (B : ChronologyChoice I) : Prop :=
  SelectorCertificate D payBand rankBand A.base A.original π C V A.coefficient order B

def forwardRankTerminal {Γ : Type} (D : Trial) (band : ℕ) (depth : Option ℕ) (h : ℕ)
    (V : ℝ → Γ → ℝ) (x : Γ) : ℝ :=
  ∫ w, rankBasis D band depth h w * V w x ∂freeRanks D.s

def reverseRankTerminal {D : Trial} {I Γ : Type} [MeasurableSpace I] {k : ℕ}
    (A : TwoAppendChart D I k) (depth : Option ℕ) (h : ℕ) (U : I → Γ → ℝ) (x : Γ) : ℝ :=
  ∫ i, rankContrast D.s A.coefficient depth h i * U i x ∂A.base

def chronologyIncrement {I Γ : Type} [MeasurableSpace Γ] (P : Measure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (depth : Option ℕ)
    (h j b : ℕ) (Z : Γ → ℝ) (x : Γ) : ℝ :=
  let a := b * 2^(j+1)
  P[Z | past (B.level depth h (a + 2^j))] x - P[Z | past (B.level depth h a)] x

def ChronologyProjectionContract {I Γ : Type} [MeasurableSpace Γ] (P : ProbabilityMeasure Γ)
    (past : Level → MeasurableSpace Γ) (B : ChronologyChoice I) (ε : ℝ)
    (Z : Option ℕ → ℕ → Γ → ℝ) : Prop :=
  0 ≤ ε ∧ Monotone past ∧ (∀ q, past q ≤ ‹MeasurableSpace Γ›) ∧
  ∀ depth h, h ∈ rankCells depth →
    let Y := Z depth h
    Integrable Y (P : Measure Γ) ∧ (∃ C : ℝ, ∀ x, |Y x| ≤ C) ∧
    ∀ q : Level,
      let Q := (P : Measure Γ)
      let u := B.approx depth h q
      let L := B.level depth h
      (∫ x, |Q[Y | past (L u)] x - Q[Y | past q] x|^2 ∂Q) ≤ ε^2 ∧
      Q[Y | past (L u)] =ᵐ[Q] (fun x => Q[Y | past (L 0)] x +
        ∑ j ∈ Finset.range (B.last depth h + 1),
          match chronologicalBlock u j with
          | none => 0
          | some b => chronologyIncrement Q past B depth h j b Y x)

def ForwardChartReceives {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (I × ℝ) Ω Γ B)
    (C : ChronologyChoice I) (rankBand : ℕ) (ε : ℝ)
    (Y : I × ℝ → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (I × ℝ) → B → ℝ) : Prop :=
  A.OnRankBand rankBand ∧
  FamilyReceiver R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture Y V v ∧
  FamilyRetainedFactor R A.orderPiece a U ∧
  ChronologyProjectionContract R.model R.modelPrefix C ε (fun depth h =>
    forwardRankTerminal D rankBand depth h V)

def ReverseChartReceives {D : Trial} {I Ω Γ B : Type} [MeasurableSpace I]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace B] {k : ℕ}
    (A : TwoAppendChart D I k) (R : RetainedData (ℝ × I) Ω Γ B)
    (C : ChronologyChoice I) (rankBand : ℕ) (ε : ℝ)
    (Y : ℝ × I → Ω → ℝ) (U : I → Γ → ℝ) (V : ℝ → Γ → ℝ)
    (v a : (ℝ × I) → B → ℝ) : Prop :=
  let S := {wi : ℝ × I | (wi.2,wi.1) ∈ A.orderPiece}
  A.OnRankBand rankBand ∧
  FamilyReceiver R (freeRanks D.s) A.base S C.rankDeparture Y U v ∧
  FamilyRetainedFactor R S a V ∧
  ChronologyProjectionContract R.model R.modelPrefix C ε (fun depth h =>
    reverseRankTerminal A depth h U)

def FreeOccurrenceBound {I : Type} [MeasurableSpace I] (D : Trial) (band : ℕ)
    (C : ℝ) (measure : Measure I) (rank : I → ℝ) : Prop :=
  Measurable rank ∧ (∀ᵐ i ∂measure, rank i ∈ Ioo 0 (1-D.s)) ∧
    measure.map (freeQuantile D ∘ rank) ≤ ENNReal.ofReal C • (freeMeasure D).restrict (cdfBand D band)

end SKUpper
