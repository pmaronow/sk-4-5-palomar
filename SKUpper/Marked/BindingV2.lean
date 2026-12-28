module
public import SKUpper.Marked.SourceBinding

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked
open QuantitativePaper

inductive AuxiliaryOrigin (E : Type) [MeasurableSpace E] where
  | unused (singleton : Subsingleton E)
  | native {m k : ℕ} (row : CascadeRow m) (tree : OriginalTree k)
      (read : E → RepresentativeNativeSample m tree)

structure RepresentativePlan (E : Type) [MeasurableSpace E] where
  arity : ℕ
  tree : OriginalTree arity
  stem : Fin arity
  sides : List (Fin arity)
  auxiliary : AuxiliaryOrigin E
  times : List Level
  reveals : List (E → E)

def RepresentativePlan.realized {E Γ : Type} [MeasurableSpace E] [MeasurableSpace Γ]
    {m : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow m} (plan : RepresentativePlan E)
    (H : RepresentativeHistory Q row E) : Prop :=
  HEq plan.tree H.tree ∧ plan.stem.val = H.stem.val ∧
  plan.sides.map Fin.val = List.ofFn (fun i => (H.side i).val) ∧
  plan.times = List.ofFn H.auxiliaryRevealAt ∧ plan.reveals = List.ofFn H.auxiliaryReveal ∧
  match plan.auxiliary with
  | .unused _ => H.auxiliaryRevealCount = 0
  | .native R G read => Measurable read ∧
      (H.auxiliaryLaw : Measure E).map read = rawLaw R G.level G.tree

structure ReceivingExperiment (I J Ω Γ B E : Type) [MeasurableSpace E] where
  plan : RepresentativePlan E
  entry : I × J → MeasurableSpace Ω
  departure : I → Level
  actualData : I × J → Ω → B
  representativeData : I × J → Γ → B
  terminal : I × J → Ω → ℝ
  pay : I → Γ → ℝ
  test : J → Γ → ℝ

def BoundForwardChartReceivesV2 {D : Trial} {I J Ω Γ B E : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
    (P : NativeSourcePiece D I B k m c u l row) (A : TwoAppendChart D J k)
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (J × ℝ) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (modelRow : CascadeRow n)
    (H : RepresentativeHistory R.model modelRow E) (F : ReceivingExperiment J ℝ Ω Γ B E)
    (data : J × ℝ → H.Sample → B) (pay : J → H.Sample → ℝ) (test : ℝ → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool)
    (v a : J × ℝ → B → ℝ) : Prop :=
  P.ChartBound A R.actual X record (fun iw x => (R.observe iw x, a iw (R.observe iw x), F.terminal iw x)) ∧
  F.plan.realized H ∧ DesignatedReceiverOn R A.orderPiece F.entry (fun iw => F.departure iw.1)
    F.actualData F.representativeData F.terminal F.terminal ∧
  (∀ iw ∈ A.orderPiece, C.exteriorDeparture iw.1 = F.departure iw.1) ∧
  RepresentativeReceiverOn R modelRow H A.orderPiece data pay test F.pay F.test ∧
  EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice price variation A.coefficient .forward C tied ∧
  A.OnRankBand rankBand ∧ FamilyReceiver R A.base (freeRanks D.s) A.orderPiece C.exteriorDeparture F.terminal F.test v ∧
  FamilyRetainedFactor R A.orderPiece a F.pay ∧
  GridAtPrecision R.model R.modelPrefix C D.N K ε T (fun d h => forwardRankTerminal D rankBand d h F.test)

def BoundReverseChartReceivesV2 {D : Trial} {I J Ω Γ B E : Type}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E] {k m n c u l : ℕ} {row : CascadeRow m}
    (P : NativeSourcePiece D I B k m c u l row) (A : TwoAppendChart D J k)
    (record : J × ℝ → CreationLabels I c) (R : RetainedData (ℝ × J) Ω Γ B)
    (X : ChartObservation A R.actual row u l) (modelRow : CascadeRow n)
    (H : RepresentativeHistory R.model modelRow E) (F : ReceivingExperiment ℝ J Ω Γ B E)
    (data : ℝ × J → H.Sample → B) (pay : ℝ → H.Sample → ℝ) (test : J → H.Sample → ℝ)
    (C : ChronologyChoice J) (payBand rankBand K : ℕ) (π : Measure (Level × Level))
    (basePrice price variation ε T : ℝ) (tied : Bool)
    (v a : ℝ × J → B → ℝ) : Prop :=
  let S := {wi : ℝ × J | (wi.2,wi.1) ∈ A.orderPiece}
  P.ChartBound A R.actual X record (fun iw x => let wi := (iw.2,iw.1)
    (R.observe wi x, F.terminal wi x, a wi (R.observe wi x))) ∧
  F.plan.realized H ∧ DesignatedReceiverOn R S F.entry (fun wi => F.departure wi.1)
    F.actualData F.representativeData F.terminal F.terminal ∧
  (∀ wi ∈ S, C.rankDeparture wi.1 = F.departure wi.1) ∧
  RepresentativeReceiverOn R modelRow H S data pay test F.pay F.test ∧
  EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice price variation A.coefficient .reverse C tied ∧
  A.OnRankBand rankBand ∧ FamilyReceiver R (freeRanks D.s) A.base S C.rankDeparture F.terminal F.test v ∧
  FamilyRetainedFactor R S a F.pay ∧
  GridAtPrecision R.model R.modelPrefix C D.N K ε T (fun d h => reverseRankTerminal A d h F.test)

end SKUpper.Marked
