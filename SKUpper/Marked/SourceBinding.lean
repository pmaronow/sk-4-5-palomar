module
public import SKUpper.Marked.Designated

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper

abbrev CreationLabels (I : Type) (c : ℕ) := I × (Fin c → ℝ)

def creationMeasure {I : Type} [MeasurableSpace I] (μ : Measure I) (s : ℝ) (c : ℕ)
    (piece : Set (CreationLabels I c)) :=
  (μ.prod (Measure.pi (fun _ : Fin c => freeRanks s))).restrict piece

structure NativeSourcePiece (D : Trial) (I B : Type) [MeasurableSpace I] [MeasurableSpace B]
    (k m c u l : ℕ) (row : CascadeRow m) where
  base : Measure I
  original : I → Level × Level
  source : CreationLabels I c → SourceMoves D k
  occupied : Set (CreationLabels I c)
  occupiedMeasurable : MeasurableSet occupied
  firstCanonical : ∀ y ∈ occupied, CanonicalAppendGeometry (source y).firstSource
  secondCanonical : ∀ y ∈ occupied, CanonicalAppendGeometry (source y).secondSource
  occupiedRanks : ∀ y ∈ occupied, (source y).ranks = List.ofFn y.2
  ordered : ∀ y ∈ occupied, (original y.1).2 ≤ (original y.1).1
  outside : CreationLabels I c → ℝ
  slot : Fin c
  draw : (y : CreationLabels I c) → Fin u → Fin (source y).second.arity
  path : Fin l → Fin u
  mark : CreationLabels I c → Fin l → Level
  test : CreationLabels I c → ObservedTreeSample m u l → B × ℝ × ℝ
  measurableLaw : Measurable (sourceObservationLaw row source draw path mark test)

namespace NativeSourcePiece
variable {D : Trial} {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
  {k m c u l : ℕ} {row : CascadeRow m} (P : NativeSourcePiece D I B k m c u l row)

def paying := sourcePayingHistory row P.source (creationMeasure P.base D.s c P.occupied)
  P.outside (P.original ∘ Prod.fst) P.slot.val P.draw P.path P.mark P.test P.measurableLaw

theorem paying_rank {y : CreationLabels I c} (hy : y ∈ P.occupied) : P.paying.rank y = y.2 P.slot := by
  simp [paying, sourcePayingHistory, P.occupiedRanks y hy]

theorem paying_law : P.paying.law = creationMeasure P.base D.s c P.occupied := rfl

def ChartBound {J Ω : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    (A : TwoAppendChart D J k) (Q : ProbabilityMeasure Ω) (X : ChartObservation A Q row u l)
    (record : J × ℝ → CreationLabels I c) (readout : J × ℝ → Ω → B × ℝ × ℝ) : Prop :=
  A.Realizes P.paying record (fun iw => (Q : Measure Ω).map (readout iw)) ∧
  CarriesSource A P.source record P.slot.val ∧
  X.path = P.path ∧ ∀ iw ∈ A.orderPiece,
    record iw ∈ P.occupied ∧ A.outside iw.1 iw.2 = P.outside (record iw) ∧
    (∀ n, (X.draw iw.1 iw.2 n).val = (P.draw (record iw) n).val) ∧
    X.mark iw.1 iw.2 = P.mark (record iw) ∧
    ∀ x, readout iw x = P.test (record iw) (X.sample iw x)

end NativeSourcePiece

def representativeProduct {m n k h : ℕ} (row : CascadeRow m) (G : OriginalTree k)
    (auxRow : CascadeRow n) (F : OriginalTree h)
    [IsProbabilityMeasure (rawLaw row G.level G.tree)]
    [IsProbabilityMeasure (rawLaw auxRow F.level F.tree)]
    (stem : Fin k) {ns nr : ℕ} (side : Fin ns → Fin k) (hs : ∀ i, side i ≠ stem)
    (time : Fin nr → Level)
    (read : Fin nr → RepresentativeNativeSample n F → RepresentativeNativeSample n F)
    (hr : ∀ i, Measurable (read i)) :
    RepresentativeHistory (⟨(rawLaw row G.level G.tree).prod (rawLaw auxRow F.level F.tree),
      inferInstance⟩ : ProbabilityMeasure _) row (RepresentativeNativeSample n F) where
  arity := k
  tree := G
  stem := stem
  auxiliaryLaw := ⟨_, inferInstanceAs (IsProbabilityMeasure (rawLaw auxRow F.level F.tree))⟩
  main := Prod.fst
  auxiliary := Prod.snd
  sampleMeasurable := measurable_id
  genuineLaw := Measure.map_id
  sideCount := ns
  side := side
  sideLeavesStem := hs
  auxiliaryRevealCount := nr
  auxiliaryRevealAt := time
  auxiliaryReveal := read
  auxiliaryRevealMeasurable := hr

@[instance_reducible] def actualSeparator {I Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] (R : RetainedData I Ω Γ B) (i : I) :=
  (R.separatorField i).comap (R.observe i) ⊔
    MeasurableSpace.generateFrom {S : Set Ω | (R.actual : Measure Ω) S = 0}

def DesignatedReceiverOn {I Ω Γ B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] (R : RetainedData I Ω Γ B) (S : Set I)
    (entry : I → MeasurableSpace Ω) (departure : I → Level)
    (observe : I → Ω → B) (represent : I → Γ → B) (terminal Y : I → Ω → ℝ) : Prop :=
  ∀ i ∈ S, actualSeparator R i = entry i ∧ R.departure i = departure i ∧
    R.observe i = observe i ∧ R.represent i = represent i ∧ Y i = terminal i

def GridAtPrecision {I Γ : Type} [MeasurableSpace Γ] (Q : ProbabilityMeasure Γ)
    (past : Level → MeasurableSpace Γ) (C : ChronologyChoice I) (N K : ℕ) (ε T : ℝ)
    (Z : Option ℕ → ℕ → Γ → ℝ) : Prop :=
  2 ≤ N ∧ 0 ≤ T ∧ ε ≤ ((N : ℝ)^K)⁻¹ * T ∧
    (∀ d h, h ∈ rankCells d → ∀ x, |Z d h x| ≤ T) ∧
    ChronologyProjectionContractV2 Q past C N K ε Z

end SKUpper.Marked
