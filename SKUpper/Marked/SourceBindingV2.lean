module
public import SKUpper.Marked.BindingV2
public import SKUpper.Marked.GenealogyObservations

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

structure NativeSourcePieceV2 (D : Trial) (I B : Type) [MeasurableSpace I] [MeasurableSpace B]
    (k m c u l : ℕ) (row : CascadeRow m) extends NativeSourcePiece D I B k m c u l row where
  testMeasurable : ∀ y ∈ occupied, Measurable (test y)

theorem observedTreeLaw_probability {m k l : ℕ} (row : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level)
    (h : IsProbabilityMeasure (rawLaw row G.level G.tree)) :
    IsProbabilityMeasure (observedTreeLaw row G path mark) := by
  let read := fun z : Couplings m ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) G.tree => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels i) z.2),
    (fun a => fieldAlong row G.level G.tree (G.labels (path a)) 0 z.2 (mark a)))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun a => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong row G.level G.tree (G.labels (path a)) (mark a)).comp
        (measurable_const.prodMk measurable_snd)
  change IsProbabilityMeasure ((rawLaw row G.level G.tree).map read)
  exact (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).2 h

theorem measurable_sourceObservationRead {D : Trial} {k m : ℕ} {Y B : Type} [MeasurableSpace B]
    (s : Y → SourceMoves D k) {u l : ℕ}
    (draw : (y : Y) → Fin u → Fin (s y).second.arity)
    (test : Y → ObservedTreeSample m u l → B × ℝ × ℝ) {y : Y} (htest : Measurable (test y)) :
    Measurable (fun z : ObservedTreeSample m (s y).second.arity l =>
      test y (z.1,z.2.1 ∘ draw y,z.2.2)) :=
  htest.comp (measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (draw y i)).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

theorem sourceObservationLaw_apply {D : Trial} {k m : ℕ} {Y B : Type} [MeasurableSpace B]
    (row : CascadeRow m) (s : Y → SourceMoves D k) {u l : ℕ}
    (draw : (y : Y) → Fin u → Fin (s y).second.arity) (path : Fin l → Fin u)
    (mark : Y → Fin l → Level) (test : Y → ObservedTreeSample m u l → B × ℝ × ℝ)
    {y : Y} (htest : Measurable (test y)) {S : Set (B × ℝ × ℝ)} (hS : MeasurableSet S) :
    sourceObservationLaw row s draw path mark test y S =
      observedTreeLaw row (s y).second.after.original (draw y ∘ path) (mark y)
        {z | test y (z.1,z.2.1 ∘ draw y,z.2.2) ∈ S} :=
  Measure.map_apply (measurable_sourceObservationRead s draw test htest) hS

theorem sourceObservationLaw_probability {D : Trial} {k m : ℕ} {Y B : Type} [MeasurableSpace B]
    (row : CascadeRow m) (s : Y → SourceMoves D k) {u l : ℕ}
    (draw : (y : Y) → Fin u → Fin (s y).second.arity) (path : Fin l → Fin u)
    (mark : Y → Fin l → Level) (test : Y → ObservedTreeSample m u l → B × ℝ × ℝ)
    {y : Y} (htest : Measurable (test y))
    (h : let G := (s y).second.after.original
      IsProbabilityMeasure (rawLaw row G.level G.tree)) :
    IsProbabilityMeasure (sourceObservationLaw row s draw path mark test y) := by
  have hobs := observedTreeLaw_probability row (s y).second.after.original (draw y ∘ path) (mark y) h
  constructor
  rw [sourceObservationLaw_apply row s draw path mark test htest MeasurableSet.univ]
  exact hobs.measure_univ

namespace NativeSourcePieceV2

variable {D : Trial} {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
  {k m c u l : ℕ} {row : CascadeRow m} (P : NativeSourcePieceV2 D I B k m c u l row)

abbrev paying := P.toNativeSourcePiece.paying

theorem testLaw_apply {y : CreationLabels I c} (hy : y ∈ P.occupied)
    {S : Set (B × ℝ × ℝ)} (hS : MeasurableSet S) :
    P.paying.testLaw y S =
      observedTreeLaw row (P.source y).second.after.original (P.draw y ∘ P.path) (P.mark y)
        {z | P.test y (z.1,z.2.1 ∘ P.draw y,z.2.2) ∈ S} :=
  sourceObservationLaw_apply row P.source P.draw P.path P.mark P.test (P.testMeasurable y hy) hS

theorem testLaw_probability {y : CreationLabels I c} (hy : y ∈ P.occupied)
    (h : let G := (P.source y).second.after.original
      IsProbabilityMeasure (rawLaw row G.level G.tree)) :
    IsProbabilityMeasure (P.paying.testLaw y) :=
  sourceObservationLaw_probability row P.source P.draw P.path P.mark P.test (P.testMeasurable y hy) h

theorem testLaw_probability_of_rowKernel (hrow : RowKernelStatement) (hr : AdmissibleRow row)
    {y : CreationLabels I c} (hy : y ∈ P.occupied) : IsProbabilityMeasure (P.paying.testLaw y) := by
  let G := (P.source y).second.after.original
  exact P.testLaw_probability hy
    ((hrow m row hr).2.2.2.2.2.2.2 G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)

abbrev ChartBound {J Ω : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    (A : TwoAppendChart D J k) (Q : ProbabilityMeasure Ω) (X : ChartObservation A Q row u l)
    (record : J × ℝ → CreationLabels I c) (readout : J × ℝ → Ω → B × ℝ × ℝ) : Prop :=
  P.toNativeSourcePiece.ChartBound A Q X record readout

theorem chartReadout_measurable {J Ω : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    {A : TwoAppendChart D J k} {Q : ProbabilityMeasure Ω} {X : ChartObservation A Q row u l}
    {record : J × ℝ → CreationLabels I c} {readout : J × ℝ → Ω → B × ℝ × ℝ}
    (h : P.ChartBound A Q X record readout) {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    Measurable (readout iw) := by
  obtain ⟨hy, _, _, _, heq⟩ := h.2.2.2 iw hiw
  rw [show readout iw = P.test (record iw) ∘ X.sample iw from funext heq]
  exact (P.testMeasurable _ hy).comp
    (X.measurable.comp (measurable_const.prodMk measurable_id))

theorem chartTestLaw_probability {J Ω : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    {A : TwoAppendChart D J k} {Q : ProbabilityMeasure Ω} {X : ChartObservation A Q row u l}
    {record : J × ℝ → CreationLabels I c} {readout : J × ℝ → Ω → B × ℝ × ℝ}
    (h : P.ChartBound A Q X record readout) (hrow : RowKernelStatement) (hr : AdmissibleRow row)
    {iw : J × ℝ} (hiw : iw ∈ A.orderPiece) :
    IsProbabilityMeasure (P.paying.testLaw (record iw)) :=
  P.testLaw_probability_of_rowKernel hrow hr (h.2.2.2 iw hiw).1

abbrev ForwardChartReceives {J Ω Γ E : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace E] {n : ℕ} :=
  BoundForwardChartReceivesV2 (J := J) (Ω := Ω) (Γ := Γ) (E := E) (n := n) P.toNativeSourcePiece

abbrev ReverseChartReceives {J Ω Γ E : Type} [MeasurableSpace J] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace E] {n : ℕ} :=
  BoundReverseChartReceivesV2 (J := J) (Ω := Ω) (Γ := Γ) (E := E) (n := n) P.toNativeSourcePiece

end NativeSourcePieceV2
end SKUpper.Marked
