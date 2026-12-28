module
public import SKUpper.Marked.SourceBindingV2

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

namespace NativeSourcePieceV2

variable {D : Trial} {I : Type} [MeasurableSpace I]
  {k m c u l : ℕ} {row : CascadeRow m} (P : NativeSourcePieceV2 D I PUnit k m c u l row)

abbrev rawTree (y : CreationLabels I c) := (P.source y).second.after.original

def nativeRead (y : CreationLabels I c)
    (z : RepresentativeNativeSample m (P.rawTree y)) :
    ObservedTreeSample m (P.source y).second.arity l :=
  let G := P.rawTree y
  (z.1, (fun i => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels i) z.2),
    fun a => fieldAlong row G.level G.tree (G.labels (P.draw y (P.path a))) 0 z.2 (P.mark y a))

private theorem measurable_nativeRead (y : CreationLabels I c) : Measurable (nativeRead P y) := by
  let G := P.rawTree y
  refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
    (Measurable.of_eval fun a => ?_))
  · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  · exact (measurable_fieldAlong row G.level G.tree (G.labels (P.draw y (P.path a)))
      (P.mark y a)).comp (measurable_const.prodMk measurable_snd)

def selectRead (y : CreationLabels I c)
    (z : ObservedTreeSample m (P.source y).second.arity l) : ObservedTreeSample m u l :=
  (z.1, z.2.1 ∘ P.draw y, z.2.2)

private theorem measurable_selectRead (y : CreationLabels I c) : Measurable (selectRead P y) := by
  refine measurable_fst.prodMk ((Measurable.of_eval ?_).prodMk (measurable_snd.comp measurable_snd))
  intro i
  change Measurable (fun z : ObservedTreeSample m (P.source y).second.arity l => z.2.1 (P.draw y i))
  exact (measurable_pi_apply (P.draw y i)).comp (measurable_fst.comp measurable_snd)

def finiteRead (y : CreationLabels I c) (z : RepresentativeNativeSample m (P.rawTree y)) :
    ObservedTreeSample m u l := selectRead P y (nativeRead P y z)

theorem measurable_finiteRead (y : CreationLabels I c) : Measurable (P.finiteRead y) :=
  (measurable_selectRead P y).comp (measurable_nativeRead P y)

theorem finiteRead_law (y : CreationLabels I c) :
    (rawLaw row (P.rawTree y).level (P.rawTree y).tree).map (P.finiteRead y) =
      (observedTreeLaw row (P.rawTree y) (P.draw y ∘ P.path) (P.mark y)).map
        (fun z => (z.1, z.2.1 ∘ P.draw y, z.2.2)) := by
  change _ = ((rawLaw row (P.rawTree y).level (P.rawTree y).tree).map (nativeRead P y)).map (selectRead P y)
  rw [Measure.map_map (measurable_selectRead P y) (measurable_nativeRead P y)]
  rfl

theorem finiteTest_law {y : CreationLabels I c} (hy : y ∈ P.occupied) :
    (rawLaw row (P.rawTree y).level (P.rawTree y).tree).map
      (P.test y ∘ P.finiteRead y) = P.paying.testLaw y := by
  rw [← Measure.map_map (P.testMeasurable y hy) (P.measurable_finiteRead y), P.finiteRead_law]
  change (((observedTreeLaw row (P.rawTree y) (P.draw y ∘ P.path) (P.mark y)).map
    (P.selectRead y)).map (P.test y)) = _
  rw [Measure.map_map (P.testMeasurable y hy) (measurable_selectRead P y)]
  rfl

end NativeSourcePieceV2

def rawSourceRead {D : Trial} {I B : Type} [MeasurableSpace I]
    {k m c u l : ℕ} {row : CascadeRow m} (P : NativeSourcePieceV2 D I PUnit k m c u l row)
    (read : (y : CreationLabels I c) → RepresentativeNativeSample m (P.rawTree y) → B)
    (y : CreationLabels I c) (z : RepresentativeNativeSample m (P.rawTree y)) : B × ℝ × ℝ :=
  (read y z, (P.test y (P.finiteRead y z)).2)

def rawSourceObservationLaw {D : Trial} {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
    {k m c u l : ℕ} {row : CascadeRow m} (P : NativeSourcePieceV2 D I PUnit k m c u l row)
    (read : (y : CreationLabels I c) → RepresentativeNativeSample m (P.rawTree y) → B)
    (y : CreationLabels I c) : Measure (B × ℝ × ℝ) :=
  (rawLaw row (P.rawTree y).level (P.rawTree y).tree).map (rawSourceRead P read y)

structure RawNativeSourcePiece (D : Trial) (I B : Type) [MeasurableSpace I] [MeasurableSpace B]
    (k m c u l : ℕ) (row : CascadeRow m) where
  finite : NativeSourcePieceV2 D I PUnit k m c u l row
  observe : (y : CreationLabels I c) → RepresentativeNativeSample m (finite.rawTree y) → B
  observeMeasurable : ∀ y ∈ finite.occupied, Measurable (observe y)
  measurableLaw : Measurable (rawSourceObservationLaw finite observe)

namespace RawNativeSourcePiece

variable {D : Trial} {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
  {k m c u l : ℕ} {row : CascadeRow m} (P : RawNativeSourcePiece D I B k m c u l row)

abbrev read := rawSourceRead P.finite P.observe

def paying : PayingHistory (CreationLabels I c) B where
  law := P.finite.paying.law
  coefficient := P.finite.paying.coefficient
  exterior := P.finite.paying.exterior
  rank := P.finite.paying.rank
  testLaw := rawSourceObservationLaw P.finite P.observe
  measurableTestLaw _ h := (Measure.measurable_coe h).comp P.measurableLaw

theorem measurable_read {y : CreationLabels I c} (hy : y ∈ P.finite.occupied) :
    Measurable (P.read y) :=
  (P.observeMeasurable y hy).prodMk
    ((P.finite.testMeasurable y hy).snd.comp (P.finite.measurable_finiteRead y))

theorem testLaw_probability (hrow : RowKernelStatement) (hr : AdmissibleRow row)
    {y : CreationLabels I c} (hy : y ∈ P.finite.occupied) :
    IsProbabilityMeasure (P.paying.testLaw y) := by
  let G := P.finite.rawTree y
  exact (Measure.isProbabilityMeasure_map_iff (P.measurable_read hy).aemeasurable).2
    ((hrow m row hr).2.2.2.2.2.2.2 G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)

theorem finite_test_projection {y : CreationLabels I c} (hy : y ∈ P.finite.occupied) :
    (P.paying.testLaw y).map (fun z : B × ℝ × ℝ => (PUnit.unit, z.2)) = P.finite.paying.testLaw y := by
  change ((rawLaw row (P.finite.rawTree y).level (P.finite.rawTree y).tree).map (P.read y)).map _ = _
  rw [Measure.map_map (measurable_const.prodMk measurable_snd) (P.measurable_read hy)]
  convert P.finite.finiteTest_law hy using 2
  funext z
  exact Prod.ext (Subsingleton.elim _ _) rfl

end RawNativeSourcePiece
end SKUpper.Marked
