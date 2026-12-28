module
public import SKUpper.Marked.AtomicTrial
public import SKUpper.Marked.NativeAppend

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def spinRecordAppend {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : RecordAppend m T (Configuration m) where
  vertex := v
  arm := finiteCascadeLinearTerminalTree
  readArm := finiteCascadeLinearRecordSpin
  measurable_readArm := measurable_finiteCascadeLinearRecordSpin

theorem spinRecordAppend_tree {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) :
    (spinRecordAppend (m := m) v).after = finiteCascadeVertexGraft v := by
  induction v with
  | root T => rfl
  | child v ih => exact congrArg FiniteTerminalGenealogy.advance ih
  | left v ih => exact congrArg (fun t => FiniteTerminalGenealogy.fork t _) ih
  | right v ih => exact congrArg (FiniteTerminalGenealogy.fork _) ih

def protectedSpinAppends (m : ℕ) : RecordAppends m protectedTree (Configuration m) (Configuration m) where
  first := spinRecordAppend (.child (.root _))
  second := spinRecordAppend (.child (.right (.child (.root _))))

theorem protectedSpinComparison (D : Trial) (ζ : SourceParameters) (row : AdmissibleRow (twoProbeRow D ζ))
    (edge : ∀ g l r x, l ≤ r → IsProbabilityMeasure (freshEdge (twoProbeRow D ζ) g l r x))
    (p q : Level) (ord : q ≤ p)
    (Z : (RawSample ((D.N-1)+2) protectedTree × Configuration ((D.N-1)+2)) ×
      Configuration ((D.N-1)+2) → ℝ) (hZ : Measurable Z) (M : ℝ) (bound : ∀ x, |Z x| ≤ M) :
    let R := twoProbeRow D ζ
    let a := protectedSpinAppends ((D.N-1)+2)
    ∀ t ∈ ({p,q} : Set Level),
      let Q := protectedSchedule t q
      let e := rowScheduleKernel R Q
      IsProbabilityMeasure (rawLaw R Q a.second.after) ∧
      (rawLaw R Q a.first.after).map a.first.read = (rawLaw R Q protectedTree).compProd (a.first.kernel R Q e) ∧
      (rawLaw R Q a.second.after).map a.read = a.staged R Q e ∧
      Integrable (fun r => Z (a.read r)) (rawLaw R Q a.second.after) ∧
      (∫ r, Z (a.read r) ∂rawLaw R Q a.second.after) = ∫ y, Z y ∂a.staged R Q e := by
  intro R a t ht Q e
  have hqt : q ≤ t := by rcases ht with h | h <;> simp_all
  have law := recordAppends_on R row Q
    ((protectedSchedule_antitone_iff _ _).2 hqt) a edge
  let hp : IsProbabilityMeasure (rawLaw R Q a.second.after) := law.1
  refine ⟨law.1,law.2.1,law.2.2,?_,?_⟩
  · exact Integrable.of_bound (hZ.comp a.measurable_read).aestronglyMeasurable M
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using bound (a.read r))
  · dsimp only [e]
    rw [← law.2.2, integral_map a.measurable_read.aemeasurable hZ.aestronglyMeasurable]

abbrev atomicProtectedComparison (D : Trial) (ζ : SourceParameters) :=
  protectedSpinComparison (rootAtomTrial D) ζ (rootAtomTrial_admissible D ζ) (rootAtomTrial_edges D ζ)

end SKUpper.Marked
