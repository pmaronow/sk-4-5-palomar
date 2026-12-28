module
public import SKUpper.Assemblies.VI.ReservedPairedPieceIntegrableV4
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.Statements.VI.ReservedNativeCertificateV2
public import SKUpper.Definitions.Local.VI.ReservedCertificate
import all SKUpper.Assemblies.VI.ReservedReplacementTransportV11
import all SKUpper.Assemblies.VI.ReservedClassSevenOverrunGeometryV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Classical

namespace SKUpper

structure ReservedPairedSelectedRowV1 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (key : ReservedSourceKeyV2) where
  occupied : Set key.Labels
  occupiedMeasurable : MeasurableSet occupied
  inhabitant : occupied.Nonempty
  occupiedSubset : occupied ⊆ paired.occupied key
  moves : occupied → Marked.SourceMoves D 4
  movesEq : ∀ y : occupied, paired.moves key y.val = some (moves y)
  ranks : ∀ y : occupied, (moves y).ranks = List.ofFn y.val.2
  slot : Fin key.rankCount
  paysAt : ∀ y : occupied, key.paysAt D y.val (moves y) slot
  arity : ℕ
  arityEq : ∀ y : occupied, arity = (moves y).second.arity
  path : Fin 3 → Fin arity
  pathEq : ∀ y : occupied, Fin.cast (arityEq y) ∘ path = reservedSourcePath (moves y)
  sides : (y : occupied) → List (Fin (moves y).second.arity)
  sidesNamed : ∀ y : occupied,
    let X := (moves y).reservedSummand
    (sides y).Nodup ∧ ∀ i ∈ sides y, i ≠ X.original 0 ∧
      i ∈ List.ofFn X.original ++ [X.first.1, X.first.2, X.second.1, X.second.2]

namespace ReservedPairedSelectedRowV1

variable {D : Trial} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (R : ReservedPairedSelectedRowV1 paired key)

@[expose] def readLaw (a : ℝ) (rawError : Bool) (y : R.occupied) : Measure (PUnit.{1} × ℝ × ℝ) :=
  let X := (R.moves y).reservedSummand
  (physicalSummandLaw D X 2 3).map
    (fun x => (PUnit.unit, reservedReplacementPair (D := D) y.val.1.2 a X
      key.originalFirst key.freshPart rawError x))

@[expose] def coefficient (y : R.occupied) : ℝ :=
  key.outside D y.val.1 (R.moves y) * (R.moves y).coefficient

private def fallback : R.occupied :=
  ⟨R.inhabitant.choose, R.inhabitant.choose_spec⟩

private def source (y : key.Labels) : Marked.SourceMoves D 4 :=
  if hy : y ∈ R.occupied then R.moves ⟨y, hy⟩ else R.moves R.fallback

private theorem source_eq {y : key.Labels} (hy : y ∈ R.occupied) :
    R.source y = R.moves ⟨y, hy⟩ := by simp [source, hy]

private theorem alignedSource {y : key.Labels} (hy : y ∈ R.occupied) :
    paired.moves key y = some (R.source y) := by
  rw [R.source_eq hy]
  exact R.movesEq ⟨y, hy⟩

private theorem canonical {y : key.Labels} (hy : y ∈ R.occupied) :
    CanonicalAppendGeometry (R.source y).firstSource ∧
      CanonicalAppendGeometry (R.source y).secondSource := by
  obtain ⟨A, u, _, he⟩ := reservedPairedMoves_from_phasePacketV4 paired (R.alignedSource hy)
  rw [he]
  exact ⟨A.val.firstGeometry, A.val.secondGeometry u⟩

private theorem totalArity (y : key.Labels) : R.arity = (R.source y).second.arity := by
  by_cases hy : y ∈ R.occupied
  · rw [R.source_eq hy]
    exact R.arityEq ⟨y, hy⟩
  · have hsource : R.source y = R.moves R.fallback := by
      unfold source
      rw [dite_eq_right hy]
    rw [hsource]
    exact R.arityEq R.fallback

private def draw (y : key.Labels) : Fin R.arity → Fin (R.source y).second.arity :=
  Fin.cast (R.totalArity y)

private def mark (y : key.Labels) : Fin 3 → Level := reservedSourceMark (R.source y)

private def outside (y : key.Labels) : ℝ :=
  if y ∈ R.occupied then key.outside D y.1 (R.source y) else 0

private def retainedSides (y : key.Labels) : List (Fin (R.source y).second.arity) :=
  if hy : y ∈ R.occupied then (R.source_eq hy).symm ▸ R.sides ⟨y, hy⟩ else []

private def actualTest (a : ℝ) (rawError : Bool) (y : key.Labels)
    (x : ObservedTreeSample D.N R.arity 3) : PUnit × ℝ × ℝ :=
  let X := (R.source y).reservedSummand
  let h : X.arity = R.arity := (R.totalArity y).symm
  (PUnit.unit, reservedReplacementPair (D := D) y.1.2 a X
    key.originalFirst key.freshPart rawError (x.1, x.2.1 ∘ Fin.cast h, x.2.2))

private def test (a : ℝ) (rawError : Bool) (y : key.Labels) :
    ObservedTreeSample D.N R.arity 3 → PUnit × ℝ × ℝ :=
  if y ∈ R.occupied then R.actualTest a rawError y else fun _ => (PUnit.unit, 0, 0)

private theorem draw_path {y : key.Labels} (hy : y ∈ R.occupied) :
    R.draw y ∘ R.path = reservedSourcePath (R.source y) := by
  have transfer {M N : Marked.SourceMoves D 4} (e : M = N)
      (hM : R.arity = M.second.arity) (hN : R.arity = N.second.arity)
      (h : Fin.cast hN ∘ R.path = reservedSourcePath N) :
      Fin.cast hM ∘ R.path = reservedSourcePath M := by
    subst N
    exact h
  exact transfer (R.source_eq hy) (R.totalArity y) (R.arityEq ⟨y, hy⟩) (R.pathEq ⟨y, hy⟩)

private theorem test_pullback (a : ℝ) (rawError : Bool)
    {y : key.Labels} (hy : y ∈ R.occupied)
    (x : ObservedTreeSample D.N (R.source y).second.arity 3) :
    R.test a rawError y (x.1, x.2.1 ∘ R.draw y, x.2.2) =
      (PUnit.unit, reservedReplacementPair (D := D) y.1.2 a (R.source y).reservedSummand
        key.originalFirst key.freshPart rawError x) := by
  have hcast : (x.2.1 ∘ R.draw y) ∘ Fin.cast (R.totalArity y).symm = x.2.1 := by
    funext j
    simp [draw, Function.comp_def, Fin.cast_cast]
  unfold test
  rw [ite_eq_left hy]
  exact congrArg (fun spins =>
    (PUnit.unit, reservedReplacementPair (D := D) y.1.2 a (R.source y).reservedSummand
      key.originalFirst key.freshPart rawError (x.1, spins, x.2.2))) hcast

private theorem test_measurable (a : ℝ) (rawError : Bool) {y : key.Labels}
    (hy : y ∈ R.occupied) : Measurable (R.test a rawError y) := by
  let h := R.totalArity y
  have hChange : Measurable
      (fun x : ObservedTreeSample D.N R.arity 3 => (x.1, x.2.1 ∘ Fin.cast h.symm, x.2.2)) :=
    measurable_fst.prodMk ((Measurable.of_eval fun j =>
      (measurable_pi_apply (Fin.cast h.symm j)).comp measurable_snd.fst).prodMk
      measurable_snd.snd)
  have hTest := measurable_reservedReplacementPairV11 (D := D) (R.source y).reservedSummand
    y.1.2 a key.originalFirst rawError key.freshPart
  unfold test
  rw [ite_eq_left hy]
  exact (measurable_const (a := PUnit.unit)).prodMk (hTest.comp hChange)

private theorem observationLaw_on (a : ℝ) (rawError : Bool)
    {y : key.Labels} (hy : y ∈ R.occupied) :
    Marked.sourceObservationLaw (physicalRow D) R.source R.draw R.path R.mark (R.test a rawError) y =
      R.readLaw a rawError ⟨y, hy⟩ := by
  unfold Marked.sourceObservationLaw
  rw [R.draw_path hy]
  simp_rw [R.test_pullback a rawError hy]
  change (physicalSummandLaw D (R.source y).reservedSummand 2 3).map _ = _
  rw [R.source_eq hy]
  rfl

private theorem observationLaw_off (a : ℝ) (rawError : Bool)
    {y : key.Labels} (hy : y ∉ R.occupied) :
    Marked.sourceObservationLaw (physicalRow D) R.source R.draw R.path R.mark (R.test a rawError) y =
      Measure.dirac (PUnit.unit, (0 : ℝ), (0 : ℝ)) := by
  let G := (R.source y).second.after.original
  have hRaw : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (Marked.normalizedRowLawsV3.1 D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hObs := Marked.observedTreeLaw_probability (physicalRow D) G (R.draw y ∘ R.path) (R.mark y) hRaw
  unfold Marked.sourceObservationLaw
  simp only [test, ite_eq_right hy, Measure.map_const]
  rw [hObs.measure_univ, one_smul]

private theorem observationLaw_measurable (a : ℝ) (rawError : Bool)
    (hLaw : Measurable (R.readLaw a rawError)) :
    Measurable (Marked.sourceObservationLaw (physicalRow D) R.source R.draw R.path R.mark
      (R.test a rawError)) := by
  let zero : {y : key.Labels // y ∈ R.occupiedᶜ} → Measure (PUnit.{1} × ℝ × ℝ) :=
    fun _ => Measure.dirac ((PUnit.unit : PUnit.{1}), (0 : ℝ), (0 : ℝ))
  have hm := hLaw.dite (g := zero) measurable_const R.occupiedMeasurable
  have heq : Marked.sourceObservationLaw (physicalRow D) R.source R.draw R.path R.mark
      (R.test a rawError) = fun y => if hy : y ∈ R.occupied
        then R.readLaw a rawError ⟨y, hy⟩ else zero ⟨y, hy⟩ := by
    funext y
    split
    next hy => exact R.observationLaw_on a rawError hy
    next hy => exact R.observationLaw_off a rawError hy
  rw [heq]
  exact hm

private def native (X : IndexedTest) (a : ℝ) (rawError : Bool)
    (hLaw : Measurable (R.readLaw a rawError)) :
    Marked.NativeSourcePieceV2 D (Level × Level) PUnit 4 D.N key.rankCount R.arity 3
      (physicalRow D) where
  base := orderedTest X
  original := id
  source := R.source
  occupied := R.occupied
  occupiedMeasurable := R.occupiedMeasurable
  firstCanonical := fun _ hy => (R.canonical hy).1
  secondCanonical := fun _ hy => (R.canonical hy).2
  occupiedRanks := fun y hy => (R.source_eq hy).symm ▸ R.ranks ⟨y, hy⟩
  ordered := fun _ hy => (paired.ordered _ (R.occupiedSubset hy).1).2.1.le
  outside := R.outside
  slot := R.slot
  draw := R.draw
  path := R.path
  mark := R.mark
  test := R.test a rawError
  measurableLaw := R.observationLaw_measurable a rawError hLaw
  testMeasurable := fun _ hy => R.test_measurable a rawError hy

private theorem coefficient_extend (X : IndexedTest) (a : ℝ) (rawError : Bool)
    (hLaw : Measurable (R.readLaw a rawError)) (y : key.Labels) :
    (R.native X a rawError hLaw).paying.coefficient y =
      if hy : y ∈ R.occupied then R.coefficient ⟨y, hy⟩ else 0 := by
  change R.outside y * (R.source y).coefficient = _
  by_cases hy : y ∈ R.occupied
  · simp [coefficient, outside, hy, R.source_eq hy]
  · simp [outside, hy]

def toNativePiece (X : IndexedTest) [IsFiniteMeasure (orderedTest X)]
    (a : ℝ) (rawError : Bool) (hLaw : Measurable (R.readLaw a rawError))
    (hCoefficient : Measurable R.coefficient) (C : ℝ)
    (hBound : ∀ᵐ y ∂Marked.creationMeasure (orderedTest X) D.s key.rankCount R.occupied,
      ∀ hy : y ∈ R.occupied, |R.coefficient ⟨y, hy⟩| ≤ C) :
    ReservedPairedNativePieceV3 D (orderedTest X) a rawError paired key := by
  have hm : Measurable (R.native X a rawError hLaw).paying.coefficient := by
    rw [funext (R.coefficient_extend X a rawError hLaw)]
    exact hCoefficient.dite (g := fun _ : {y : key.Labels // y ∈ R.occupiedᶜ} => (0 : ℝ)) measurable_const R.occupiedMeasurable
  refine {
    arity := R.arity
    native := R.native X a rawError hLaw
    base_eq := rfl
    original_eq := rfl
    occupied_subset := R.occupiedSubset
    moves_eq := fun _ hy => R.alignedSource hy
    outside_eq := fun y hy => by
      change R.outside y = key.outside D y.1 (R.source y)
      unfold outside
      split
      next _ => rfl
      next h => exact (h hy).elim
    payingSlot := fun y hy => by
      change key.paysAt D y (R.source y) R.slot
      rw [R.source_eq hy]
      exact R.paysAt ⟨y, hy⟩
    allDraws := fun y _ => ⟨R.totalArity y, rfl⟩
    paths := fun _ hy => R.draw_path hy
    marks := fun _ _ => rfl
    retainedSides := R.retainedSides
    retainedSidesNamed := ?_
    tests := fun _ hy x => congrArg Prod.snd (R.test_pullback a rawError hy x)
    measurableCoefficient := hm
    integrableCoefficient := ?_ }
  · intro y hy
    change let X := (R.source y).reservedSummand
      (R.retainedSides y).Nodup ∧ ∀ i ∈ R.retainedSides y, i ≠ X.original 0 ∧
        i ∈ List.ofFn X.original ++ [X.first.1, X.first.2, X.second.1, X.second.2]
    have transfer {M N : Marked.SourceMoves D 4} (e : M = N)
        (sides : List (Fin N.second.arity))
        (h : let X := N.reservedSummand
          sides.Nodup ∧ ∀ i ∈ sides, i ≠ X.original 0 ∧
            i ∈ List.ofFn X.original ++ [X.first.1, X.first.2, X.second.1, X.second.2]) :
        let X := M.reservedSummand
        let S := e.symm ▸ sides
        S.Nodup ∧ ∀ i ∈ S, i ≠ X.original 0 ∧
          i ∈ List.ofFn X.original ++ [X.first.1, X.first.2, X.second.1, X.second.2] := by
      subst N
      exact h
    have hy' : y ∈ R.occupied := hy
    have he : R.retainedSides y = (R.source_eq hy').symm ▸ R.sides ⟨y, hy'⟩ := by
      unfold retainedSides
      rw [dite_eq_left hy']
    with_unfolding_all rw [he]
    exact transfer (R.source_eq hy') (R.sides ⟨y, hy'⟩) (R.sidesNamed ⟨y, hy'⟩)
  · let _ : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
    change Integrable _ (Marked.creationMeasure (orderedTest X) D.s key.rankCount R.occupied)
    unfold Marked.creationMeasure
    apply Integrable.of_bound hm.aestronglyMeasurable C
    filter_upwards [hBound, ae_restrict_mem (μ := (orderedTest X).prod
      (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) R.occupiedMeasurable]
      with y h hy
    rw [Real.norm_eq_abs, R.coefficient_extend X a rawError hLaw, dite_eq_left hy]
    exact h hy

theorem coefficient_bound_onSaved {K : Constants D.β} {i : ℕ}
    {E : ExtractionInput} {precision B : ℝ} {X : IndexedTest}
    (trial : ReservedTrialTestV2On D K i E precision X) (saved : ReservedExteriorOn D i X B) :
    ∀ᵐ y ∂Marked.creationMeasure (orderedTest X) D.s key.rankCount R.occupied,
      ∀ hy : y ∈ R.occupied, |R.coefficient ⟨y, hy⟩| ≤ 864 * D.β ^ 4 := by
  obtain ⟨_, _, _, _, _, finite, _, marks, _⟩ := saved
  let _ : IsFiniteMeasure (orderedTest X) := finite
  let _ : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  let μ := (orderedTest X).prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))
  have hExteriorWeight : ∀ᵐ z ∂orderedTest X, |responseWeight D z| ≤ 2 := by
    filter_upwards [marks] with z hz
    change |reservedExteriorWeight D z| ≤ 2
    rw [abs_of_pos hz.2.2.2.2.2.2.1]
    exact hz.2.2.2.2.2.2.2
  have hWeight : ∀ᵐ y ∂μ, |responseWeight D y.1| ≤ 2 :=
    Measure.quasiMeasurePreserving_fst.ae hExteriorWeight
  change ∀ᵐ y ∂μ.restrict R.occupied, _
  filter_upwards [ae_restrict_of_ae hWeight] with y hw hy
  let M := R.moves ⟨y, hy⟩
  have hLaw := reservedScalarProbability Marked.normalizedRowLawsV3.1 trial M.reservedSummand.history.original
  have hCumulant := reservedScalarCumulant_le_six M.reservedSummand 0 1 hLaw
  change |key.outside D y.1 M * M.coefficient| ≤ _
  rw [ReservedSourceKeyV2.outside]
  simp only [abs_mul, abs_of_nonneg (reservedPrefactorBound D).1]
  have hSign : |(if key.tied then (1 : ℝ) else -1)| = 1 := by cases key.tied <;> norm_num
  rw [hSign, one_mul]
  calc
    _ ≤ 2 * (D.β ^ 4 / 8) * 6 * 576 := by
      gcongr <;> first
        | exact hw
        | exact (reservedPrefactorBound D).1
        | exact (reservedPrefactorBound D).2
        | exact hCumulant
        | exact reservedSourceWeightBound M
    _ = _ := by ring

def toNativePieceOnSaved {K : Constants D.β} {i : ℕ}
    {E : ExtractionInput} {precision B : ℝ} {X : IndexedTest}
    (trial : ReservedTrialTestV2On D K i E precision X) (saved : ReservedExteriorOn D i X B)
    (a : ℝ) (rawError : Bool) (hLaw : Measurable (R.readLaw a rawError))
    (hCoefficient : Measurable R.coefficient) :
    ReservedPairedNativePieceV3 D (orderedTest X) a rawError paired key := by
  let _ : IsFiniteMeasure (orderedTest X) := saved.2.2.2.2.2.1
  exact R.toNativePiece X a rawError hLaw hCoefficient (864 * D.β ^ 4)
    (R.coefficient_bound_onSaved trial saved)

section

variable (X : IndexedTest) [IsFiniteMeasure (orderedTest X)] (a : ℝ) (rawError : Bool)
    (hLaw : Measurable (R.readLaw a rawError)) (hCoefficient : Measurable R.coefficient)
    (C : ℝ)
    (hBound : ∀ᵐ y ∂Marked.creationMeasure (orderedTest X) D.s key.rankCount R.occupied,
      ∀ hy : y ∈ R.occupied, |R.coefficient ⟨y, hy⟩| ≤ C)

local notation "P" => R.toNativePiece X a rawError hLaw hCoefficient C hBound

theorem toNativePiece_occupied : (P).native.occupied = R.occupied := by
  unfold toNativePiece native
  rfl

theorem toNativePiece_slot : (P).native.slot = R.slot := by
  unfold toNativePiece native
  rfl

theorem toNativePiece_source (y : R.occupied) : (P).native.source y.val = R.moves y :=
  R.source_eq y.property

theorem toNativePiece_retainedSides (y : R.occupied) :
    HEq ((P).retainedSides y.val) (R.sides y) := by
  change HEq (R.retainedSides y.val) (R.sides y)
  have hSide : R.retainedSides y.val = (R.source_eq y.property).symm ▸ R.sides y := by
    unfold retainedSides
    rw [dite_eq_left y.property]
  rw [hSide]
  have transfer {M N : Marked.SourceMoves D 4} (e : M = N)
      (sides : List (Fin N.second.arity)) :
      HEq (e.symm ▸ sides : List (Fin M.second.arity)) sides := by
    subst N
    rfl
  exact transfer (R.source_eq y.property) (R.sides y)

theorem toNativePiece_testLaw (y : R.occupied) : (P).native.paying.testLaw y.val =
    R.readLaw a rawError y :=
  R.observationLaw_on a rawError y.property

theorem toNativePiece_testLaw_off (y : key.Labels) (hy : y ∉ R.occupied) :
    (P).native.paying.testLaw y = Measure.dirac (PUnit.unit, (0 : ℝ), (0 : ℝ)) :=
  R.observationLaw_off a rawError hy

theorem toNativePiece_coefficient (y : key.Labels) :
    (P).native.paying.coefficient y =
      if hy : y ∈ R.occupied then R.coefficient ⟨y, hy⟩ else 0 :=
  R.coefficient_extend X a rawError hLaw y

example (ha : 0 ≤ a) :
    let wrapped : ReservedPairedNativeCoverPieceV3 D (orderedTest X) a rawError paired := ⟨key, P⟩
    Integrable (reservedPairedPieceIntegrandV3 wrapped)
      ((orderedTest X).prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) :=
  reservedPairedPieceIntegrand_integrableV4 Marked.normalizedRowLawsV3.1 ha ⟨key, P⟩

end

end ReservedPairedSelectedRowV1

end SKUpper
