module
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical
namespace SKUpper

def reservedClassSevenOccupiedPayoffV3 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError : Bool)
    (key : ReservedSourceKeyV2) (y : key.Labels) : ℝ :=
  if y ∈ paired.occupied key then
    match paired.moves key y with
    | some M =>
      key.outside D y.1 M * M.coefficient *
        reservedReplacementMoment (D := D) y.1.2 a M.reservedSummand key.originalFirst key.freshPart rawError
    | none => 0
  else 0

theorem reservedPairedPieceIntegrand_eq_occupiedPayoffV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired)
    {y : P.key.Labels} (hy : y ∈ P.term.native.occupied) :
    reservedPairedPieceIntegrandV3 P y = reservedClassSevenOccupiedPayoffV3 paired a rawError P.key y := by
  let N := P.term.native
  let M := N.source y
  let read := fun x : ObservedTreeSample D.N M.second.arity 3 =>
    N.test y (x.1, x.2.1 ∘ N.draw y, x.2.2)
  let mulTests := fun x : PUnit × ℝ × ℝ => x.2.1 * x.2.2
  have hm : Measurable mulTests := measurable_snd.fst.mul measurable_snd.snd
  have hread : Measurable read :=
    Marked.measurable_sourceObservationRead N.source N.draw N.test (N.testMeasurable y hy)
  simp only [reservedPairedPieceIntegrandV3, Set.indicator_of_mem hy, reservedClassSevenOccupiedPayoffV3,
    ite_eq_left (P.term.occupied_subset hy), P.term.moves_eq y hy]
  change N.outside y * M.coefficient *
      (∫ x, mulTests x ∂((observedTreeLaw (physicalRow D) M.second.after.original
        (N.draw y ∘ N.path) (N.mark y)).map read)) = _
  rw [P.term.outside_eq y hy, integral_map hread.aemeasurable hm.aestronglyMeasurable]
  rw [show N.draw y ∘ N.path = reservedSourcePath M from P.term.paths y hy,
    show N.mark y = reservedSourceMark M from P.term.marks y hy]
  congr 1
  change (∫ x, mulTests (read x) ∂physicalSummandLaw D M.reservedSummand 2 3) =
    reservedReplacementMoment (D := D) y.1.2 a M.reservedSummand P.key.originalFirst P.key.freshPart rawError
  apply integral_congr_ae
  filter_upwards [] with x
  have ht := P.term.tests y hy x
  exact congrArg (fun p : ℝ × ℝ => p.1 * p.2) ht

private theorem reservedPairedPieceIntegrand_measurableV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) :
    Measurable (reservedPairedPieceIntegrandV3 P) := by
  let κ : Kernel P.key.Labels (PUnit × ℝ × ℝ) :=
    ⟨P.term.native.paying.testLaw, P.term.native.measurableLaw⟩
  have h := (measurable_snd.fst.mul measurable_snd.snd :
    Measurable (fun x : PUnit × ℝ × ℝ => x.2.1 * x.2.2)).stronglyMeasurable.integral_kernel (κ := κ)
  exact (P.term.measurableCoefficient.mul h.measurable).indicator P.term.native.occupiedMeasurable

def reservedClassSevenKeyedPieceV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) (key : ReservedSourceKeyV2) :
    key.Labels → ℝ :=
  if h : P.key = key then h ▸ (reservedPairedPieceIntegrandV3 P) else fun _ => 0

theorem reservedClassSevenOccupiedKey_mem_pieceKeysV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool} {n : ℕ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces) (key : ReservedSourceKeyV2)
    {y : key.Labels} (hy : y ∈ paired.occupied key) :
    key ∈ Finset.univ.image (fun j => (pieces j).key) := by
  obtain ⟨part, piece_eq⟩ := partition key
  obtain ⟨j, hj⟩ := (part.covers y).2 hy
  change y ∈ part.piece j at hj
  have hk : (pieces j).key = key := by
    by_contra h
    have hp := piece_eq j
    rw [dite_eq_right h] at hp
    rw [hp] at hj
    exact hj
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hk⟩

theorem reservedClassSevenOccupiedPayoff_eq_pieceSumV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool} {n : ℕ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces) (key : ReservedSourceKeyV2) :
    reservedClassSevenOccupiedPayoffV3 paired a rawError key =
      fun y => ∑ j, reservedClassSevenKeyedPieceV3 (pieces j) key y := by
  obtain ⟨part, piece_eq⟩ := partition key
  let f := fun j => reservedClassSevenKeyedPieceV3 (pieces j) key
  have hF (j : Fin n) (y : key.Labels) :
      f j y = if y ∈ part.piece j then reservedClassSevenOccupiedPayoffV3 paired a rawError key y else 0 := by
    dsimp only [f, reservedClassSevenKeyedPieceV3]
    by_cases h : (pieces j).key = key
    · cases h
      simp only [dite_true]
      have hSet := piece_eq j
      simp only [dite_true] at hSet
      rw [hSet]
      split
      · rename_i hy
        exact reservedPairedPieceIntegrand_eq_occupiedPayoffV3 (pieces j) hy
      · rename_i hy
        exact Set.indicator_of_notMem hy _
    · have hSet := piece_eq j
      rw [dite_eq_right h] at hSet ⊢
      simp [hSet]
  have hSum : (fun y => ∑ j, f j y) = reservedClassSevenOccupiedPayoffV3 paired a rawError key := by
    funext y
    by_cases hy : y ∈ paired.occupied key
    · obtain ⟨j, hj⟩ := (part.covers y).2 hy
      change y ∈ part.piece j at hj
      rw [Finset.sum_eq_single j]
      · simp [hF, hj]
      · intro l _ hl
        rw [hF, ite_eq_right]
        intro hx
        exact (Set.disjoint_left.mp (part.disjoint_piece hl) hx hj).elim
      · simp
    · have hzero (j : Fin n) : f j y = 0 := by
        rw [hF, ite_eq_right]
        exact fun h => hy ((part.covers y).1 ⟨j,h⟩)
      simp [hzero, reservedClassSevenOccupiedPayoffV3, hy]
  exact hSum.symm

theorem reservedClassSevenKeyedPiece_integrableV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired)
    (hP : Integrable (reservedPairedPieceIntegrandV3 P)
      (π.prod (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s))))
    (key : ReservedSourceKeyV2) :
    Integrable (reservedClassSevenKeyedPieceV3 P key)
      (π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) := by
  unfold reservedClassSevenKeyedPieceV3
  split
  · rename_i h
    cases h
    exact hP
  · exact integrable_zero _ _ _

theorem reservedClassSevenOccupiedPayoff_measurableV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool} {n : ℕ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces) (key : ReservedSourceKeyV2) :
    Measurable (reservedClassSevenOccupiedPayoffV3 paired a rawError key) := by
  rw [reservedClassSevenOccupiedPayoff_eq_pieceSumV3 partition key]
  apply Finset.measurable_sum
  intro j _
  unfold reservedClassSevenKeyedPieceV3
  split
  · rename_i h
    cases h
    exact reservedPairedPieceIntegrand_measurableV3 _
  · exact measurable_const

end SKUpper
