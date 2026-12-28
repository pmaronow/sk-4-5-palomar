module
public import SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SKUpper

def reservedZeroReceiverPieceV5 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} {payBand K : ℕ} {C V : ℝ} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a rawError paired key)
    (zero : P.native.paying.law = 0) (bands : Fin key.rankCount → ℕ) :
    ReservedCoverPieceV2 D π a paired rawError payBand K C V where
  key := key
  term := P
  bands := bands
  freeOccurrence := fun j => ⟨(measurable_pi_apply j).comp measurable_snd, by simp [zero], by rw [zero,Measure.map_zero]; exact Measure.zero_le _⟩
  route := .fixed
  tinyRoute := fun h => (h zero).elim
  selected := 0
  parent := 0
  receives := by rw [ite_eq_left zero]; exact ⟨rfl,rfl⟩

theorem reservedTinyReceiver_zero_onSavedV5 {D : Trial} {K : Constants D.β} {i J : ℕ}
    {E : ExtractionInput} {precision a C V : ℝ} {X : IndexedTest}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {rawError : Bool} (test : ReservedTrialTestV2On D K i E precision X)
    (P : ReservedCoverPieceV2 D (orderedTest X) a paired rawError i J C V)
    (tiny : P.route = .tiny) :
    P.term.native.paying.law = 0 ∧ P.selected = 0 ∧ P.parent = 0 := by
  have zero : P.term.native.paying.law = 0 := by
    by_contra h
    exact (not_lt_of_ge (reservedCoherentBandNotTinyV3 test (P.bands P.term.native.slot)))
      ((P.tinyRoute h).1 tiny)
  have received := P.receives
  dsimp only at received
  rw [ite_eq_left zero] at received
  exact ⟨zero,received⟩

theorem reservedOrderedTest_mass_le_one_of_savedV5 {D : Trial} {i : ℕ} {X : IndexedTest}
    {B : ℝ} (saved : ReservedExteriorOn D i X B) : orderedTest X univ ≤ 1 := by
  obtain ⟨_, _, _, _, input, _, _, _, second, _⟩ := saved
  have hMass : orderedTest X univ ≤ freeMeasure D univ := by
    have hSecond := second univ
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at hSecond
    exact hSecond.trans (input.trans Measure.restrict_le_self univ)
  refine hMass.trans ?_
  rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [D.floorRange.1])

def reservedNativeThermalPieceV5 {D : Trial} {K : Constants D.β} {i J : ℕ} {E : ExtractionInput}
    {precision a C V B : ℝ} {X : IndexedTest} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) (hC : 1 ≤ C) (rawError : Bool)
    (P : ReservedPairedNativePieceV3 D (orderedTest X) a rawError paired key)
    (thermal : key.freshPart = .thermal) (band : Fin key.rankCount → ℕ)
    (onBand : ∀ j y, y ∈ P.native.occupied → freeQuantile D (y.2 j) ∈ cdfBand D (band j))
    (departure : rawError = false → ∀ y : P.native.occupied, ∃ stem, P.thermalDeparture y stem) :
    ReservedCoverPieceV2 D (orderedTest X) a paired rawError i J C V := by
  let charge := fun (_ : Option ℕ) (_ : ℕ) =>
    if P.native.paying.law = 0 then 0 else P.variation
  let route := if rawError then ReservedMeetV2.jointThermal else ReservedMeetV2.unusedThermal
  refine ⟨key, P, band, ?_, route, ?_, charge, charge, ?_⟩
  · intro j
    let _ : IsFiniteMeasure (orderedTest X) := saved.2.2.2.2.2.1
    have hm : orderedTest X univ ≤ ENNReal.ofReal C :=
      (reservedOrderedTest_mass_le_one_of_savedV5 saved).trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC)
    change FreeOccurrenceBound D (band j) C
      (Marked.creationMeasure P.native.base D.s key.rankCount P.native.occupied) (fun y => y.2 j)
    rw [P.base_eq]
    exact reservedCoherentRankOccurrenceV3 P.native.occupiedMeasurable j (band j) C hm (onBand j)
  · intro _
    cases rawError <;> simp [route, not_lt_of_ge (reservedCoherentBandNotTinyV3 test (band P.native.slot))]
  · by_cases h : P.native.paying.law = 0
    · rw [ite_eq_left h]
      simp [charge,h,Pi.zero_def]
    · cases rawError
      · simpa [h,route,charge,thermal] using departure rfl
      · simp [charge,h,route,thermal]

end SKUpper
