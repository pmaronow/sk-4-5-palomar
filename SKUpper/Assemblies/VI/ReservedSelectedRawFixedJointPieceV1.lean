module
public import SKUpper.Assemblies.VI.ReservedSelectedRawFixedJointV1
public import SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal

namespace SKUpper.Route

def reservedSelectedRawFixedJointPieceV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {i J : ℕ} {E : ExtractionInput}
    {precision a C V B : ℝ} {X : IndexedTest} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) (hC : 1 ≤ C)
    (P : ReservedPairedNativePieceV3 D (orderedTest X) a true paired key)
    (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let M' := M.reservedSummand
      key.meet M = pairMeet M'.history.original (if key.originalFirst then M'.second else M'.first))
    (later : Bool)
    (hPreset : ∀ y ∈ P.native.occupied, reservedOriginalMeetV2 key (P.native.source y) =
      if later then y.1.1 else y.1.2)
    (band : Fin key.rankCount → ℕ)
    (onBand : ∀ j y, y ∈ P.native.occupied → freeQuantile D (y.2 j) ∈ cdfBand D (band j)) :
    ReservedCoverPieceV2 D (orderedTest X) a paired true i J C V := by
  let charge (_ : Option ℕ) (_ : ℕ) : Measure (Level × Level) :=
    if P.native.paying.law = 0 then 0 else P.variation
  refine ⟨key, P, band, ?_, .fixedJoint, ?_, charge, charge, ?_⟩
  · intro j
    let _ : IsFiniteMeasure (orderedTest X) := saved.2.2.2.2.2.1
    have hMass : orderedTest X univ ≤ ENNReal.ofReal C :=
      (reservedOrderedTest_mass_le_one_of_savedV5 saved).trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC)
    change FreeOccurrenceBound D (band j) C
      (Marked.creationMeasure P.native.base D.s key.rankCount P.native.occupied) (fun y => y.2 j)
    rw [P.base_eq]
    exact reservedCoherentRankOccurrenceV3 P.native.occupiedMeasurable j (band j) C hMass (onBand j)
  · intro _
    simp [not_lt_of_ge (reservedCoherentBandNotTinyV3 test (band P.native.slot))]
  · dsimp only
    by_cases hZero : P.native.paying.law = 0
    · simp [hZero, charge, Pi.zero_def]
    · simp only [ite_eq_right hZero, ite_true]
      refine ⟨hPrefix, selectedRawFixedJoint_of_onStem_at_preset domain P hPrefix hMeet later hPreset, ?_⟩
      simp [charge, hZero]

end SKUpper.Route
