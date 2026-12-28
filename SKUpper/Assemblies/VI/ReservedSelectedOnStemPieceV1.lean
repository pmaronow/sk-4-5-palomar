module
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
public import SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
import all SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
public import SKUpper.Assemblies.VI.ReservedNativeTrivialReceiversV5

public section
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route

def selectedPrefixCoefficientV1 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a false paired key)
    (x : SelectedPayingBase P.native.slot) (w : ℝ) : ℝ :=
  if (x,w) ∈ selectedPayingOrderPiece P.native.slot D.s P.native.occupied then
    P.native.paying.coefficient (selectedPayingJoin P.native.slot (x,w)) else 0

private theorem directJoin_eq_selected {k : ℕ} (slot : Fin k)
    (x : SelectedPayingBase slot) (w : ℝ) :
    (x.1, fun j => if h : j = slot then w else x.2 ⟨j,h⟩) =
      selectedPayingJoin slot (x,w) := by
  refine Prod.ext (selectedPayingJoin_exterior slot (x,w)).symm ?_
  funext j
  by_cases h : j = slot
  · subst j
    exact (dite_eq_left rfl).trans (selectedPayingJoin_rank slot (x,w)).symm
  · exact (dite_eq_right h).trans (selectedPayingJoin_other slot (x,w) ⟨j,h⟩).symm

def reservedSelectedOnStemPieceV1 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) {i J : ℕ} {E : ExtractionInput}
    {precision a C V B : ℝ} {X : IndexedTest} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) (hC : 1 ≤ C)
    (P : ReservedPairedNativePieceV3 D (orderedTest X) a false paired key)
    (hPrefix : key.freshPart = .prefix)
    (hMeet : ∀ y ∈ P.native.occupied, let M := P.native.source y; let M' := M.reservedSummand
      key.meet M = pairMeet M'.history.original (if key.originalFirst then M'.second else M'.first))
    (band : Fin key.rankCount → ℕ)
    (onBand : ∀ j y, y ∈ P.native.occupied → freeQuantile D (y.2 j) ∈ cdfBand D (band j))
    (variation : RankVariationBound (selectedPrefixCoefficientV1 P) V) :
    ReservedCoverPieceV2 D (orderedTest X) a paired false i J C V := by
  let S := selectedPayingOrderPiece P.native.slot D.s P.native.occupied
  let k := selectedPrefixCoefficientV1 P
  let μ := (orderedTest X).prod (Measure.pi (fun _ : {j // j ≠ P.native.slot} => freeRanks D.s))
  let charge (depth : Option ℕ) (_ : ℕ) := if P.native.paying.law = 0 then 0 else
    exteriorOccurrences (Prod.fst : SelectedPayingBase P.native.slot → _) ((rankCells depth).map
      (fun h => μ.withDensityᵥ (rankContrast D.s k depth h)))
  have hmS : MeasurableSet S := selectedPayingOrderPiece_measurable _ _ P.native.occupiedMeasurable
  have hk : RankCoefficientOn D S k V := by
    refine ⟨hmS, ?_, ?_, variation⟩
    · change Measurable (S.indicator (P.native.paying.coefficient ∘ selectedPayingJoin P.native.slot))
      exact ((P.measurableCoefficient.comp (selectedPayingJoin P.native.slot).measurable).indicator hmS)
    · intro x w hw
      have hOff : (x,w) ∉ S := by
        intro h
        have hl : w ∈ Ioo (0 : ℝ) (1-D.s) := by
          unfold S selectedPayingOrderPiece at h
          exact h.2
        exact hw.elim (fun hp => hp h) (fun hp => hp hl)
      exact ite_eq_right hOff
  refine ⟨key, P, band, ?_, .onStem, ?_, charge, charge, ?_⟩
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
  · classical
    dsimp only
    by_cases hZero : P.native.paying.law = 0
    · simp [hZero, charge, Pi.zero_def]
    · simp only [ite_eq_right hZero, true_and]
      refine ⟨hPrefix, selectedIntactStem_of_meet domain P hPrefix hMeet, ?_⟩
      unfold ReservedUnprojectedPrefixV2
      dsimp only
      simp only [directJoin_eq_selected P.native.slot]
      let S' : Set (SelectedPayingBase P.native.slot × ℝ) :=
        {iw | selectedPayingJoin P.native.slot (iw.1,iw.2) ∈ P.native.occupied ∧
          iw.2 ∈ Ioo 0 (1-D.s)}
      have hSet : S' = S := by
        ext iw
        obtain ⟨x,w⟩ := iw
        rw [show S = selectedPayingOrderPiece P.native.slot D.s P.native.occupied from rfl]
        unfold S' selectedPayingOrderPiece
        rfl
      let k' := fun (x : SelectedPayingBase P.native.slot) (w : ℝ) =>
        if (x,w) ∈ S' then P.native.paying.coefficient (selectedPayingJoin P.native.slot (x,w)) else 0
      have hK : k' = k := by
        funext x w
        change (if (x,w) ∈ S' then _ else _) = selectedPrefixCoefficientV1 P x w
        unfold selectedPrefixCoefficientV1
        change (if (x,w) ∈ S' then _ else _) = (if (x,w) ∈ S then _ else _)
        by_cases h : (x,w) ∈ S
        · simp [h, hSet]
        · simp [h, hSet]
      refine ⟨?_, ?_⟩
      · change RankCoefficientOn D S' k' V
        rw [hSet, hK]
        exact hk
      · intro depth j
        let charge' := exteriorOccurrences Prod.fst ((rankCells depth).map
          (fun h => μ.withDensityᵥ (rankContrast D.s k' depth h)))
        change charge depth j = charge' ∧ charge depth j = charge'
        have hCharge : charge depth j = charge' := by
          unfold charge'
          rw [hK]
          exact ite_eq_right hZero
        exact ⟨hCharge,hCharge⟩

end SKUpper.Route
