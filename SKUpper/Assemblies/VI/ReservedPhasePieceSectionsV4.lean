module

public import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4
public import SKUpper.Assemblies.VI.ReservedPairedPieceIntegrableV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace SKUpper

abbrev reservedPhasePieceKeysV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired) : Finset ReservedSourceKeyV2 :=
  Finset.univ.image (fun j => (pieces j).key)

theorem reservedOccupiedPayoff_zero_of_not_pieceKeyV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces)
    (key : ReservedSourceKeyV2) (hkey : key ∉ reservedPhasePieceKeysV4 pieces) (y : key.Labels) :
    reservedClassSevenOccupiedPayoffV3 paired a rawError key y = 0 := by
  have ho : y ∉ paired.occupied key := fun h => hkey (reservedClassSevenOccupiedKey_mem_pieceKeysV3 partition key h)
  simp [reservedClassSevenOccupiedPayoffV3, ho]

theorem reservedPhasePieceSections_aeV4 (row : RowKernelStatement) {D : Trial} {π : Measure (Level × Level)}
    [IsFiniteMeasure π]
    {a : ℝ} (ha : 0 ≤ a) {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired) :
    ∀ᵐ z ∂π, ∀ j, Integrable (fun w => reservedPairedPieceIntegrandV3 (pieces j) (z,w))
      (reservedRankLawV4 D (pieces j).key.rankCount) := by
  let _ := Marked.freeRanks_finite D
  exact ae_all_iff.mpr fun j => (reservedPairedPieceIntegrand_integrableV4 row ha (pieces j)).prod_right_ae

private theorem reservedKeyedPiece_section_integrableV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (piece : ReservedPairedNativeCoverPieceV3 D π a rawError paired) (z : Level × Level)
    (hz : Integrable (fun w => reservedPairedPieceIntegrandV3 piece (z,w))
      (reservedRankLawV4 D piece.key.rankCount)) (key : ReservedSourceKeyV2) :
    Integrable (fun w => reservedClassSevenKeyedPieceV3 piece key (z,w)) (reservedRankLawV4 D key.rankCount) := by
  by_cases h : piece.key = key
  · subst key
    simpa only [reservedClassSevenKeyedPieceV3, dite_true] using hz
  · simp [reservedClassSevenKeyedPieceV3, h]

theorem reservedOccupiedPayoff_section_integrableV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces) (z : Level × Level)
    (hz : ∀ j, Integrable (fun w => reservedPairedPieceIntegrandV3 (pieces j) (z,w))
      (reservedRankLawV4 D (pieces j).key.rankCount)) (key : ReservedSourceKeyV2) :
    Integrable (fun w => reservedClassSevenOccupiedPayoffV3 paired a rawError key (z,w))
      (reservedRankLawV4 D key.rankCount) := by
  rw [reservedClassSevenOccupiedPayoff_eq_pieceSumV3 partition key]
  exact integrable_finsetSum _ (fun j _ => reservedKeyedPiece_section_integrableV4 (pieces j) z (hz j) key)

private theorem reservedKeyedPiece_section_integralV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (piece : ReservedPairedNativeCoverPieceV3 D π a rawError paired) (z : Level × Level)
    (key : ReservedSourceKeyV2) :
    (∫ w, reservedClassSevenKeyedPieceV3 piece key (z,w) ∂reservedRankLawV4 D key.rankCount) =
      if piece.key = key then
        ∫ w, reservedPairedPieceIntegrandV3 piece (z,w) ∂reservedRankLawV4 D piece.key.rankCount
      else 0 := by
  by_cases h : piece.key = key
  · subst key
    simp [reservedClassSevenKeyedPieceV3]
  · simp [reservedClassSevenKeyedPieceV3, h]

theorem reservedPhasePieceSections_eq_keysV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {rawError : Bool} {n : ℕ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a rawError paired}
    (partition : ReservedPairedSourcePartitionV3 paired pieces) (z : Level × Level) (tied : Bool)
    (hz : ∀ j, Integrable (fun w => reservedPairedPieceIntegrandV3 (pieces j) (z,w))
      (reservedRankLawV4 D (pieces j).key.rankCount)) :
    (∑ key ∈ (reservedPhasePieceKeysV4 pieces).filter (fun key => key.tied = tied),
      ∫ w, reservedClassSevenOccupiedPayoffV3 paired a rawError key (z,w) ∂reservedRankLawV4 D key.rankCount) =
    ∑ j, if (pieces j).key.tied = tied then
      ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w) ∂reservedRankLawV4 D (pieces j).key.rankCount
    else 0 := by
  let T := (reservedPhasePieceKeysV4 pieces).filter (fun key => key.tied = tied)
  let pay : Fin n → ℝ := fun j =>
    ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w) ∂reservedRankLawV4 D (pieces j).key.rankCount
  have hj (j : Fin n) : (pieces j).key ∈ T ↔ (pieces j).key.tied = tied := by
    have h : (pieces j).key ∈ reservedPhasePieceKeysV4 pieces := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [T, h]
  calc
    _ = ∑ key ∈ T, ∑ j : Fin n, if (pieces j).key = key then pay j else 0 := by
      apply Finset.sum_congr rfl
      intro key _
      rw [reservedClassSevenOccupiedPayoff_eq_pieceSumV3 partition key]
      change (∫ w, ∑ j, reservedClassSevenKeyedPieceV3 (pieces j) key (z,w)
        ∂reservedRankLawV4 D key.rankCount) = _
      rw [integral_finsetSum _ (fun j _ => reservedKeyedPiece_section_integrableV4 (pieces j) z (hz j) key)]
      exact Finset.sum_congr rfl fun j _ => reservedKeyedPiece_section_integralV4 (pieces j) z key
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (pieces j).key.tied = tied
      · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (pieces j).key ((hj j).mpr h)]
        · simp [pay]
        · intro key _ ne
          exact ite_eq_right (Ne.symm ne)
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro key hk
        have hne : (pieces j).key ≠ key := fun heq => h ((hj j).mp (by simpa only [heq] using hk))
        exact ite_eq_right hne

end SKUpper
