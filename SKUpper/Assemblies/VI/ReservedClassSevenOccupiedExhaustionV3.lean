module
public import SKUpper.Statements.VI.ReservedClassSevenOccupiedExhaustionV3
public import SKUpper.Assemblies.VI.ReservedClassSevenFreshV2
public import SKUpper.Assemblies.VI.ReservedClassSevenOccupiedPayoffV3
import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

theorem reservedClassSevenOccupiedOriginal_splitV3
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    {D : Trial} (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {exterior : Set (Level × Level)} (paired : ReservedPairedAppendsV3 D exterior)
    (a : ℝ) (key : ReservedSourceKeyV2) :
    reservedClassSevenOccupiedOriginalV3 paired key = fun y =>
      reservedClassSevenOccupiedPayoffV3 paired a false key y +
      reservedClassSevenOccupiedPayoffV3 paired a true key y := by
  funext y
  by_cases hy : y ∈ paired.occupied key
  · have occupied := hy
    obtain ⟨_, M, hM, _, _⟩ := occupied
    have h₁ : M.reservedSummand.first.1 ≠ M.reservedSummand.first.2 :=
      M.second.keep.spin_injective.ne M.first.distinct
    have h₂ : M.reservedSummand.second.1 ≠ M.reservedSummand.second.2 := M.second.distinct
    have hFresh := reservedClassSevenMomentOnV2_of_native row semigroup fork pair D K tag domain hρ
      y.1.2 a M.reservedSummand h₁ h₂ key.originalFirst key.freshPart
    have hm := reservedClassSevenMomentSplitV2 y.1.2 a M.reservedSummand
      key.originalFirst key.freshPart hFresh
    simp only [reservedClassSevenOccupiedOriginalV3, reservedClassSevenOccupiedPayoffV3,
      ite_eq_left hy, hM, ← hm]
    ring
  · simp [reservedClassSevenOccupiedOriginalV3, reservedClassSevenOccupiedPayoffV3, hy]

private theorem reservedPairedPiece_price_as_jointV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) :
    P.term.price = ∫ y, reservedPairedPieceIntegrandV3 P y
      ∂(π.prod (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s))) := by
  unfold ReservedPairedNativePieceV3.price reservedPairedPieceIntegrandV3
  rw [integral_indicator P.term.native.occupiedMeasurable]
  change (∫ y, _ ∂((P.term.native.base.prod
    (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s))).restrict P.term.native.occupied)) = _
  rw [P.term.base_eq]

private theorem reservedClassSevenKeyedPiece_integral_eqV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) (key : ReservedSourceKeyV2) :
    (∫ y, reservedClassSevenKeyedPieceV3 P key y
      ∂(π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)))) =
      if P.key = key then P.term.price else 0 := by
  by_cases e : P.key = key
  · cases e
    simp only [reservedClassSevenKeyedPieceV3, dite_true, ite_true]
    exact (reservedPairedPiece_price_as_jointV3 P).symm
  · simp [reservedClassSevenKeyedPieceV3, e]

theorem reservedClassSevenOccupiedPayoff_integrableV3
    {D : Trial} {π : Measure (Level × Level)} {i : ℕ} {C V a : ℝ}
    (cover : ReservedReceiverCoverV2 D π i C V a) (rawError : Bool)
    (phase : ReservedPairedPhaseExhaustionV3 (cover.nativePieces rawError 1))
    (key : ReservedSourceKeyV2) :
    Integrable (reservedClassSevenOccupiedPayoffV3 cover.paired a rawError key)
      (π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) := by
  rw [reservedClassSevenOccupiedPayoff_eq_pieceSumV3 (cover.partition rawError 1) key]
  exact integrable_finsetSum _ (fun j _ =>
    reservedClassSevenKeyedPiece_integrableV3 _ (phase.integrable j) key)

theorem reservedClassSevenReplacement_eq_occupiedIntegralsV3
    {D : Trial} {π : Measure (Level × Level)} {i : ℕ} {C V a : ℝ}
    (cover : ReservedReceiverCoverV2 D π i C V a) (rawError : Bool)
    (phase : ReservedPairedPhaseExhaustionV3 (cover.nativePieces rawError 1)) :
    reservedReplacementIntegral D π a rawError =
      ∑ key ∈ reservedClassSevenCoverKeysV3 cover,
        ∫ y, reservedClassSevenOccupiedPayoffV3 cover.paired a rawError key y
          ∂(π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) := by
  let pieces := cover.nativePieces rawError 1
  have hkey (j) : (pieces j).key ∈ reservedClassSevenCoverKeysV3 cover := by
    cases rawError
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  rw [reservedReplacementIntegral_eq_pairedPricesV3 phase]
  symm
  calc
    _ = ∑ key ∈ reservedClassSevenCoverKeysV3 cover, ∑ j : Fin (cover.count rawError 1),
          if (pieces j).key = key then (pieces j).term.price else 0 := by
      apply Finset.sum_congr rfl
      intro key _
      rw [reservedClassSevenOccupiedPayoff_eq_pieceSumV3 (cover.partition rawError 1) key]
      change (∫ y : key.Labels, ∑ j, reservedClassSevenKeyedPieceV3 (pieces j) key y
        ∂(π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)))) = _
      rw [integral_finsetSum _ (fun j _ => reservedClassSevenKeyedPiece_integrableV3 _ (phase.integrable j) key)]
      exact Finset.sum_congr rfl (fun j _ => reservedClassSevenKeyedPiece_integral_eqV3 (pieces j) key)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single_of_mem (pieces j).key (hkey j)]
      · simp [pieces]
      · intro key _ ne
        exact ite_eq_right (Ne.symm ne)

set_option maxHeartbeats 550000 in

theorem reservedClassSevenSignedExhaustionV3_of_occupied
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    (original : ReservedClassSevenOccupiedOriginalExhaustionV3Statement) :
    ReservedClassSevenSignedExhaustionV2Statement := by
  intro D K tag i π a C G V domain ha certificate
  obtain ⟨C₀, _, _, cover, phase, _, _⟩ := certificate
  let b := min a 1
  let keys := reservedClassSevenCoverKeysV3 cover
  let ρ := fun key : ReservedSourceKeyV2 => Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)
  let q := fun key : ReservedSourceKeyV2 => reservedClassSevenOccupiedOriginalV3 cover.paired key
  let r := fun rawError key => reservedClassSevenOccupiedPayoffV3 cover.paired b rawError key
  let _ : IsFiniteMeasure π := (phase false 1).finite
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  have split (key : ReservedSourceKeyV2) : q key = fun y => r false key y + r true key y :=
    reservedClassSevenOccupiedOriginal_splitV3 row semigroup fork pair K tag
      ⟨domain.1.1, domain.1.2.1, domain.1⟩ domain.2.1 cover.paired b key
  have hR (rawError key) : Integrable (r rawError key) (π.prod (ρ key)) :=
    reservedClassSevenOccupiedPayoff_integrableV3 cover rawError (phase rawError 1) key
  have hQ (key) : Integrable (q key) (π.prod (ρ key)) := by
    rw [split]
    exact (hR false key).add (hR true key)
  unfold signedClassIntegral weightedResponseIntegral
  calc
    _ = ∫ z, ∑ key ∈ keys, ∫ w, q key (z,w) ∂ρ key ∂π :=
      integral_congr_ae (original D K tag i π a C G V domain ha C₀ cover phase)
    _ = ∑ key ∈ keys, ∫ y, q key y ∂(π.prod (ρ key)) := by
      rw [integral_finsetSum _ (fun key _ => (hQ key).integral_prod_left)]
      exact Finset.sum_congr rfl (fun key _ => (integral_prod _ (hQ key)).symm)
    _ = (∑ key ∈ keys, ∫ y, r false key y ∂(π.prod (ρ key))) +
          ∑ key ∈ keys, ∫ y, r true key y ∂(π.prod (ρ key)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro key _
      rw [split, integral_add (hR false key) (hR true key)]
    _ = _ := by
      rw [reservedClassSevenReplacement_eq_occupiedIntegralsV3 cover false (phase false 1),
        reservedClassSevenReplacement_eq_occupiedIntegralsV3 cover true (phase true 1)]

end SKUpper
