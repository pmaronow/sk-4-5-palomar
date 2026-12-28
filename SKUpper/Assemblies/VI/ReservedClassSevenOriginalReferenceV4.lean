module

public import SKUpper.Statements.VI.ReservedClassSevenOriginalReferenceV4
public import SKUpper.Assemblies.VI.ReservedClassSevenOccupiedExhaustionV3
public import SKUpper.Assemblies.VI.ReservedClassSevenOriginalPhasesV3
public import SKUpper.Assemblies.VI.ReservedPhasePieceSectionsV4

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Classical

namespace SKUpper

private theorem connectedRankChart_add {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F G : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (b s : ReservedMoveShape) :
    reservedConnectedRankChartV4 A (fun u v => F u v + G u v) b s =
      fun w => reservedConnectedRankChartV4 A F b s w + reservedConnectedRankChartV4 A G b s w := by
  funext w
  unfold reservedConnectedRankChartV4
  dsimp only
  split <;> try simp
  split <;> simp [mul_add]

private theorem pairedPhaseRankChart_mem {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {P : ReservedPairedAppendsV3 D exterior}
    {raw tied : Bool} {n : ℕ} {pieces : Fin n → ReservedPairedNativeCoverPieceV3 D π a raw P}
    (part : ReservedPairedSourcePartitionV3 P pieces) (z : Level × Level) (hz : z ∈ exterior)
    (hi : ∀ j, Integrable (fun w => reservedPairedPieceIntegrandV3 (pieces j) (z,w))
      (reservedRankLawV4 D (pieces j).key.rankCount))
    (S : Finset ReservedMoveShape) (hS : (reservedPhasePieceKeysV4 pieces).image ReservedSourceKeyV2.second ⊆ S)
    (b s : ReservedMoveShape) :
    let A := P.appends tied ⟨z,hz⟩
    let F := reservedPhasePayoffV4 A z a raw tied
    Integrable (reservedConnectedRankChartV4 A F b s) (reservedRankLawV4 D (b.rankCount + s.rankCount)) ∧
      (s ∉ S → reservedConnectedRankChartV4 A F b s = 0) := by
  intro A F
  have hx : reservedConnectedRankChartV4 A F b s = fun w =>
      ∑ o : Bool, ∑ p ∈ ({.prefix,.thermal} : Finset OverlapPart),
        reservedClassSevenOccupiedPayoffV3 P a raw (reservedPhaseShapeKeyV4 tied b s o p) (z,w) :=
    funext (reservedPairedPhaseChart_eq_payoffsV4 P a raw tied z hz b s)
  rw [hx]
  constructor
  · exact integrable_finsetSum _ fun o _ => integrable_finsetSum _ fun p _ =>
      reservedOccupiedPayoff_section_integrableV4 part z hi (reservedPhaseShapeKeyV4 tied b s o p)
  · intro hs
    funext w
    have hzero (o : Bool) (p : OverlapPart) :
        reservedClassSevenOccupiedPayoffV3 P a raw (reservedPhaseShapeKeyV4 tied b s o p) (z,w) = 0 :=
      reservedOccupiedPayoff_zero_of_not_pieceKeyV4 part (reservedPhaseShapeKeyV4 tied b s o p) (fun hk =>
        hs (hS (Finset.mem_image_of_mem ReservedSourceKeyV2.second hk))) (z,w)
    simp only [hzero, Finset.sum_const_zero, Pi.zero_apply]

set_option maxHeartbeats 650000 in
private theorem pairedOriginalPhase_eq_sum
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {π : Measure (Level × Level)} {i : ℕ} {C V a : ℝ}
    (cover : ReservedReceiverCoverV2 D π i C V a) (z : Level × Level) (hz : z ∈ cover.exterior)
    (hi : ∀ raw j, Integrable (fun w => reservedPairedPieceIntegrandV3 (cover.nativePieces raw 1 j) (z,w))
      (reservedRankLawV4 D (cover.nativePieces raw 1 j).key.rankCount)) (tied : Bool) :
    reservedClassSevenPairedOriginalPhaseV3 cover.paired tied z =
      reservedPairedReplacementPhaseV3 cover.paired a false tied z +
        reservedPairedReplacementPhaseV3 cover.paired a true tied z := by
  let P := cover.paired
  let A := P.appends tied ⟨z,hz⟩
  let F := fun raw => reservedPhasePayoffV4 A z a raw tied
  let S := (reservedPhasePieceKeysV4 (cover.nativePieces false 1)).image ReservedSourceKeyV2.second ∪
    (reservedPhasePieceKeysV4 (cover.nativePieces true 1)).image ReservedSourceKeyV2.second
  have hs (raw : Bool) : (reservedPhasePieceKeysV4 (cover.nativePieces raw 1)).image ReservedSourceKeyV2.second ⊆ S := by
    cases raw
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hC (raw : Bool) (b s : ReservedMoveShape) :
      Integrable (reservedConnectedRankChartV4 A (F raw) b s) (reservedRankLawV4 D (b.rankCount + s.rankCount)) ∧
        (s ∉ S → reservedConnectedRankChartV4 A (F raw) b s = 0) :=
    pairedPhaseRankChart_mem (tied := tied) (cover.partition raw 1) z hz (hi raw) S (hs raw) b s
  have hPhase :
      reservedClassSevenPairedOriginalPhaseV3 P tied z = A.integral (fun u v => F false u v + F true u v) := by
    unfold reservedClassSevenPairedOriginalPhaseV3 componentClassValueWith
    rw [dite_eq_left hz]
    rw [← mul_assoc, ← connectedAppendsIntegral_const_mulV4]
    apply congrArg A.integral
    funext u v
    let X := A.summand u v
    have h₁ : X.first.1 ≠ X.first.2 :=
      (v.apply (A.second u)).keep.spin_injective.ne (u.apply A.first).distinct
    have h₂ : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
    have hm (o : Bool) (part : OverlapPart) : ReservedClassSevenMomentOnV2 (D := D) z.2 a X o part :=
      reservedClassSevenMomentOnV2_of_native row semigroup fork pair D K tag domain hρ z.2 a X h₁ h₂ o part
    dsimp only
    rw [reservedClassSevenPhysicalParts_splitV2 z.2 a (!tied) X (fun o _ _ p => hm o p)]
    dsimp only [F, reservedPhasePayoffV4, reservedClassSevenRankPayoffV2, X]
    ring
  have hExpand (raw : Bool) := reservedConnectedAppendsIntegral_eq_chartsV4 A (F raw) S
    (fun b s hs => (hC raw _ _).2 hs) (fun b s _ => (hC raw _ _).1)
  have hExpandSum := reservedConnectedAppendsIntegral_eq_chartsV4 A
    (fun u v => F false u v + F true u v) S
    (fun b s hs => by
      rw [connectedRankChart_add, (hC false _ _).2 hs, (hC true _ _).2 hs]
      ext w
      change (0 : ℝ) + 0 = 0
      exact zero_add _)
    (fun b s _ => by
      rw [connectedRankChart_add]
      exact (hC false _ _).1.add (hC true _ _).1)
  rw [hPhase, reservedPairedReplacementPhase_eq_rankV4 P a false tied z hz,
    reservedPairedReplacementPhase_eq_rankV4 P a true tied z hz]
  change A.integral (fun u v => F false u v + F true u v) = A.integral (F false) + A.integral (F true)
  rw [hExpandSum, hExpand false, hExpand true, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [connectedRankChart_add]
    exact integral_add (hC false _ _).1 (hC true _ _).1

theorem reservedClassSevenOccupiedOriginalExhaustionV3_of_referenceV4
    (row : RowKernelStatement) (semigroup : RowSemigroupStatement)
    (fork : PhysicalSourceNativeForkV3Statement) (pair : PhysicalSourceTreePairV3Statement)
    (reference : ReservedClassSevenOriginalReferenceV4Statement) :
    ReservedClassSevenOccupiedOriginalExhaustionV3Statement := by
  intro D K tag i π a C G V domain ha C₀ cover phases
  let b := min a 1
  let keys := reservedClassSevenCoverKeysV3 cover
  let P := cover.paired
  let ν := fun key : ReservedSourceKeyV2 => reservedRankLawV4 D key.rankCount
  let R := fun raw key => reservedClassSevenOccupiedPayoffV3 P b raw key
  let O := reservedClassSevenOccupiedOriginalV3 P
  let _ : IsFiniteMeasure π := (phases false 1).finite
  let _ : IsFiniteMeasure (freeRanks D.s) := Marked.freeRanks_finite D
  have dom : sourceTestDomain D K tag := ⟨domain.1.1,domain.1.2.1,domain.1⟩
  have hExt : ∀ᵐ z ∂π, z ∈ cover.exterior := by
    have h := ae_restrict_mem (μ := π) cover.exteriorMeasurable
    rwa [cover.exteriorLaw] at h
  have hRef : ∀ᵐ z ∂π, ∀ (hz : z ∈ cover.exterior) (tied : Bool),
      componentClassValue D (if tied then z.2 else z.1) z.2 6 =
        componentClassValueWith D z.2 (P.appends tied ⟨z,hz⟩) (!tied) 6 := by
    filter_upwards [hExt] with z hz'
    intro hz tied
    have ho := P.ordered z hz
    cases tied
    · let h : Nonempty (protectedAppendsChoice D z.1 z.2) := ⟨P.strict ⟨z,hz⟩⟩
      simpa [componentClassValue, withProtectedAppends, dite_eq_left h, ho.2.1, P, ReservedPairedAppendsV3.appends]
        using reference D K tag dom z.1 z.2 ho.1 ho.2.1.le ho.2.2
          (Classical.choice h) (P.strict ⟨z,hz⟩)
    · let h : Nonempty (protectedAppendsChoice D z.2 z.2) := ⟨P.tied ⟨z,hz⟩⟩
      simpa [componentClassValue, withProtectedAppends, dite_eq_left h, P, ReservedPairedAppendsV3.appends]
        using reference D K tag dom z.2 z.2 ho.1 le_rfl (ho.2.1.trans ho.2.2)
          (Classical.choice h) (P.tied ⟨z,hz⟩)
  apply reservedClassSevenOccupiedOriginal_of_phasesV3 cover hRef
  have hInt (raw : Bool) : ∀ᵐ z ∂π, ∀ j,
      Integrable (fun w => reservedPairedPieceIntegrandV3 (cover.nativePieces raw 1 j) (z,w))
        (ν (cover.nativePieces raw 1 j).key) :=
    ae_all_iff.mpr fun j => ((phases raw 1).integrable j).prod_right_ae
  have hIntR (raw : Bool) : ∀ᵐ z ∂π, ∀ k : keys,
      Integrable (fun w => R raw k.val (z,w)) (ν k.val) :=
    ae_all_iff.mpr fun k => (reservedClassSevenOccupiedPayoff_integrableV3 cover raw (phases raw 1) k.val).prod_right_ae
  filter_upwards [hExt, hInt false, hInt true, hIntR false, hIntR true,
    (phases false 1).phase, (phases true 1).phase] with z hz hf ht hRf hRt pf pt
  intro tied
  have hIntBoth (raw : Bool) : ∀ j,
      Integrable (fun w => reservedPairedPieceIntegrandV3 (cover.nativePieces raw 1 j) (z,w))
        (ν (cover.nativePieces raw 1 j).key) := match raw with
    | false => hf
    | true => ht
  have hSum (raw : Bool) :
      reservedPairedReplacementPhaseV3 P b raw tied z =
        ∑ k ∈ keys.filter (fun k => k.tied = tied), ∫ w, R raw k (z,w) ∂ν k := by
    let pieces := cover.nativePieces raw 1
    let T := reservedPhasePieceKeysV4 pieces
    have hsubset : T ⊆ keys := by
      cases raw
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hp : reservedPairedReplacementPhaseV3 P b raw tied z =
        ∑ j, if (pieces j).key.tied = tied then
          ∫ w, reservedPairedPieceIntegrandV3 (pieces j) (z,w) ∂ν (pieces j).key else 0 := by
      cases raw
      · exact pf tied
      · exact pt tied
    have hsec := reservedPhasePieceSections_eq_keysV4 (pieces := pieces) (cover.partition raw 1)
      z tied (hIntBoth raw)
    rw [hp, ← hsec]
    change (∑ k ∈ T.filter (fun k => k.tied = tied), ∫ w, R raw k (z,w) ∂ν k) = _
    apply Finset.sum_subset (Finset.filter_subset_filter _ hsubset)
    intro key hk hn
    have hkn : key ∉ T := fun h => hn (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hk).2⟩)
    have hzero (w : Fin key.rankCount → ℝ) : R raw key (z,w) = 0 :=
      reservedOccupiedPayoff_zero_of_not_pieceKeyV4 (pieces := pieces) (cover.partition raw 1) key hkn (z,w)
    simp only [hzero, integral_zero]
  change reservedClassSevenPairedOriginalPhaseV3 P tied z =
    ∑ k ∈ keys, if k.tied = tied then ∫ w, O k (z,w) ∂ν k else 0
  rw [pairedOriginalPhase_eq_sum row semigroup fork pair dom domain.2.1 cover z hz hIntBoth tied,
    hSum false, hSum true, ← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  split
  · rw [show O k = fun y => R false k y + R true k y from
      reservedClassSevenOccupiedOriginal_splitV3 row semigroup fork pair K tag dom domain.2.1 P b k]
    exact (integral_add (hRf ⟨k,hk⟩) (hRt ⟨k,hk⟩)).symm
  · rfl

end SKUpper
