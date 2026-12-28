module

public import SKUpper.Assemblies.VI.ReservedClassSevenRawThermalV4
public import SKUpper.Assemblies.VI.ReservedReceiverShapeBudgetV4
public import SKUpper.Definitions.Local.VI.ReservedReceivingV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Definitions.Local.II.VarianceClock
public import SKUpper.Definitions.Local.III.Source
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace SKUpper

attribute [local irreducible] reservedCoherentShapeKeysV4

theorem reservedScalarSourceLaw_probabilityV4 (rows : RowKernelStatement)
    (clocks : VarianceMapTransportStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (sectionFive : SectionFive D K tag) {k : ℕ} (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) := by
  have tr := clocks D K tag sectionFive
  have hm : Monotone (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 := by
    cases tag
    · change varianceMap D = id at tr
      rw [tr]
      exact ⟨monotone_id, rfl, rfl⟩
    · exact ⟨tr.1.2.2.2.2.1.monotone, tr.1.2.2.2.2.2.1, tr.1.2.2.2.2.2.2.1⟩
    · exact ⟨tr.1.2.2.2.2.1.monotone, tr.1.2.2.2.2.2.1, tr.1.2.2.2.2.2.2.1⟩
  obtain ⟨hMono, hzero, hone⟩ := hm
  have hFloor : imageProfile D ∈ QuantitativePaper.scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ (imageProfile D : Measure Level) {QuantitativePaper.zeroOverlap}
    rw [imageProfile, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hMono.measurable (measurableSet_singleton _)]
    exact D.profile.property.trans (measure_mono fun q hq => by
      have hq' : q = (0 : Level) := hq
      simp [hq', hzero, QuantitativePaper.zeroOverlap])
  have hspeed : 0 ≤ scalarSpeed D :=
    add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (reservedIncidentVarianceBounds D).1
  have hAdmissible : AdmissibleRow (responseScalarRow D) := by
    refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hFloor,
      fun _ => le_rfl, fun _ => ⟨by simp [responseScalarRow], ?_, ?_⟩⟩
    · exact fun a b h => mul_le_mul_of_nonneg_left h hspeed
    · refine ⟨⟨scalarSpeed D, hspeed⟩, lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_⟩
      change dist (scalarSpeed D * (a : ℝ)) (scalarSpeed D * (b : ℝ)) ≤
        scalarSpeed D * dist (a : ℝ) (b : ℝ)
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hspeed]
  exact (rows 1 _ hAdmissible).2.2.2.2.2.2.2
    G.depth (varianceMap D ∘ G.level) G.tree
    (by simp [G.schedule.2.1, hone]) (hMono.comp_antitone G.schedule.1)
    (by simp [G.schedule.2.2, hzero])

private def thermalMark {D : Trial} {key : ReservedSourceKeyV2} (slot : Fin key.rankCount)
    (y : key.Labels) : (Level × Level) × Level :=
  (y.1, freeQuantile D (y.2 slot))

private theorem measurable_thermalMark {D : Trial} {key : ReservedSourceKeyV2}
    (slot : Fin key.rankCount) : Measurable (thermalMark (D := D) (key := key) slot) :=
  measurable_fst.prodMk ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp
    ((measurable_pi_apply slot).comp measurable_snd))

private theorem thermalRankProduct_le (D : Trial) (π : Measure (Level × Level)) [IsFiniteMeasure π]
    (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) :
    (π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)).map
      (thermalMark (D := D) (key := key) slot) ≤ π.prod (freeMeasure D) := by
  let ν := Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  let _ : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let Q := freeQuantile D
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hEval : Measurable (Function.eval slot : (Fin key.rankCount → ℝ) → ℝ) := measurable_pi_apply _
  change (π.prod ν).map (Prod.map id (Q ∘ Function.eval slot)) ≤ _
  rw [← Measure.map_prod_map π ν measurable_id (hQ.comp hEval), Measure.map_id]
  apply Measure.prod_mono le_rfl
  rw [← Measure.map_map hQ hEval]
  change ((Measure.pi fun _ : Fin key.rankCount => freeRanks D.s).map (Function.eval slot)).map Q ≤ _
  rw [Measure.pi_map_eval, Measure.map_smul _ hQ.aemeasurable,
    show (freeRanks D.s).map Q = freeMeasure D from
      QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s]
  intro A
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left' ?_
  simpa using Finset.prod_le_prod (s := Finset.univ.erase slot)
    (g := fun _ => (1 : ℝ≥0∞)) (fun _ _ => reservedRankMass_le_one D)

private theorem pieceLaw {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key) :
    P.native.paying.law = (π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)).restrict
      P.native.occupied := by
  change (P.native.base.prod _).restrict _ = _
  rw [P.base_eq]

private theorem coefficient_le {D : Trial} {π : Measure (Level × Level)} {a C : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    ∀ᵐ y ∂P.native.paying.law, |P.native.paying.coefficient y| ≤ C * (432 * D.β^4) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  rw [pieceLaw]
  have hw' : ∀ᵐ y ∂(π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)),
      |responseWeight D y.1| ≤ C := Measure.quasiMeasurePreserving_fst.ae hw
  filter_upwards [ae_mono Measure.restrict_le_self hw', ae_restrict_mem P.native.occupiedMeasurable] with y hy ho
  let M := P.native.source y
  have hc := reservedScalarCumulant_le_six M.reservedSummand 0 1 (rowLaw M.reservedSummand.history.original)
  have hs : |(if key.tied then (1 : ℝ) else -1)| = 1 := by cases key.tied <;> norm_num
  change |P.native.outside y * M.coefficient| ≤ _
  rw [P.outside_eq y ho, ReservedSourceKeyV2.outside]
  simp only [abs_mul, hs, one_mul, abs_of_nonneg (reservedPrefactorBound D).1]
  have hp := reservedPrefactorBound D
  have hC : 0 ≤ C := (abs_nonneg _).trans hy
  have hB : 0 ≤ C * (D.β^4 / 8) := mul_nonneg hC (hp.1.trans hp.2)
  calc
    _ ≤ C * (D.β^4 / 8) * 6 * 576 :=
      mul_le_mul (mul_le_mul (mul_le_mul hy hp.2 hp.1 hC) hc (abs_nonneg _) hB)
        (reservedSourceWeightBound M) (abs_nonneg _) (mul_nonneg hB (by norm_num))
    _ = _ := by ring

private theorem pieceVariation_le {D : Trial} {π : Measure (Level × Level)} {a C : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a true paired key)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    reservedRawThermalJointVariationV4 P ≤ ENNReal.ofReal (C * (432 * D.β^4)) •
      ((π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)).restrict P.native.occupied).map
        (thermalMark (D := D) (key := key) P.native.slot) := by
  rw [← pieceLaw]
  exact reservedVariation_le_smul_map (measurable_thermalMark P.native.slot) P.integrableCoefficient
    (coefficient_le P rowLaw hw)

private def thermalKeyPieces {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C₀ V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a)
    (J : ℕ) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount)
    (j : Fin (cover.count true J)) : Measure ((Level × Level) × Level) :=
  let P := cover.pieces true J j
  if h : P.key = key then
    if (h ▸ P.term.native.slot : Fin key.rankCount) = slot then reservedRawThermalJointVariationV4 P.term
    else 0
  else 0

private theorem thermalKeyPieces_sum_le {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {i : ℕ} {C₀ V a C : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a)
    (J : ℕ) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    (∑ j, thermalKeyPieces cover J key slot j) ≤
      ENNReal.ofReal (C * (432 * D.β^4)) • π.prod (freeMeasure D) := by
  obtain ⟨partition, hPartition⟩ := cover.partition true J key
  let μ := π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)
  let f := thermalMark (D := D) (key := key) slot
  let B := ENNReal.ofReal (C * (432 * D.β^4))
  have hf : Measurable f := measurable_thermalMark slot
  have hPieces : (∑ j, μ.restrict (partition.piece j)) = μ.restrict (cover.paired.occupied key) := by
    have hUnion := Measure.restrict_iUnion (μ := μ)
      (fun _ _ h => partition.disjoint_piece h) partition.measurable_piece
    rw [Measure.sum_fintype, partition.covers_set] at hUnion
    exact hUnion.symm
  calc
    _ ≤ ∑ j, B • (μ.restrict (partition.piece j)).map f := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only [thermalKeyPieces]
      split
      next h =>
        have hp := hPartition j
        change (if hkey : (cover.pieces true J j).key = key then
          partition.piece j = hkey ▸ (cover.pieces true J j).term.native.occupied
          else partition.piece j = ∅) at hp
        rw [dite_eq_left h] at hp
        split
        next hs =>
          subst key
          rw [hp]
          have hs' : (cover.pieces true J j).term.native.slot = slot := hs
          subst slot
          exact pieceVariation_le (cover.pieces true J j).term rowLaw hw
        next _ => exact Measure.zero_le _
      next _ => exact Measure.zero_le _
    _ = B • (μ.restrict (cover.paired.occupied key)).map f := by
      refine Measure.ext fun A hA => ?_
      have hAt := congrArg (fun m : Measure key.Labels => m (f ⁻¹' A)) hPieces
      simp only [Measure.finsetSum_apply] at hAt
      simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hf hA, ← Finset.mul_sum, hAt]
    _ ≤ B • π.prod (freeMeasure D) := by
      have hm := (Measure.map_mono (μ := μ.restrict (cover.paired.occupied key))
        (ν := μ) Measure.restrict_le_self hf).trans (thermalRankProduct_le D π key slot)
      intro A
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr

def reservedThermalShapeSlotCountV4 : ℕ :=
  ∑ key ∈ reservedCoherentShapeKeysV4, key.rankCount

private theorem thermalJointOccurrence_of_activeKeys {D : Trial} {π : Measure (Level × Level)}
    [IsFiniteMeasure π]
    {i : ℕ} {C₀ V a C : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a) (J : ℕ)
    (keys : Finset ReservedSourceKeyV2)
    (active : ∀ key (y : key.Labels), y ∈ cover.paired.occupied key → key ∈ keys)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    (∑ j, if (cover.pieces true J j).key.freshPart = .thermal then
      reservedRawThermalJointVariationV4 (cover.pieces true J j).term else 0) ≤
      ENNReal.ofReal (((∑ key ∈ keys, key.rankCount : ℕ) : ℝ) * (C * (432 * D.β^4))) •
        π.prod (freeMeasure D) := by
  let B := ENNReal.ofReal (C * (432 * D.β^4))
  have hCommute :
      (∑ j : Fin (cover.count true J), ∑ key ∈ keys, ∑ slot : Fin key.rankCount,
        thermalKeyPieces cover J key slot j) =
      ∑ key ∈ keys, ∑ slot : Fin key.rankCount, ∑ j, thermalKeyPieces cover J key slot j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun key _ => Finset.sum_comm
  calc
    _ ≤ ∑ j : Fin (cover.count true J), ∑ key ∈ keys, ∑ slot : Fin key.rankCount,
        thermalKeyPieces cover J key slot j := by
      apply Finset.sum_le_sum
      intro j _
      split
      next _ =>
        let P := cover.pieces true J j
        by_cases hk : P.key ∈ keys
        · let slot := P.term.native.slot
          have hm : thermalKeyPieces cover J P.key slot j =
              reservedRawThermalJointVariationV4 P.term := by simp [thermalKeyPieces, P, slot]
          rw [← hm]
          have hslot : thermalKeyPieces cover J P.key slot j ≤
              ∑ s : Fin P.key.rankCount, thermalKeyPieces cover J P.key s j :=
            Finset.single_le_sum (f := fun s : Fin P.key.rankCount => thermalKeyPieces cover J P.key s j)
              (fun _ _ => Measure.zero_le _) (Finset.mem_univ slot)
          have hkey : (∑ s : Fin P.key.rankCount, thermalKeyPieces cover J P.key s j) ≤
              ∑ k ∈ keys, ∑ s : Fin k.rankCount, thermalKeyPieces cover J k s j :=
            Finset.single_le_sum (f := fun k => ∑ s : Fin k.rankCount, thermalKeyPieces cover J k s j)
              (fun _ _ => Measure.zero_le _) hk
          exact hslot.trans hkey
        · have he : P.term.native.occupied = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact hk (active P.key y (P.term.occupied_subset hy))
          have hz : P.term.native.paying.law = 0 := by rw [pieceLaw, he, Measure.restrict_empty]
          change reservedRawThermalJointVariationV4 P.term ≤ _
          rw [reservedRawThermalJointVariationV4, SignedMeasure.totalVariation_eq_variation,
            Measure.variation_withDensityᵥ P.term.integrableCoefficient, hz]
          simpa using Measure.zero_le
            (∑ k ∈ keys, ∑ s : Fin k.rankCount, thermalKeyPieces cover J k s j)
      next _ => exact Measure.zero_le _
    _ = _ := hCommute
    _ ≤ ∑ key ∈ keys, ∑ _slot : Fin key.rankCount, B • π.prod (freeMeasure D) :=
      Finset.sum_le_sum fun key _ => Finset.sum_le_sum fun slot _ =>
        thermalKeyPieces_sum_le cover J key slot rowLaw hw
    _ = _ := by
      have hnat (n : ℕ) (μ : Measure ((Level × Level) × Level)) : (n : ℝ≥0∞) • μ = n • μ := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, add_smul, ih, one_smul, succ_nsmul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_smul, ← hnat, B]
      rw [← Finset.sum_smul, Nat.cast_sum]

theorem reservedRawThermalJointOccurrenceV4 {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {i : ℕ} {C₀ V a C : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a) (J : ℕ)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    (∑ j, if (cover.pieces true J j).key.freshPart = .thermal then
      reservedRawThermalJointVariationV4 (cover.pieces true J j).term else 0) ≤
      ENNReal.ofReal ((reservedThermalShapeSlotCountV4 : ℝ) * (C * (432 * D.β^4))) •
        π.prod (freeMeasure D) :=
  thermalJointOccurrence_of_activeKeys cover J reservedCoherentShapeKeysV4
    (fun _ _ h => reservedOccupiedKey_memV4 cover.paired h) rowLaw hw

end SKUpper
