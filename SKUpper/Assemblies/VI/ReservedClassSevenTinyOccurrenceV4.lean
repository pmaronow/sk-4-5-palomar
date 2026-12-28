module
public import SKUpper.Assemblies.VI.ReservedClassSevenThermalOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedClassSevenThermalOccurrenceV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical
namespace SKUpper

attribute [local irreducible] reservedCoherentShapeKeysV4 reservedThermalShapeSlotCountV4

private theorem tiny_pieceLawV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {raw : Bool} {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a raw paired key) :
    P.native.paying.law = (π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)).restrict
      P.native.occupied := by
  change (P.native.base.prod _).restrict _ = _
  rw [P.base_eq]

private theorem tiny_coefficient_leV4 {D : Trial} {π : Measure (Level × Level)} {a C : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {raw : Bool} {key : ReservedSourceKeyV2} (P : ReservedPairedNativePieceV3 D π a raw paired key)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    ∀ᵐ y ∂P.native.paying.law, |P.native.paying.coefficient y| ≤ C * (432 * D.β^4) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  rw [tiny_pieceLawV4]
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

theorem reservedTinyPayingRank_aeV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {raw : Bool} {i J : ℕ} {C V : ℝ} (P : ReservedCoverPieceV2 D π a paired raw i J C V)
    (tiny : P.route = .tiny) :
    ∀ᵐ y ∂P.term.native.paying.law, y.2 P.term.native.slot ∈ Ioc 0 (2/(D.N : ℝ)) := by
  by_cases hzero : P.term.native.paying.law = 0
  · simp [hzero]
  let slot := P.term.native.slot
  let v := bandValue D.s (P.bands slot)
  let f : P.key.Labels → Level := freeQuantile D ∘ fun y => y.2 slot
  have hsmall : v < (D.N : ℝ)⁻¹ := (P.tinyRoute hzero).1 tiny
  obtain ⟨hRank, hOpen, hBand⟩ := P.freeOccurrence slot
  have hf : Measurable f := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hRank
  have hBorel := reservedBandMeasurable D (P.bands slot)
  have hAt : ∀ᵐ q ∂P.term.native.paying.law.map f, q ∈ cdfBand D (P.bands slot) :=
    ae_mono hBand (Measure.ae_smul_measure (ae_restrict_mem hBorel) _)
  have hBand' := (ae_map_iff hf.aemeasurable hBorel).1 hAt
  filter_upwards [hOpen, hBand'] with y hy hq
  have lower := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s
    (show D.s ∈ Icc (0 : ℝ) 1 from ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩) hy
  change D.s + y.2 slot ≤ cdf D (f y) at lower
  have upper : cdf D (f y) < 2*v := by
    rcases hq.2.2 with h | ⟨h, h'⟩
    · exact h
    · exact h' ▸ h
  refine ⟨hy.1, le_of_lt ?_⟩
  simpa only [div_eq_mul_inv] using
    (show y.2 slot < 2*(D.N : ℝ)⁻¹ by
      linarith [D.floorRange.1, lower, upper, hsmall])

private def tinyRankSetV4 (D : Trial) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) : Set key.Labels :=
  {y | y.2 slot ∈ Ioc 0 (2/(D.N : ℝ))}

private theorem tinyRankProduct_leV4 (D : Trial) (π : Measure (Level × Level)) [IsFiniteMeasure π]
    (key : ReservedSourceKeyV2) (slot : Fin key.rankCount) :
    (π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)) (tinyRankSetV4 D key slot) ≤
      π univ * ENNReal.ofReal (2/(D.N : ℝ)) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  let ν := Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)
  let B := Ioc (0 : ℝ) (2/(D.N : ℝ))
  let eval : (Fin key.rankCount → ℝ) → ℝ := Function.eval slot
  have he : Measurable eval := measurable_pi_apply _
  have hSet : tinyRankSetV4 D key slot = (Set.univ : Set (Level × Level)) ×ˢ (eval ⁻¹' B) := by
    ext y
    simp [tinyRankSetV4, eval, B, Function.eval]
  rw [hSet]
  change (π.prod ν) ((Set.univ : Set (Level × Level)) ×ˢ (eval ⁻¹' B)) ≤ _
  rw [Measure.prod_prod, ← Measure.map_apply he measurableSet_Ioc]
  change π univ * ((Measure.pi fun _ : Fin key.rankCount => freeRanks D.s).map eval) B ≤ _
  rw [Measure.pi_map_eval, Measure.smul_apply, smul_eq_mul]
  gcongr
  have hprod : (∏ j ∈ Finset.univ.erase slot, freeRanks D.s univ) ≤ 1 := by
    simpa using Finset.prod_le_prod (s := Finset.univ.erase slot)
      (g := fun _ => (1 : ℝ≥0∞)) (fun _ _ => reservedRankMass_le_one D)
  refine (mul_le_of_le_one_left' hprod).trans ?_
  exact ((Measure.restrict_le_self (s := Ioo 0 (1-D.s))) B).trans_eq
    (by simp [B, Real.volume_Ioc])

private def tinyKeySlotMassV4 {D : Trial} {π : Measure (Level × Level)}
    {i : ℕ} {C₀ V a : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a)
    (raw : Bool) (J : ℕ) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount)
    (j : Fin (cover.count raw J)) : ℝ≥0∞ :=
  let P := cover.pieces raw J j
  if h : P.key = key then
    if (h ▸ P.term.native.slot : Fin key.rankCount) = slot ∧ P.route = .tiny then
      P.term.variation univ
    else 0
  else 0

private theorem tinyKeySlotMass_sum_leV4 {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {i : ℕ} {C₀ V a C : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a) (raw : Bool)
    (J : ℕ) (key : ReservedSourceKeyV2) (slot : Fin key.rankCount)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    (∑ j, tinyKeySlotMassV4 cover raw J key slot j) ≤
      ENNReal.ofReal (C * (432 * D.β^4)) * (π univ * ENNReal.ofReal (2/(D.N : ℝ))) := by
  obtain ⟨partition, hPartition⟩ := cover.partition raw J key
  let μ := π.prod (Measure.pi fun _ : Fin key.rankCount => freeRanks D.s)
  let S := tinyRankSetV4 D key slot
  let B := ENNReal.ofReal (C * (432 * D.β^4))
  have hPieces : (∑ j, μ.restrict (partition.piece j)) = μ.restrict (cover.paired.occupied key) := by
    have hUnion := Measure.restrict_iUnion (μ := μ)
      (fun _ _ h => partition.disjoint_piece h) partition.measurable_piece
    rw [Measure.sum_fintype, partition.covers_set] at hUnion
    exact hUnion.symm
  calc
    _ ≤ ∑ j, B * (μ.restrict (partition.piece j)) S := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only [tinyKeySlotMassV4]
      split
      next h =>
        have hp := hPartition j
        change (if hkey : (cover.pieces raw J j).key = key then
          partition.piece j = hkey ▸ (cover.pieces raw J j).term.native.occupied
          else partition.piece j = ∅) at hp
        rw [dite_eq_left h] at hp
        split
        next hs =>
          subst key
          rw [hp]
          obtain ⟨hs', hr⟩ := hs
          have hs'' : (cover.pieces raw J j).term.native.slot = slot := hs'
          subst slot
          let P := cover.pieces raw J j
          have hAE := reservedTinyPayingRank_aeV4 P hr
          have hMass := reservedVariation_le_smul_map (f := Prod.fst) measurable_fst
            P.term.integrableCoefficient (tiny_coefficient_leV4 P.term rowLaw hw)
          have hEq : P.term.native.paying.law S = P.term.native.paying.law univ := by
            have hAE' : ∀ᵐ y ∂P.term.native.paying.law, y ∈ S := hAE
            rw [← Measure.restrict_apply_univ, Measure.restrict_eq_self_of_ae_mem hAE']
          have hout := hMass univ
          change P.term.variation univ ≤ ENNReal.ofReal (C * (432 * D.β^4)) *
            (P.term.native.paying.law.map Prod.fst) univ at hout
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, ← hEq,
            tiny_pieceLawV4] at hout
          exact hout
        next _ => exact zero_le
      next _ => exact zero_le
    _ = B * (μ.restrict (cover.paired.occupied key)) S := by
      have hAt := congrArg (fun m : Measure key.Labels => m S) hPieces
      simp only [Measure.finsetSum_apply] at hAt
      rw [← Finset.mul_sum, hAt]
    _ ≤ _ := by
      gcongr
      exact (Measure.restrict_le_self (μ := μ) (s := cover.paired.occupied key) S).trans
        (tinyRankProduct_leV4 D π key slot)

theorem reservedTinyOccurrence_leV4 {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {i : ℕ} {C₀ V a C : ℝ} (cover : ReservedReceiverCoverV2 D π i C₀ V a) (raw : Bool) (J : ℕ)
    (rowLaw : ∀ {k : ℕ} (G : OriginalTree k), IsProbabilityMeasure
      (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree))
    (hw : ∀ᵐ z ∂π, |responseWeight D z| ≤ C) :
    (∑ j, if (cover.pieces raw J j).route = .tiny then (cover.pieces raw J j).term.variation univ else 0) ≤
      ENNReal.ofReal ((reservedThermalShapeSlotCountV4 : ℝ) * (C * (432 * D.β^4))) *
        (π univ * ENNReal.ofReal (2/(D.N : ℝ))) := by
  let keys := reservedCoherentShapeKeysV4
  let B := ENNReal.ofReal (C * (432 * D.β^4)) * (π univ * ENNReal.ofReal (2/(D.N : ℝ)))
  have hCommute :
      (∑ j : Fin (cover.count raw J), ∑ key ∈ keys, ∑ slot : Fin key.rankCount,
        tinyKeySlotMassV4 cover raw J key slot j) =
      ∑ key ∈ keys, ∑ slot : Fin key.rankCount, ∑ j, tinyKeySlotMassV4 cover raw J key slot j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun key _ => Finset.sum_comm
  calc
    _ ≤ ∑ j : Fin (cover.count raw J), ∑ key ∈ keys, ∑ slot : Fin key.rankCount,
        tinyKeySlotMassV4 cover raw J key slot j := by
      apply Finset.sum_le_sum
      intro j _
      let P := cover.pieces raw J j
      change (if P.route = .tiny then P.term.variation univ else 0) ≤ _
      split
      next ht =>
        by_cases hk : P.key ∈ keys
        · let slot := P.term.native.slot
          have hm : tinyKeySlotMassV4 cover raw J P.key slot j = P.term.variation univ := by
            simp [tinyKeySlotMassV4, P, slot, show (cover.pieces raw J j).route = .tiny from ht]
          rw [← hm]
          have hslot : tinyKeySlotMassV4 cover raw J P.key slot j ≤
              ∑ s : Fin P.key.rankCount, tinyKeySlotMassV4 cover raw J P.key s j :=
            Finset.single_le_sum (f := fun s : Fin P.key.rankCount => tinyKeySlotMassV4 cover raw J P.key s j)
              (fun _ _ => zero_le) (Finset.mem_univ slot)
          have hkey : (∑ s : Fin P.key.rankCount, tinyKeySlotMassV4 cover raw J P.key s j) ≤
              ∑ k ∈ keys, ∑ s : Fin k.rankCount, tinyKeySlotMassV4 cover raw J k s j :=
            Finset.single_le_sum (f := fun k => ∑ s : Fin k.rankCount, tinyKeySlotMassV4 cover raw J k s j)
              (fun _ _ => zero_le) hk
          exact hslot.trans hkey
        · have he : P.term.native.occupied = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact hk (reservedOccupiedKey_memV4 cover.paired (P.term.occupied_subset hy))
          have hz : P.term.native.paying.law = 0 := by rw [tiny_pieceLawV4, he, Measure.restrict_empty]
          dsimp only [ReservedPairedNativePieceV3.variation]
          rw [SignedMeasure.totalVariation_eq_variation,
            Measure.variation_withDensityᵥ P.term.integrableCoefficient, hz]
          simp
      next _ => exact zero_le
    _ = _ := hCommute
    _ ≤ ∑ key ∈ keys, ∑ _slot : Fin key.rankCount, B :=
      Finset.sum_le_sum fun key _ => Finset.sum_le_sum fun slot _ =>
        tinyKeySlotMass_sum_leV4 cover raw J key slot rowLaw hw
    _ = _ := by
      have hsum : (∑ key ∈ keys, key.rankCount) = reservedThermalShapeSlotCountV4 := by
        rw [reservedThermalShapeSlotCountV4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      dsimp only [B]
      rw [mul_assoc]

end SKUpper
