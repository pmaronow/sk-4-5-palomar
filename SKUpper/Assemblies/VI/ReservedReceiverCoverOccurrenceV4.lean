module
public import SKUpper.Definitions.Grafts
public import SKUpper.Marked.RankedRealization
public import SKUpper.Statements.II.ReceivingRuleV4
public import SKUpper.Statements.II.RankCoefficientExpansion
public import SKUpper.Statements.VI.ReservedCertificateInputsV3
import SKUpper.Marked.GenealogyCharges

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace SKUpper

private theorem reservedSourceDomainAndFloor {D : Trial} {K : Constants D.β}
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X) :
    (∃ tag, sourceTestDomain D K tag) ∧ (D.N : ℝ)⁻¹ ≤ D.s := by
  rcases test.2.2.2 with hard | middle
  · have hsection := hard.1
    have hHard : Standing K D.N ∧
        D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff) ∧ HardTrial D :=
      hsection.2.2
    obtain ⟨μ, hμ, _, _⟩ := hHard.2.2
    exact ⟨⟨.hard, hsection.1, hsection.2.1, hsection⟩,
      hμ.symm ▸ hHard.1.2.2.2.2.2.2.2.2.2.2.2⟩
  · have hsection := middle.1
    have hMiddle : Standing K D.N ∧
        D.ρ ∈ Icc (middleStart D.N K.cutoff) (stableStart D.N) ∧ MiddleTrial D :=
      hsection.2.2
    exact ⟨⟨.middle, hsection.1, hsection.2.1, hsection⟩,
      hMiddle.2.2.1.symm ▸ hMiddle.1.2.2.2.2.2.2.2.2.2.2.2⟩

public theorem reservedCoherentPairedExteriorV3
    (realize : SourceRealizationStatement) {D : Trial} {K : Constants D.β}
    {i : ℕ} {E : ExtractionInput} {precision B : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    (saved : ReservedExteriorOn D i X B) :
    ∃ exterior : Set (Level × Level), MeasurableSet exterior ∧
      (orderedTest X).restrict exterior = orderedTest X ∧
      (∀ z ∈ exterior, 0 < responseWeight D z ∧ responseWeight D z ≤ 2) ∧
      Nonempty (ReservedPairedAppendsV3 D exterior) := by
  obtain ⟨⟨tag, domain⟩, _⟩ := reservedSourceDomainAndFloor test
  obtain ⟨_, _, _, _, _, _, weightMeasurable, exteriorAE, _⟩ := saved
  let exterior : Set (Level × Level) := {z |
    z.2 < z.1 ∧ (z.1 : ℝ) ∈ Ioo 0 1 ∧ (z.2 : ℝ) ∈ Ioo 0 1 ∧
      0 < reservedExteriorWeight D z ∧ reservedExteriorWeight D z ≤ 2}
  have hz₁ : Measurable (fun z : Level × Level => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hz₂ : Measurable (fun z : Level × Level => (z.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hMeasurable : MeasurableSet exterior :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      ((hz₁ measurableSet_Ioo).inter ((hz₂ measurableSet_Ioo).inter
        ((measurableSet_lt measurable_const weightMeasurable).inter
          (measurableSet_le weightMeasurable measurable_const))))
  have hAE : ∀ᵐ z ∂orderedTest X, z ∈ exterior := by
    filter_upwards [exteriorAE] with z hz
    exact ⟨hz.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.2⟩
  have hOrder : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1 := by
    intro z hz
    exact ⟨hz.2.2.1.1, hz.1, hz.2.1.2⟩
  obtain ⟨choices, realized⟩ := Marked.chooseRealizedSource realize K tag domain
  exact ⟨exterior, hMeasurable, Measure.restrict_eq_self_of_ae_mem hAE,
    fun _ hz => hz.2.2.2, reservedPairedAppendsV3_of_realized D exterior hOrder choices realized⟩

public theorem reservedCoherentBandNotTinyV3 {D : Trial} {K : Constants D.β}
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X) (band : ℕ) :
    (D.N : ℝ)⁻¹ ≤ bandValue D.s band := by
  refine (reservedSourceDomainAndFloor test).2.trans ?_
  unfold bandValue
  calc
    D.s = 1 * D.s := (one_mul _).symm
    _ ≤ (2 : ℝ) ^ band * D.s :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) D.floorRange.1.le

private theorem reservedRankMass_le_one (D : Trial) : freeRanks D.s univ ≤ 1 := by
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [D.floorRange.1])

private theorem reservedRankFinite (D : Trial) : IsFiniteMeasure (freeRanks D.s) :=
  ⟨(reservedRankMass_le_one D).trans_lt ENNReal.one_lt_top⟩

private theorem reservedRankProductMass_le_one (D : Trial) (J : Type) [Fintype J] :
    (Measure.pi fun _ : J => freeRanks D.s) univ ≤ 1 := by
  let _ : IsFiniteMeasure (freeRanks D.s) :=
    reservedRankFinite D
  rw [Measure.pi_univ]
  simpa using Finset.prod_le_prod (s := (Finset.univ : Finset J))
    (g := fun _ => (1 : ℝ≥0∞)) (fun _ _ => reservedRankMass_le_one D)

private theorem reservedRankProductMapFst_le (D : Trial) (π : Measure (Level × Level))
    (J : Type) [Fintype J] :
    (π.prod (Measure.pi fun _ : J => freeRanks D.s)).map Prod.fst ≤ π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  rw [Measure.map_fst_prod]
  intro A
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left' (reservedRankProductMass_le_one D J)

private theorem reservedBandMeasurable (D : Trial) (band : ℕ) :
    MeasurableSet (cdfBand D band) := by
  have hCDF : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const hCDF).inter
      ((measurableSet_lt hCDF measurable_const).union
        ((MeasurableSet.const _).inter (measurableSet_eq_fun hCDF measurable_const))))

public theorem reservedCoherentRankOccurrenceV3 {D : Trial} {π : Measure (Level × Level)}
    [IsFiniteMeasure π] {n : ℕ} {S : Set (Marked.CreationLabels (Level × Level) n)}
    (hS : MeasurableSet S) (j : Fin n) (band : ℕ) (C : ℝ)
    (hMass : π univ ≤ ENNReal.ofReal C)
    (hBand : ∀ y ∈ S, freeQuantile D (y.2 j) ∈ cdfBand D band) :
    FreeOccurrenceBound D band C (Marked.creationMeasure π D.s n S) (fun y => y.2 j) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  let ν := Measure.pi (fun _ : Fin n => freeRanks D.s)
  let μ := π.prod ν
  let rank : Marked.CreationLabels (Level × Level) n → ℝ := Function.eval j ∘ Prod.snd
  let mass := π univ * ∏ l ∈ Finset.univ.erase j, freeRanks D.s univ
  have hr : Measurable rank := (measurable_pi_apply j).comp measurable_snd
  have hR : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hRankMap : μ.map rank = mass • freeRanks D.s := by
    unfold μ rank ν mass
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      Measure.map_smul _ (measurable_pi_apply j).aemeasurable, Measure.pi_map_eval, smul_smul]
  have hOpen : ∀ᵐ w ∂μ.map rank, w ∈ Ioo 0 (1 - D.s) := by
    rw [hRankMap]
    have hRanks : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1 - D.s) :=
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo
    exact Measure.ae_smul_measure hRanks mass
  have hMass' : mass ≤ ENNReal.ofReal C := by
    refine (mul_le_of_le_one_right' ?_).trans hMass
    simpa using Finset.prod_le_prod (s := Finset.univ.erase j)
      (g := fun _ => (1 : ℝ≥0∞)) (fun _ _ => reservedRankMass_le_one D)
  have hQuantileMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hMap : (μ.restrict S).map (freeQuantile D ∘ rank) ≤
      ENNReal.ofReal C • freeMeasure D := by
    refine (Measure.map_mono Measure.restrict_le_self (hR.comp hr)).trans ?_
    rw [← Measure.map_map hR hr, hRankMap, Measure.map_smul _ hR.aemeasurable, hQuantileMap]
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
  have hBandAE : ∀ᵐ q ∂(μ.restrict S).map (freeQuantile D ∘ rank), q ∈ cdfBand D band :=
    (ae_map_iff (hR.comp hr).aemeasurable (reservedBandMeasurable D band)).2
      ((ae_restrict_mem hS).mono hBand)
  refine ⟨hr, ae_mono Measure.restrict_le_self
    ((ae_map_iff hr.aemeasurable measurableSet_Ioo).1 hOpen), ?_⟩
  calc
    _ = ((μ.restrict S).map (freeQuantile D ∘ rank)).restrict (cdfBand D band) :=
      (Measure.restrict_eq_self_of_ae_mem hBandAE).symm
    _ ≤ (ENNReal.ofReal C • freeMeasure D).restrict (cdfBand D band) :=
      Measure.restrict_mono_measure hMap _
    _ = _ := Measure.restrict_smul _ _ _

private theorem reservedVariation_le_smul_map {Y Z : Type} [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure Y} {c : Y → ℝ} {T : ℝ} {f : Y → Z}
    (hf : Measurable f) (hc : Integrable c μ) (hb : ∀ᵐ y ∂μ, |c y| ≤ T) :
    (SignedMeasure.totalVariation (μ.withDensityᵥ c)).map f ≤
      ENNReal.ofReal T • μ.map f := by
  rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hc,
    ← Measure.map_smul _ hf.aemeasurable]
  apply Measure.map_mono _ hf
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [hb] with y hy
  simpa only [← ofReal_norm, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hy

private theorem reservedPieceBaseBound {D : Trial} {π : Measure (Level × Level)}
    {payBand K : ℕ} {C V a T : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior}
    (piece : ReservedCoverPieceV2 D π a paired rawError payBand K C V)
    (bound : ∀ y ∈ piece.term.native.occupied, |piece.term.native.paying.coefficient y| ≤ T)
    (key : ReservedSourceKeyV2) (hkey : piece.key = key) (S : Set key.Labels)
    (hS : S = hkey ▸ piece.term.native.occupied) :
    piece.term.variation ≤
      ENNReal.ofReal T • ((π.prod (Measure.pi fun _ : Fin key.rankCount =>
        freeRanks D.s)).restrict S).map Prod.fst := by
  subst key
  subst S
  have hLaw : piece.term.native.paying.law =
      (π.prod (Measure.pi fun _ : Fin piece.key.rankCount => freeRanks D.s)).restrict
        piece.term.native.occupied := by
    change (piece.term.native.base.prod _).restrict _ = _
    rw [piece.term.base_eq]
  rw [← hLaw]
  apply reservedVariation_le_smul_map measurable_fst piece.term.integrableCoefficient
  rw [hLaw]
  exact (ae_restrict_mem piece.term.native.occupiedMeasurable).mono (fun y hy => bound y hy)

public theorem reservedCoherentKeyBaseV3 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a T : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (rawError : Bool) (K : ℕ) (key : ReservedSourceKeyV2)
    (bound : ∀ j, (cover.pieces rawError K j).key = key →
      ∀ y ∈ (cover.pieces rawError K j).term.native.occupied,
        |(cover.pieces rawError K j).term.native.paying.coefficient y| ≤ T) :
    (∑ j, if (cover.pieces rawError K j).key = key then
      (cover.pieces rawError K j).term.variation else 0) ≤ ENNReal.ofReal T • π := by
  classical
  obtain ⟨partition, hPartition⟩ := cover.partition rawError K key
  let ν := Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)
  let μ := π.prod ν
  have hPieces :
      (∑ j, μ.restrict (partition.piece j)) = μ.restrict (cover.paired.occupied key) := by
    have hUnion := Measure.restrict_iUnion (μ := μ)
      (fun _ _ h => partition.disjoint_piece h) partition.measurable_piece
    rw [Measure.sum_fintype, partition.covers_set] at hUnion
    exact hUnion.symm
  have hMap : μ.map Prod.fst ≤ π := reservedRankProductMapFst_le D π _
  calc
    _ ≤ ∑ j, ENNReal.ofReal T • (μ.restrict (partition.piece j)).map Prod.fst := by
      apply Finset.sum_le_sum
      intro j _
      split
      next h =>
        have hPiece := hPartition j
        change (if hkey : (cover.pieces rawError K j).key = key then
          partition.piece j = hkey ▸ (cover.pieces rawError K j).term.native.occupied
          else partition.piece j = ∅) at hPiece
        rw [dite_eq_left h] at hPiece
        exact reservedPieceBaseBound (cover.pieces rawError K j) (bound j h)
          key h (partition.piece j) hPiece
      next _ => exact Measure.zero_le _
    _ = ENNReal.ofReal T • (μ.restrict (cover.paired.occupied key)).map Prod.fst := by
      refine Measure.ext fun A hA => ?_
      have hAt := congrArg (fun m : Measure key.Labels => m (Prod.fst ⁻¹' A)) hPieces
      simp only [Measure.finsetSum_apply] at hAt
      simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply measurable_fst hA, ← Finset.mul_sum, hAt]
    _ ≤ ENNReal.ofReal T • π := by
      have hle := (Measure.map_mono (μ := μ.restrict (cover.paired.occupied key))
        Measure.restrict_le_self measurable_fst).trans hMap
      intro A
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr

public theorem reservedCoherentBaseV3 {D : Trial} {π : Measure (Level × Level)}
    {payBand : ℕ} {C V a T : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (rawError : Bool) (K : ℕ) (keys : Finset ReservedSourceKeyV2)
    (hkeys : ∀ j, (cover.pieces rawError K j).key ∈ keys)
    (bound : ∀ j, ∀ y ∈ (cover.pieces rawError K j).term.native.occupied,
      |(cover.pieces rawError K j).term.native.paying.coefficient y| ≤ T) :
    (∑ j, (cover.pieces rawError K j).term.variation) ≤
      ENNReal.ofReal ((keys.card : ℝ) * T) • π := by
  classical
  calc
    _ = ∑ key ∈ keys, ∑ j, if (cover.pieces rawError K j).key = key then
        (cover.pieces rawError K j).term.variation else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [hkeys j]
    _ ≤ ∑ _key ∈ keys, ENNReal.ofReal T • π :=
      Finset.sum_le_sum fun key _ =>
        reservedCoherentKeyBaseV3 cover rawError K key (fun j _ => bound j)
    _ = _ := by
      refine Measure.ext fun A _ => ?_
      simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ keys.card), mul_assoc]

public theorem reservedPairedPhaseAgreementV3_of_values
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} (paired : ReservedPairedAppendsV3 D exterior)
    (hMeasurable : MeasurableSet exterior) (hLaw : π.restrict exterior = π)
    (hValues : ∀ z : exterior,
      withProtectedAppends D z.val.2 z.val.2
        (fun A => reservedReplacementWith D z.val.2 a A rawError) -
      withProtectedAppends D z.val.1 z.val.2
        (fun A => reservedReplacementWith D z.val.2 a A rawError) =
      reservedReplacementWith D z.val.2 a (paired.appends true z) rawError -
      reservedReplacementWith D z.val.2 a (paired.appends false z) rawError) :
    ReservedPairedPhaseAgreementV3 π a rawError paired := by
  have hAE := ae_restrict_mem (μ := π) hMeasurable
  rw [hLaw] at hAE
  filter_upwards [hAE] with z hz
  simp only [reservedReplacementPhaseV2, reservedPairedReplacementPhaseV3, hz, dite_true,
    Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul, ← sub_eq_add_neg,
    ← mul_sub]
  exact congrArg (fun x => responseWeight D z * x) (hValues ⟨z, hz⟩)

private theorem reservedFixedMaskVariation_le {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (term : ReservedPairedNativePieceV3 D π a rawError paired key) (n : ℕ)
    (mask : ℕ → Set key.Labels) (hMeasurable : ∀ b, MeasurableSet (mask b))
    (hDisjoint : ∀ b c, b ≠ c → Disjoint (mask b) (mask c)) :
    (∑ b ∈ Finset.range n, reservedPieceVariationV2 term (mask b)) ≤ term.variation := by
  let ν := SignedMeasure.totalVariation
    (term.native.paying.law.withDensityᵥ term.native.paying.coefficient)
  have hMask b : reservedPieceVariationV2 term (mask b) = (ν.restrict (mask b)).map Prod.fst := by
    unfold reservedPieceVariationV2 ν
    simp only [SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ term.integrableCoefficient,
      Measure.variation_withDensityᵥ term.integrableCoefficient.restrict, restrict_withDensity
        (hMeasurable b)]
  have hUnion :
      ν.restrict (⋃ b : Fin n, mask b) = ∑ b : Fin n, ν.restrict (mask b) := by
    rw [Measure.restrict_iUnion, Measure.sum_fintype]
    · intro b c hbc
      exact hDisjoint b c (fun h => hbc (Fin.ext h))
    · intro b
      exact hMeasurable b
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hMask]
  calc
    _ = (ν.restrict (⋃ b : Fin n, mask b)).map Prod.fst := by
      rw [hUnion]
      refine Measure.ext fun A hA => ?_
      simp only [Measure.finsetSum_apply, Measure.map_apply measurable_fst hA]
    _ ≤ _ := Measure.map_mono Measure.restrict_le_self measurable_fst

public theorem reservedCoherentFixedChargesV3
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {rawError fixedExterior : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {K : ℕ} {C V : ℝ}
    {term : ReservedPairedNativePieceV3 D π a rawError paired key}
    {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (fixed : ReservedFixedV2 term fixedExterior K C V selected parent)
    (depth : Option ℕ) (j : ℕ) :
    selected depth j ≤ term.variation ∧ parent depth j ≤ term.variation := by
  obtain ⟨_, _, count, mask, hMeasurable, hDisjoint, hSelected, hParent, _⟩ := fixed
  rw [hSelected, hParent]
  by_cases h : depth.isNone
  · simp only [h, ite_true, le_refl, and_true]
    exact reservedFixedMaskVariation_le term (count j) (mask j)
      (fun b => (hMeasurable j b).1) (hDisjoint j)
  · simp only [ite_eq_right h, Measure.zero_le, and_self]

private theorem reservedSavedCoordinate {D : Trial} {K : Constants D.β}
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X) :
    StrictMono (varianceMap D) ∧ Function.Surjective (varianceMap D) := by
  rcases test.2.2.2 with hard | middle
  · obtain ⟨_, _, _, band, _, _, _⟩ := hard.2
    exact ⟨band.coordinate, band.coordinateOnto⟩
  · obtain ⟨_, band, _⟩ := middle.2
    exact ⟨band.coordinate, band.coordinateOnto⟩

private theorem reservedIncidentVarianceBounds (D : Trial) :
    0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β ^ 2 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hNpos : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hr : 0 ≤ 1 - D.ρ := sub_nonneg.mpr D.timeRange.2
  have hratio : 0 ≤ ((D.N : ℝ) - 1) / D.N :=
    div_nonneg (sub_nonneg.mpr hN) hNpos.le
  have hratio' : ((D.N : ℝ) - 1) / D.N ≤ 1 :=
    (div_le_one hNpos).mpr (by linarith)
  rw [incidentVariance, oldTime, mul_div_assoc]
  exact ⟨mul_nonneg (mul_nonneg (sq_nonneg _) hr) hratio,
    (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hr) hratio').trans
      (mul_le_of_le_one_right (sq_nonneg _) (by linarith [D.timeRange.1]))⟩

private theorem reservedScalarProbability (normalize : RowKernelStatement)
    {D : Trial} {K : Constants D.β}
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X) {k : ℕ} (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) := by
  obtain ⟨hMono, hSurj⟩ := reservedSavedCoordinate test
  have hzero : varianceMap D 0 = 0 := by
    obtain ⟨q, hq⟩ := hSurj 0
    exact le_antisymm ((hMono.monotone q.property.1).trans_eq hq) (varianceMap D 0).property.1
  have hone : varianceMap D 1 = 1 := by
    obtain ⟨q, hq⟩ := hSurj 1
    refine le_antisymm (varianceMap D 1).property.2 ?_
    calc
      (1 : Level) = varianceMap D q := hq.symm
      _ ≤ varianceMap D 1 := hMono.monotone q.property.2
  have hFloor : imageProfile D ∈ QuantitativePaper.scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ (imageProfile D : Measure Level) {QuantitativePaper.zeroOverlap}
    rw [imageProfile, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hMono.monotone.measurable (measurableSet_singleton _)]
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
  exact (normalize 1 _ hAdmissible).2.2.2.2.2.2.2
    G.depth (varianceMap D ∘ G.level) G.tree
    (by simp [G.schedule.2.1, hone]) (hMono.monotone.comp_antitone G.schedule.1)
    (by simp [G.schedule.2.2, hzero])

private theorem reservedScalarMoment_le_one {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3))
    (hLaw : IsProbabilityMeasure (rawLaw (responseScalarRow D)
      (varianceMap D ∘ X.history.original.level) X.history.original.tree)) :
    |scalarPairMoment D X left right B| ≤ 1 := by
  let G := X.history.original
  let P := rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
  let _ : IsProbabilityMeasure P := hLaw
  let f : QuantitativePaper.Couplings 1 ×
      FourPapersCommon.FiniteTerminalGenealogy.Records (QuantitativePaper.VectorBrownianSample 1)
        (QuantitativePaper.Configuration 1) G.tree → ℝ :=
    fun z => ∏ b ∈ B, let ab := X.pair left right b
      let ε := fun i => spinAt (G.labels i) z.2
      Paper.spinSign (ε ab.1 0) * Paper.spinSign (ε ab.2 0)
  have hf : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    simp [f, Real.norm_eq_abs, Paper.abs_spinSign]
  change |∫ z, f z ∂P| ≤ 1
  rw [← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P) (f := f) (.of_forall hf))

private theorem reservedScalarCumulant_le_six {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k)
    (hLaw : IsProbabilityMeasure (rawLaw (responseScalarRow D)
      (varianceMap D ∘ X.history.original.level) X.history.original.tree)) :
    |scalarSourceCumulant D X left right| ≤ 6 := by
  let m := scalarPairMoment D X left right
  have hm (B : Finset (Fin 3)) : |m B| ≤ 1 :=
    reservedScalarMoment_le_one X left right B hLaw
  let a := m {0, 1, 2}
  let b := m {0} * m {1, 2}
  let c := m {1} * m {0, 2}
  let d := m {2} * m {0, 1}
  let e := 2 * m {0} * m {1} * m {2}
  change |a - b - c - d + e| ≤ 6
  have hProd (B C : Finset (Fin 3)) : |m B * m C| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm C)).trans (hm B)
  have he : |e| ≤ 2 := by
    simp only [e, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ) * 1 * 1 * 1 := by gcongr <;> apply hm
      _ = 2 := by norm_num
  have h₁ := abs_add_le (a - b - c - d) e
  have h₂ : |a - b - c - d| ≤ |a - b - c| + |d| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a - b - c) (-d)
  have h₃ : |a - b - c| ≤ |a - b| + |c| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (a - b) (-c)
  have h₄ : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have ha : |a| ≤ 1 := hm {0, 1, 2}
  have hb : |b| ≤ 1 := hProd {0} {1, 2}
  have hc : |c| ≤ 1 := hProd {1} {0, 2}
  have hd : |d| ≤ 1 := hProd {2} {0, 1}
  linarith only [ha, hb, hc, hd, he, h₁, h₂, h₃, h₄]

private theorem reservedArity_le {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) :
    A.arity ≤ k + 2 := by
  let draw : Fin k ⊕ Fin 2 → Fin A.arity :=
    Sum.elim A.keep.spin (fun j => if j = 0 then A.first else A.second)
  have hDraw : Function.Surjective draw := by
    intro i
    rcases A.exhaustive i with ⟨j, rfl⟩ | rfl | rfl
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr 0, by simp [draw]⟩
    · exact ⟨.inr 1, by simp [draw]⟩
  simpa using Fintype.card_le_of_surjective draw hDraw

private theorem reservedOutgoingMass {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    0 ≤ (outgoingCount T i : ℝ) - 1 ∧ (outgoingCount T i : ℝ) - 1 ≤ k := by
  classical
  have hNonneg j : 0 ≤ (outgoingCount T j : ℝ) - 1 := by
    have hj : 1 ≤ outgoingCount T j := outgoingCount_pos T j
    exact sub_nonneg.mpr (by exact_mod_cast hj)
  have hExcept : (∑ j : Fin (v + 1), if j = 0 then (0 : ℝ) else 1) = v := by
    have hFilter := Finset.sum_filter (s := (Finset.univ : Finset (Fin (v + 1))))
      (p := fun j => j ≠ 0) (f := fun _ => (1 : ℝ))
    simp only [Finset.filter_ne', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_one_sub_one, nsmul_eq_mul, mul_one] at hFilter
    rw [hFilter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = 0 <;> simp [h]
  have hSum : (∑ j, ((outgoingCount T j : ℝ) - 1)) = (k : ℝ) - 1 := by
    have hCount := sum_outgoingCount_weight T (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hCount
    rw [hExcept] at hCount
    rw [Finset.sum_sub_distrib, hCount]
    simp [Nat.cast_add]
  refine ⟨hNonneg i, ?_⟩
  have hi := Finset.single_le_sum (f := fun j => (outgoingCount T j : ℝ) - 1)
    (fun j _ => hNonneg j) (Finset.mem_univ i)
  rw [hSum] at hi
  linarith

private theorem reservedMoveWeightBound (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (u : WithinMove v k) {L : ℝ} (hL : 2 ≤ L) (hk : (k : ℝ) ≤ L) :
    |u.coefficient D T| ≤ L ^ 2 := by
  have hCDF (q : Level) : |cdf D q| ≤ 1 := by
    unfold cdf
    rw [abs_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact Paper.parisiCDF_le_one _ _
  have hAddr (b : AddressChoice v) : |addressCoefficient D T b| ≤ L := by
    unfold addressCoefficient
    split
    · cases b with
      | inl i =>
        rw [abs_mul, abs_of_nonneg (reservedOutgoingMass T i).1]
        exact (mul_le_of_le_one_right (reservedOutgoingMass T i).1
          (hCDF _)).trans ((reservedOutgoingMass T i).2.trans hk)
      | inr pair => simp; linarith
    · simp; linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  cases u with
  | oldPair i j hj =>
    simp only [WithinMove.coefficient, abs_one]
    linarith
  | oldFresh i b =>
    simp only [WithinMove.coefficient, abs_mul, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2 * L := mul_le_mul_of_nonneg_left (hAddr b) (by norm_num)
      _ ≤ _ := by nlinarith
  | separate b c =>
    rw [WithinMove.coefficient, abs_mul, pow_two]
    exact mul_le_mul (hAddr b) (hAddr c) (abs_nonneg _) (by linarith)
  | same b =>
    rw [WithinMove.coefficient, abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hCDF _)).trans (hAddr b)).trans hLL
  | branch b w =>
    simp only [WithinMove.coefficient]
    split
    · exact (hAddr b).trans hLL
    · rw [abs_zero]
      exact sq_nonneg _

private theorem reservedSourceWeightBound {D : Trial} (M : Marked.SourceMoves D 4) :
    |M.coefficient| ≤ 576 := by
  have hArity : (M.first.arity : ℝ) ≤ 6 := by exact_mod_cast reservedArity_le M.first
  rw [Marked.SourceMoves.coefficient, abs_mul]
  calc
    _ ≤ (4 : ℝ) ^ 2 * 6 ^ 2 := mul_le_mul
      (reservedMoveWeightBound D M.base.skeleton M.firstMove (by norm_num) (by norm_num))
      (reservedMoveWeightBound D M.first.after.skeleton M.secondMove (by norm_num) hArity)
      (abs_nonneg _) (by norm_num)
    _ = 576 := by norm_num

private theorem reservedPrefactorBound (D : Trial) :
    0 ≤ sourcePrefactor D true ∧ sourcePrefactor D true ≤ D.β ^ 4 / 8 := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hNpos : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hRatio : 0 ≤ ((D.N : ℝ) - 1) / D.N :=
    div_nonneg (sub_nonneg.mpr hN) hNpos.le
  have hRatio' : ((D.N : ℝ) - 1) / D.N ≤ 1 :=
    (div_le_one hNpos).mpr (by linarith)
  simp only [sourcePrefactor, ite_true]
  refine ⟨mul_nonneg (by positivity) hRatio, ?_⟩
  calc
    _ ≤ incidentVariance D ^ 2 / 8 := mul_le_of_le_one_right (by positivity) hRatio'
    _ ≤ (D.β ^ 2) ^ 2 / 8 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (reservedIncidentVarianceBounds D).1
        (reservedIncidentVarianceBounds D).2 2) (by norm_num)
    _ = _ := by ring

public theorem reservedCoherentCoefficientBoundV3 (normalize : RowKernelStatement)
    {D : Trial} {K : Constants D.β} {i : ℕ} {E : ExtractionInput} {precision : ℝ}
    {X : IndexedTest} (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} {a : ℝ} {rawError : Bool}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (term : ReservedPairedNativePieceV3 D π a rawError paired key)
    (weight : ∀ z ∈ exterior, |responseWeight D z| ≤ 2) :
    ∀ y ∈ term.native.occupied, |term.native.paying.coefficient y| ≤ 864 * D.β ^ 4 := by
  intro y hy
  let M := term.native.source y
  have hLaw := reservedScalarProbability normalize test M.reservedSummand.history.original
  have hCumulant := reservedScalarCumulant_le_six M.reservedSummand 0 1 hLaw
  have hExterior : y.1 ∈ exterior := (term.occupied_subset hy).1
  change |term.native.outside y * M.coefficient| ≤ _
  rw [term.outside_eq y hy, ReservedSourceKeyV2.outside]
  simp only [abs_mul, abs_of_nonneg (reservedPrefactorBound D).1]
  have hSign : |(if key.tied then (1 : ℝ) else -1)| = 1 := by cases key.tied <;> norm_num
  rw [hSign, one_mul]
  calc
    _ ≤ 2 * (D.β ^ 4 / 8) * 6 * 576 := by
      gcongr <;> first
        | exact weight _ hExterior
        | exact (reservedPrefactorBound D).1
        | exact (reservedPrefactorBound D).2
        | exact hCumulant
        | exact reservedSourceWeightBound M
    _ = _ := by ring

private theorem reservedChartChargesFromSelectors {D : Trial} {I : Type} [MeasurableSpace I]
    (A : TwoAppendChart D I 4) (grid : ChronologyChoice I) (payBand rankBand : ℕ)
    {π : Measure (Level × Level)} {basePrice C V : ℝ} {order : ReceivingOrder} {tied : Bool}
    (h : Marked.EvaluatedSelectorsV2 D payBand rankBand A.base A.original π basePrice C V
      A.coefficient order grid tied) (depth : Option ℕ) (j : ℕ) :
    reservedActualVariation A grid rankBand order depth j ≤ ENNReal.ofReal C • π ∧
    reservedActualVariation A grid rankBand .unprojected depth j ≤ ENNReal.ofReal C • π := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  obtain ⟨_, _, hCharges, hReverse⟩ := h depth j
  constructor
  · unfold reservedActualVariation
    by_cases he : order = .reverse
    · rw [ite_eq_left he]
      exact hReverse he
    · rw [ite_eq_right he]
      exact (hCharges _ (List.mem_cons_self)).1
  · exact (hCharges _ (List.mem_cons_of_mem _ List.mem_cons_self)).1

public theorem reservedCoherentForwardChargesV3 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {E : Type} [MeasurableSpace E]
    {term : ReservedPairedNativePieceV3 D π a false paired key}
    {plan : Marked.RepresentativePlan E} {payBand rankBand K : ℕ} {C V : ℝ}
    {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (h : ReservedForwardV2 term plan payBand rankBand K C V selected parent)
    (depth : Option ℕ) (j : ℕ) :
    selected depth j ≤ ENNReal.ofReal C • π ∧ parent depth j ≤ ENNReal.ofReal C • π := by
  obtain ⟨_, _, _, _, _, A, _, _, _, _, _, _, _, _, _, grid, _, _, _, _, _, _,
    _, _, receipt, _, _, _, hs, hp⟩ := h
  rw [hs, hp]
  exact reservedChartChargesFromSelectors A grid payBand rankBand receipt.selectors depth j

public theorem reservedCoherentReverseChargesV3 {D : Trial} {π : Measure (Level × Level)}
    {a : ℝ} {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {E : Type} [MeasurableSpace E]
    {term : ReservedPairedNativePieceV3 D π a false paired key}
    {plan : Marked.RepresentativePlan E} {payBand rankBand K : ℕ} {C V : ℝ}
    {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (h : ReservedReverseV2 term plan payBand rankBand K C V selected parent)
    (depth : Option ℕ) (j : ℕ) :
    selected depth j ≤ ENNReal.ofReal C • π ∧ parent depth j ≤ ENNReal.ofReal C • π := by
  obtain ⟨_, _, _, _, _, A, _, _, _, _, _, _, _, _, _, grid, _, _, _, _, _, _,
    _, _, _, receipt, _, _, _, hs, hp⟩ := h
  rw [hs, hp]
  have hCharges := reservedChartChargesFromSelectors A grid payBand rankBand
    receipt.selectors depth j
  refine ⟨hCharges.1, ?_⟩
  have hFlat (l : List ℕ) :
      l.flatMap (fun h => [rankContrast D.s A.coefficient depth h]) =
        l.map (fun h => rankContrast D.s A.coefficient depth h) := by
    induction l with
    | nil => rfl
    | cons head tail ih => simp [ih]
  simpa [reservedActualVariation, selectorSections, reservedReverseParentVariation,
    hFlat, Function.comp_def] using hCharges.2

private theorem reservedSignedVariation_le_density {I : Type} [MeasurableSpace I]
    (μ : Measure I) (g : I → ℝ) :
    SignedMeasure.totalVariation (μ.withDensityᵥ g) ≤
      μ.withDensity (fun i => ENNReal.ofReal |g i|) := by
  by_cases hg : Integrable g μ
  · rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ hg]
    simp only [← ofReal_norm, Real.norm_eq_abs, le_refl]
  · rw [Measure.withDensityᵥ, dite_eq_right hg, SignedMeasure.totalVariation_zero]
    exact Measure.zero_le _

private theorem reservedUnprojectedChargeBound
    (selectors : ReceivingRuleExteriorSelectorV2Statement)
    {D : Trial} {I : Type} [MeasurableSpace I]
    (μ : Measure I) [IsFiniteMeasure μ] (original : I → Level × Level)
    {π : Measure (Level × Level)} (hOriginal : Measurable original)
    (hMap : μ.map original ≤ π) {S : Set (I × ℝ)} {k : I → ℝ → ℝ} {V : ℝ}
    (hRank : RankCoefficientOn D S k V) (depth : Option ℕ) :
    exteriorOccurrences original ((rankCells depth).map (fun h =>
      μ.withDensityᵥ (rankContrast D.s k depth h))) ≤ ENNReal.ofReal V • π := by
  let grid : ChronologyChoice I :=
    { last := fun _ _ => 0
      level := fun _ _ _ => 0
      levelMono := fun _ _ _ _ _ => le_rfl
      approx := fun _ _ _ => 0
      approxValid := fun _ _ _ => le_rfl
      exteriorDeparture := fun _ => 0
      rankDeparture := fun _ => 0 }
  have hMasks : ∀ h ∈ rankCells depth, ∀ b < grid.prefixLengthsV2.count depth h 0,
      MeasurableSet {i | grid.prefixLengthsV2.exterior depth h 0 i = some b} ∧
      MeasurableSet {w | grid.prefixLengthsV2.rank depth h 0 w = some b} := by
    intro h _ b _
    change MeasurableSet {i : I | chronologicalBlock 1 0 = some b} ∧
      MeasurableSet {w : ℝ | chronologicalBlock 1 0 = some b}
    exact ⟨MeasurableSet.const _, MeasurableSet.const _⟩
  have hMeasureBound := (selectors D 0 I μ μ 1 V (by norm_num) (by simp)
    S k hRank grid depth 0 hMasks).1
  simp only [one_mul] at hMeasureBound
  let coeff := fun h => rankContrast D.s k depth h
  let density := fun h => μ.withDensity (fun i => ENNReal.ofReal |coeff h i|)
  have hSum (cells : List ℕ) :
      exteriorOccurrences original (cells.map (fun h => μ.withDensityᵥ (coeff h))) ≤
        ((cells.map density).sum).map original := by
    induction cells with
    | nil => simp [exteriorOccurrences]
    | cons h cells ih =>
      simp only [exteriorOccurrences, List.map_cons, List.sum_cons, Measure.map_add _ _ hOriginal]
      exact add_le_add (Measure.map_mono (reservedSignedVariation_le_density μ (coeff h))
        hOriginal) ih
  refine (hSum (rankCells depth)).trans ?_
  have hBound := Measure.map_mono hMeasureBound hOriginal
  rw [Measure.map_smul _ hOriginal.aemeasurable] at hBound
  refine hBound.trans fun A => ?_
  simpa only [Measure.smul_apply, smul_eq_mul] using
    mul_le_mul_of_nonneg_left (hMap A) (show 0 ≤ ENNReal.ofReal V from bot_le)

public theorem reservedCoherentUnprojectedChargesV3
    (selectors : ReceivingRuleExteriorSelectorV2Statement)
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    {term : ReservedPairedNativePieceV3 D π a rawError paired key} {V : ℝ}
    {selected parent : Option ℕ → ℕ → Measure (Level × Level)}
    (h : ReservedUnprojectedPrefixV2 term V selected parent) (depth : Option ℕ) (j : ℕ) :
    selected depth j ≤ ENNReal.ofReal V • π ∧ parent depth j ≤ ENNReal.ofReal V • π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  obtain ⟨hRank, hCharges⟩ := h
  obtain ⟨hs, hp⟩ := hCharges depth j
  rw [hs, hp]
  have hBound := reservedUnprojectedChargeBound selectors _ Prod.fst measurable_fst
    (reservedRankProductMapFst_le D π _) hRank depth
  exact ⟨hBound, hBound⟩

private theorem reservedCoherentPieceCharges
    (selectors : ReceivingRuleExteriorSelectorV2Statement)
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {a : ℝ} {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {payBand K : ℕ} {C V T Q : ℝ}
    (piece : ReservedCoverPieceV2 D π a paired rawError payBand K C V)
    (hC : C ≤ Q) (hV : V ≤ Q) (hT : T ≤ Q)
    (hCoef : ∀ y ∈ piece.term.native.occupied, |piece.term.native.paying.coefficient y| ≤ T)
    (depth : Option ℕ) (j : ℕ) :
    piece.selected depth j ≤ ENNReal.ofReal Q • π ∧
      piece.parent depth j ≤ ENNReal.ofReal Q • π := by
  have hBound : piece.term.variation ≤ ENNReal.ofReal Q • π := by
    have hPiece := reservedPieceBaseBound piece hCoef piece.key rfl piece.term.native.occupied rfl
    refine hPiece.trans ?_
    have hProjection := (Measure.map_mono
      (Measure.restrict_le_self (s := piece.term.native.occupied)) measurable_fst).trans
      (reservedRankProductMapFst_le D π (Fin piece.key.rankCount))
    intro A
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul (ENNReal.ofReal_le_ofReal hT) (hProjection A) (by positivity) (by positivity)
  have hUnconditional
      (h : ∀ depth j, piece.selected depth j = piece.term.variation ∧
        piece.parent depth j = piece.term.variation) :
      piece.selected depth j ≤ ENNReal.ofReal Q • π ∧
        piece.parent depth j ≤ ENNReal.ofReal Q • π := by
    rw [(h depth j).1, (h depth j).2]
    exact ⟨hBound, hBound⟩
  have hWiden {P : ℝ} (hP : P ≤ Q)
      (h : piece.selected depth j ≤ ENNReal.ofReal P • π ∧
        piece.parent depth j ≤ ENNReal.ofReal P • π) :
      piece.selected depth j ≤ ENNReal.ofReal Q • π ∧
        piece.parent depth j ≤ ENNReal.ofReal Q • π :=
    ⟨h.1.trans (reservedMeasurePrice_monoV2 π hP), h.2.trans (reservedMeasurePrice_monoV2 π hP)⟩
  have receipt := piece.receives
  dsimp only at receipt
  by_cases hNull : piece.term.native.paying.law = 0
  · rw [ite_eq_left hNull] at receipt
    rw [receipt.1, receipt.2]
    exact ⟨Measure.zero_le _, Measure.zero_le _⟩
  · rw [ite_eq_right hNull] at receipt
    rcases piece with ⟨key, term, bands, freeOccurrence, route, tinyRoute, selected, parent, receives⟩
    cases route <;> dsimp only at receipt
    · exact hWiden hV (reservedCoherentUnprojectedChargesV3 selectors receipt.2.2.2 depth j)
    · have h := receipt.2.2
      by_cases he : rawError = true
      · rw [ite_eq_left he] at h
        exact hUnconditional h
      · rw [ite_eq_right he] at h
        exact hWiden hV (reservedCoherentUnprojectedChargesV3 selectors h depth j)
    · obtain ⟨_, _, _, fixed⟩ := receipt
      obtain ⟨hs, hp⟩ := reservedCoherentFixedChargesV3 fixed depth j
      exact ⟨hs.trans hBound, hp.trans hBound⟩
    · obtain ⟨he, _, _, _, forward⟩ := receipt
      subst rawError
      exact hWiden hC (reservedCoherentForwardChargesV3 forward depth j)
    · obtain ⟨he, _, _, _, reverse⟩ := receipt
      subst rawError
      exact hWiden hC (reservedCoherentReverseChargesV3 reverse depth j)
    · exact hUnconditional receipt.2.2.1
    · exact hUnconditional receipt.2.2
    · exact hUnconditional receipt.1

public theorem reservedCoherentOccurrenceV3_of_caps
    (selectors : ReceivingRuleExteriorSelectorV2Statement)
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π]
    {payBand : ℕ} {C V a T Q : ℝ} (cover : ReservedReceiverCoverV2 D π payBand C V a)
    (n : ℕ) (hQ : 0 ≤ Q) (hC : C ≤ Q) (hV : V ≤ Q) (hT : T ≤ Q)
    (hKeys : ∀ rawError K, ∃ keys : Finset ReservedSourceKeyV2,
      keys.card ≤ n ∧ ∀ j, (cover.pieces rawError K j).key ∈ keys)
    (hCount : ∀ rawError K rankBand, (Finset.univ.filter fun l =>
      let piece := cover.pieces rawError K l
      piece.bands piece.term.native.slot = rankBand).card ≤ n)
    (hCoef : ∀ rawError K j, ∀ y ∈ (cover.pieces rawError K j).term.native.occupied,
      |(cover.pieces rawError K j).term.native.paying.coefficient y| ≤ T) :
    ReservedCoverJointOccurrenceV3 cover ((n : ℝ) * Q) := by
  have widen (m : ℕ) (hm : m ≤ n) (R : ℝ) (hR : R ≤ Q) :
      (m : ℝ) * R ≤ (n : ℝ) * Q :=
    (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hQ)
  have hBase rawError K :
      (∑ j, (cover.pieces rawError K j).term.variation) ≤ ENNReal.ofReal ((n : ℝ) * Q) • π := by
    obtain ⟨keys, hCard, hMem⟩ := hKeys rawError K
    exact (reservedCoherentBaseV3 cover rawError K keys hMem (hCoef rawError K)).trans
      (reservedMeasurePrice_monoV2 π (widen _ hCard T hT))
  have hMasked rawError K rankBand (charge : Fin (cover.count rawError K) → Measure (Level × Level))
      (hb : ∀ l, charge l ≤ ENNReal.ofReal Q • π) :
      (∑ l, let piece := cover.pieces rawError K l
        if piece.bands piece.term.native.slot = rankBand then charge l else 0) ≤
        ENNReal.ofReal ((n : ℝ) * Q) • π := by
    let F := Finset.univ.filter (fun l =>
      let piece := cover.pieces rawError K l
      piece.bands piece.term.native.slot = rankBand)
    calc
      _ = ∑ l ∈ F, charge l := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _l ∈ F, ENNReal.ofReal Q • π := Finset.sum_le_sum fun l _ => hb l
      _ = ENNReal.ofReal ((F.card : ℝ) * Q) • π := by
        refine Measure.ext fun A _ => ?_
        simp [Measure.smul_apply, smul_eq_mul, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg F.card), mul_assoc]
      _ ≤ _ := reservedMeasurePrice_monoV2 π (widen _ (hCount rawError K rankBand) Q le_rfl)
  exact ⟨hBase, fun rawError K rankBand depth j => hMasked rawError K rankBand _
      (fun l => (reservedCoherentPieceCharges selectors (cover.pieces rawError K l) hC hV hT
        (hCoef rawError K l) depth j).1),
    fun rawError K rankBand depth j => hMasked rawError K rankBand _
      (fun l => (reservedCoherentPieceCharges selectors (cover.pieces rawError K l) hC hV hT
        (hCoef rawError K l) depth j).2)⟩

end SKUpper
