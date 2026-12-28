module
public import SKUpper.Assemblies.VI.ReservedStrictEarlyBranchGroupedPricingV1
public import SKUpper.Assemblies.VI.ReservedPairedPieceIntegrableV4
public import SKUpper.Statements.II.BandThermalTraceLogSquared
public import SKUpper.Statements.II.UnaryPin
import all SKUpper.Assemblies.VI.ReservedClassSevenRawPrefixGroupingV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
import all SKUpper.Assemblies.III.CrossedReuseBandEstimates

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
open SKUpper.Marked
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

def strictEarlyBranchScalarLabelV1 (key : ReservedSourceKeyV2)
    (zw : (Level × Level) × ℝ) : key.Labels :=
  (zw.1, fun _ => zw.2)

def strictEarlyBranchClockLaneV1 (D : Trial) : Set ((Level × Level) × ℝ) :=
  {zw | zw.2 ∈ Ioo 0 (1-D.s) ∧ zw.1.2 < freeQuantile D zw.2 ∧ freeQuantile D zw.2 ≤ zw.1.1}

theorem measurableSet_strictEarlyBranchClockLaneV1 (D : Trial) :
    MeasurableSet (strictEarlyBranchClockLaneV1 D) := by
  have hQ := (measurable_freeQuantile D).comp
    (measurable_snd : Measurable (Prod.snd : (Level × Level) × ℝ → ℝ))
  have hQReal : Measurable (fun zw : (Level × Level) × ℝ => (freeQuantile D zw.2 : ℝ)) :=
    measurable_subtype_coe.comp hQ
  exact (measurable_snd measurableSet_Ioo).inter
    ((measurableSet_lt measurable_fst.snd hQ).inter
      (measurableSet_le hQReal (measurable_subtype_coe.comp measurable_fst.fst)))

private theorem scalarRankLabel_preserving (D : Trial) (π : Measure (Level × Level))
    [IsFiniteMeasure π] (key : ReservedSourceKeyV2) (hRank : key.rankCount = 1) :
    MeasurePreserving (strictEarlyBranchScalarLabelV1 key) (π.prod (freeRanks D.s))
      (π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  have hR (n : ℕ) (hn : n = 1) : MeasurePreserving (fun w : ℝ => fun _ : Fin n => w)
      (freeRanks D.s) (Measure.pi (fun _ : Fin n => freeRanks D.s)) := by
    subst n
    have h := measurePreserving_funUnique (freeRanks D.s) (Fin 1)
    exact h.symm
  exact (MeasurePreserving.id π).prod (hR _ hRank)

def strictEarlyBranchOuterIntegrandV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) : (Level × Level) × ℝ → ℝ :=
  (strictEarlyBranchClockLaneV1 D).indicator
    (reservedPairedPieceIntegrandV3 (⟨key,P⟩ : ReservedPairedNativeCoverPieceV3 D π a true paired) ∘
      strictEarlyBranchScalarLabelV1 key)

theorem strictEarlyBranchOuterIntegrand_integrableV1
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ} (ha : 0 ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1)
    (P : ReservedPairedNativePieceV3 D π a true paired key) :
    Integrable (strictEarlyBranchOuterIntegrandV1 P) (π.prod (freeRanks D.s)) := by
  have hMP := scalarRankLabel_preserving D π key hRank
  have hI := reservedPairedPieceIntegrand_integrableV4 normalizedRowLawsV3.1 ha
    (⟨key,P⟩ : ReservedPairedNativeCoverPieceV3 D π a true paired)
  exact (hMP.integrable_comp_of_integrable hI).indicator (measurableSet_strictEarlyBranchClockLaneV1 D)

def strictEarlyBranchNativeClockLaneV1 {D : Trial} (key : ReservedSourceKeyV2)
    (slot : Fin key.rankCount) : Set key.Labels :=
  (fun y : key.Labels => (y.1,y.2 slot)) ⁻¹' strictEarlyBranchClockLaneV1 D

def strictEarlyBranchNativePriceV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2}
    (P : ReservedPairedNativePieceV3 D π a true paired key) : ℝ :=
  ∫ y in strictEarlyBranchNativeClockLaneV1 (D := D) key P.native.slot,
    P.native.paying.coefficient y * (∫ x, x.2.1*x.2.2 ∂P.native.paying.testLaw y)
    ∂P.native.paying.law

theorem strictEarlyBranchNativePrice_eq_outerV1
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ} (ha : 0 ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1)
    (P : ReservedPairedNativePieceV3 D π a true paired key) :
    strictEarlyBranchNativePriceV1 P =
      ∫ z, (∫ w, strictEarlyBranchOuterIntegrandV1 P (z,w) ∂freeRanks D.s) ∂π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  let μ : Measure key.Labels := π.prod (Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s))
  let lane := strictEarlyBranchNativeClockLaneV1 (D := D) key P.native.slot
  let f := reservedPairedPieceIntegrandV3 (⟨key,P⟩ : ReservedPairedNativeCoverPieceV3 D π a true paired)
  have hLane : MeasurableSet lane :=
    (measurable_fst.prodMk ((measurable_pi_apply P.native.slot).comp measurable_snd))
      (measurableSet_strictEarlyBranchClockLaneV1 D)
  have hRaw : P.native.paying.law = μ.restrict P.native.occupied := by
    change (P.native.base.prod _).restrict _ = _
    rw [P.base_eq]
  have hF := reservedPairedPieceIntegrand_integrableV4 normalizedRowLawsV3.1 ha
    (⟨key,P⟩ : ReservedPairedNativeCoverPieceV3 D π a true paired)
  have hMp := scalarRankLabel_preserving D π key hRank
  have hEq : lane.indicator f ∘ strictEarlyBranchScalarLabelV1 key = strictEarlyBranchOuterIntegrandV1 P := rfl
  calc
    _ = ∫ y, lane.indicator f y ∂μ := by
      unfold strictEarlyBranchNativePriceV1
      change (∫ y, _ ∂P.native.paying.law.restrict lane) = _
      rw [hRaw, ← integral_indicator hLane, ← integral_indicator P.native.occupiedMeasurable]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      by_cases hO : y ∈ P.native.occupied <;> by_cases hL : y ∈ lane <;>
        simp [f,reservedPairedPieceIntegrandV3,hO,hL]
    _ = ∫ zw, strictEarlyBranchOuterIntegrandV1 P zw ∂(π.prod (freeRanks D.s)) := by
      have ht : AEStronglyMeasurable (lane.indicator f) μ := (hF.indicator hLane).aestronglyMeasurable
      have hMap : (π.prod (freeRanks D.s)).map (strictEarlyBranchScalarLabelV1 key) = μ := hMp.map_eq
      rw [← hMap, integral_map hMp.measurable.aemeasurable]
      · exact congrArg (fun g => ∫ zw, g zw ∂(π.prod (freeRanks D.s))) hEq
      · rwa [hMap]
    _ = _ := integral_prod _ (strictEarlyBranchOuterIntegrand_integrableV1 ha hRank P)

def strictEarlyBranchOuterFiberV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2} {n : ℕ}
    (P : Fin n → ReservedPairedNativePieceV3 D π a true paired key) (z : Level × Level) : ℝ :=
  ∑ j, ∫ w, strictEarlyBranchOuterIntegrandV1 (P j) (z,w) ∂freeRanks D.s

def StrictEarlyBranchExteriorAlignmentV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2} {n : ℕ}
    (P : Fin n → ReservedPairedNativePieceV3 D π a true paired key) : Prop :=
  ∀ᵐ z ∂π, ∀ j w, (z,w) ∈ strictEarlyBranchClockLaneV1 D →
    ∀ hy : strictEarlyBranchScalarLabelV1 key (z,w) ∈ (P j).native.occupied,
      key = strictEarlyBranchKeyV1 (paired.strict ⟨z,((P j).occupied_subset hy).1⟩).val

private theorem strictEarlyBranchOuterFiber_integrableV1
    {D : Trial} {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ} (ha : 0 ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1) {n : ℕ}
    (P : Fin n → ReservedPairedNativePieceV3 D π a true paired key) :
    Integrable (strictEarlyBranchOuterFiberV1 P) π ∧
      (∑ j, strictEarlyBranchNativePriceV1 (P j)) = ∫ z, strictEarlyBranchOuterFiberV1 P z ∂π := by
  let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  have h (j : Fin n) : Integrable (fun z => ∫ w,
      strictEarlyBranchOuterIntegrandV1 (P j) (z,w) ∂freeRanks D.s) π :=
    (strictEarlyBranchOuterIntegrand_integrableV1 ha hRank (P j)).integral_prod_left
  refine ⟨integrable_finsetSum _ (fun j _ => h j),?_⟩
  unfold strictEarlyBranchOuterFiberV1
  rw [integral_finsetSum _ (fun j _ => h j)]
  exact Finset.sum_congr rfl fun j _ => strictEarlyBranchNativePrice_eq_outerV1 ha hRank (P j)

private theorem strictEarlyBranchIntegral_eq_cdfBands (D : Trial) (f : ℝ → ℝ)
    (hf : Integrable f (freeRanks D.s)) :
    (∫ w, f w ∂freeRanks D.s) = ∑ b ∈ cdfBandIndices D,
      ∫ w in freeQuantile D ⁻¹' cdfBand D b, f w ∂freeRanks D.s := by
  let S := fun b => freeQuantile D ⁻¹' cdfBand D b
  have hAll : (⋃ b ∈ cdfBandIndices D, S b) = univ := by
    apply Set.eq_univ_of_forall
    intro w
    have h : freeQuantile D w ∈ ⋃ b ∈ cdfBandIndices D, cdfBand D b := by
      rw [cdfBand_cover D]
      exact mem_univ _
    simpa only [S,mem_iUnion,mem_preimage] using h
  have hMeas : ∀ b ∈ cdfBandIndices D, MeasurableSet (S b) :=
    fun b _ => measurable_freeQuantile D (cdfBand_measurable D b)
  have hDisj : Set.Pairwise (↑(cdfBandIndices D)) (fun b c => Disjoint (S b) (S c)) := by
    intro b _ c _ hbc
    exact (cdfBand_disjoint D hbc).preimage _
  rw [← integral_biUnion_finset _ hMeas hDisj (fun _ _ => hf.integrableOn), hAll,
    Measure.restrict_univ]

private theorem strictEarlyBranchOuterFiber_eq_bandsV1
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {n : ℕ}
    (z : exterior) (P : Fin n → StrictEarlyBranchPieceV1 (π := π) a paired z)
    (hInt : ∀ j, Integrable (fun w => strictEarlyBranchOuterIntegrandV1 (P j) (z.val,w))
      (freeRanks D.s)) :
    strictEarlyBranchOuterFiberV1 P z.val = ∑ b ∈ cdfBandIndices D,
      strictEarlyBranchGroupedRankPriceV1 z P b := by
  unfold strictEarlyBranchOuterFiberV1
  simp_rw [strictEarlyBranchIntegral_eq_cdfBands D _ (hInt _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  unfold strictEarlyBranchGroupedRankPriceV1 strictEarlyBranchScopedRankPriceV1
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  have hLabel : strictEarlyBranchScalarLabelV1 (strictEarlyBranchKeyV1 (paired.strict z).val)
      (z.val,w) = strictEarlyBranchRankLabelV1 paired z w := rfl
  by_cases hC : (z.val,w) ∈ strictEarlyBranchClockLaneV1 D <;>
    by_cases hO : strictEarlyBranchRankLabelV1 paired z w ∈ (P j).native.occupied
  · have hR : w ∈ strictEarlyBranchRankRegionV1 z (P j) := ⟨hO,hC⟩
    simp [strictEarlyBranchOuterIntegrandV1, reservedPairedPieceIntegrandV3, strictEarlyBranchRankWeightV1,
      hC,hO,hR,hLabel]
  · have hR : w ∉ strictEarlyBranchRankRegionV1 z (P j) := fun h => hO h.1
    simp [strictEarlyBranchOuterIntegrandV1, reservedPairedPieceIntegrandV3, strictEarlyBranchRankWeightV1,
      hC,hO,hR,hLabel]
  · have hR : w ∉ strictEarlyBranchRankRegionV1 z (P j) := fun h => hC h.2
    simp [strictEarlyBranchOuterIntegrandV1,strictEarlyBranchRankWeightV1,hC,hR]
  · have hR : w ∉ strictEarlyBranchRankRegionV1 z (P j) := fun h => hC h.2
    simp [strictEarlyBranchOuterIntegrandV1,strictEarlyBranchRankWeightV1,hC,hR]

private theorem strictEarlyBranchOuterFiber_card_boundV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {U k : ℝ} (hU : 0 ≤ U) (op : ReservedRawPrefixRankOperatorOnV4 D U k)
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    {n : ℕ} {key : ReservedSourceKeyV2} (z : exterior)
    (P : Fin n → ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (hKey : key = strictEarlyBranchKeyV1 (paired.strict z).val)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied)
    (hInt : ∀ j, Integrable (fun w => strictEarlyBranchOuterIntegrandV1 (P j) (z.val,w))
      (freeRanks D.s)) :
    |strictEarlyBranchOuterFiberV1 P z.val| ≤ (cdfBandIndices D).card *
      (Real.sqrt 2 * U * logSize D.N ^ k * (864 * D.β^4) / Real.sqrt (signedMass D) *
        reservedRawThermalExteriorEnvelopeV4 D a z.val) := by
  subst key
  rw [strictEarlyBranchOuterFiber_eq_bandsV1 z P hInt]
  calc
    _ ≤ ∑ b ∈ cdfBandIndices D, |strictEarlyBranchGroupedRankPriceV1 z P b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ cdfBandIndices D, Real.sqrt 2 * U * logSize D.N ^ k * (864 * D.β^4) /
        Real.sqrt (signedMass D) * reservedRawThermalExteriorEnvelopeV4 D a z.val :=
      Finset.sum_le_sum (fun b _ => strictEarlyBranchGroupedRankPrice_uniformV1
        domain hU op test ha hExterior z P b hDisjoint)
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 900000 in

theorem strictEarlyBranchOuterFiber_boundV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {U k : ℝ} (hU : 0 ≤ U) (op : ReservedRawPrefixRankOperatorOnV4 D U k)
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    {n : ℕ} {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1)
    (P : Fin n → ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (hAlign : StrictEarlyBranchExteriorAlignmentV1 P)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied) :
    ∀ᵐ z ∂π, |strictEarlyBranchOuterFiberV1 P z| ≤
      (Real.sqrt 2 * U * (864 * D.β^4) * (1 + 1 / Real.log 2)) *
        logSize D.N ^ (k+1) / Real.sqrt (signedMass D) *
        reservedRawThermalExteriorEnvelopeV4 D a z := by
  have ha0 : 0 ≤ min a 1 := le_min ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ha) zero_le_one
  let _ : IsFiniteMeasure (freeRanks D.s) := ⟨by simp [freeRanks, Real.volume_Ioo]⟩
  have hAll : ∀ᵐ z ∂π, ∀ j, Integrable (fun w => strictEarlyBranchOuterIntegrandV1 (P j) (z,w))
      (freeRanks D.s) := ae_all_iff.2 fun j =>
        (strictEarlyBranchOuterIntegrand_integrableV1 ha0 hRank (P j)).prod_right_ae
  have hFloor : (D.N : ℝ) ^ (-(1 : ℝ)) ≤ D.s := by
    rw [Real.rpow_neg_one]
    exact (reservedSourceDomainAndFloor test).2
  have hCount := cdfBand_count D (by norm_num : (0 : ℝ) < 1) hFloor
  let L := logSize D.N
  have hL : 0 < L := by
    unfold L logSize
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hB : 0 ≤ 1 + 1 / Real.log 2 := by positivity
  filter_upwards [hAlign,hAll] with z hz hInt
  by_cases hActive : ∃ j w, (z,w) ∈ strictEarlyBranchClockLaneV1 D ∧
      strictEarlyBranchScalarLabelV1 key (z,w) ∈ (P j).native.occupied
  · obtain ⟨j,w,hClock,hy⟩ := hActive
    let z' : exterior := ⟨z,((P j).occupied_subset hy).1⟩
    have hKey := hz j w hClock hy
    let U₀ := Real.sqrt 2 * U * L^k * (864 * D.β^4) / Real.sqrt (signedMass D)
    let N := reservedRawThermalExteriorEnvelopeV4 D a z
    have hUN : 0 ≤ U₀ * N := by
      have hN : 0 ≤ N := reservedRawThermalExteriorEnvelope_nonnegV4 ha z
      dsimp only [U₀]
      positivity
    calc
      _ ≤ (cdfBandIndices D).card * (U₀ * N) :=
        strictEarlyBranchOuterFiber_card_boundV1 domain hU op test ha hExterior z' P hKey hDisjoint hInt
      _ ≤ ((1 + 1 / Real.log 2)*L) * (U₀ * N) := mul_le_mul_of_nonneg_right hCount hUN
      _ = _ := by
        change ((1 + 1 / Real.log 2)*L) * (U₀*N) =
          (Real.sqrt 2 * U * (864 * D.β^4) * (1 + 1 / Real.log 2)) * L^(k+1) /
            Real.sqrt (signedMass D) * N
        rw [Real.rpow_add hL, Real.rpow_one]
        dsimp only [U₀]
        ring
  · have hZero (j : Fin n) (w : ℝ) : strictEarlyBranchOuterIntegrandV1 (P j) (z,w) = 0 := by
      unfold strictEarlyBranchOuterIntegrandV1
      by_cases hL : (z,w) ∈ strictEarlyBranchClockLaneV1 D
      · rw [indicator_of_mem hL]
        have hO : strictEarlyBranchScalarLabelV1 key (z,w) ∉ (P j).native.occupied :=
          fun h => hActive ⟨j,w,hL,h⟩
        simp only [Function.comp_apply, reservedPairedPieceIntegrandV3, indicator_of_notMem hO]
      · exact indicator_of_notMem hL _
    unfold strictEarlyBranchOuterFiberV1
    simp only [hZero,integral_zero,Finset.sum_const_zero,abs_zero]
    have hN := reservedRawThermalExteriorEnvelope_nonnegV4 ha z
    positivity

private theorem strictEarlyBranchNativePriceAbs_le_envelopeV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {U k : ℝ} (hU : 0 ≤ U) (op : ReservedRawPrefixRankOperatorOnV4 D U k)
    {i : ℕ} {E : ExtractionInput} {precision : ℝ} {X : IndexedTest}
    (test : ReservedTrialTestV2On D K i E precision X)
    {π : Measure (Level × Level)} [IsFiniteMeasure π] {a : ℝ} (ha : signedMesh D ≤ a)
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    {n : ℕ} {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1)
    (P : Fin n → ReservedPairedNativePieceV3 D π (min a 1) true paired key)
    (hAlign : StrictEarlyBranchExteriorAlignmentV1 P)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied)
    (hEnvelope : Integrable (reservedRawThermalExteriorEnvelopeV4 D a) π) :
    |∑ j, strictEarlyBranchNativePriceV1 (P j)| ≤
      (Real.sqrt 2 * U * (864 * D.β^4) * (1 + 1 / Real.log 2)) *
        logSize D.N ^ (k+1) / Real.sqrt (signedMass D) *
        (∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) := by
  have ha0 : 0 ≤ min a 1 := le_min ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans ha) zero_le_one
  obtain ⟨hF,hEq⟩ := strictEarlyBranchOuterFiber_integrableV1 ha0 hRank P
  let C := (Real.sqrt 2 * U * (864 * D.β^4) * (1 + 1 / Real.log 2)) *
    logSize D.N ^ (k+1) / Real.sqrt (signedMass D)
  have hAe := strictEarlyBranchOuterFiber_boundV1 domain hU op test ha hExterior hRank P hAlign hDisjoint
  rw [hEq]
  calc
    _ ≤ ∫ z, |strictEarlyBranchOuterFiberV1 P z| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ z, C * reservedRawThermalExteriorEnvelopeV4 D a z ∂π :=
      integral_mono_ae hF.abs (hEnvelope.const_mul _) hAe
    _ = _ := integral_const_mul _ _

theorem strictEarlyBranchNativeConePriceV1
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {i : ℕ} {E : ExtractionInput} {precision : ℝ}
    {X : IndexedTest} (test : ReservedTrialTestV2On D K i E precision X)
    {U k : ℝ} (hU : 0 ≤ U) (op : ReservedRawPrefixRankOperatorOnV4 D U k)
    {a A C G : ℝ} (dom : ReservedExteriorDomainV2 D K tag i (orderedTest X) C G)
    (ha : signedMesh D ≤ a) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (trace : ∀ q ∈ freeSupport D, longitudinal D q + physicalThermalSquare D q ≤
      A * logSize D.N^2 / (signedMass D * cdf D q^2))
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    (hExterior : ∀ z ∈ exterior, |responseWeight D z| ≤ 2)
    {n : ℕ} {key : ReservedSourceKeyV2} (hRank : key.rankCount = 1)
    (P : Fin n → ReservedPairedNativePieceV3 D (orderedTest X) (min a 1) true paired key)
    (hAlign : StrictEarlyBranchExteriorAlignmentV1 P)
    (hDisjoint : Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied) :
    let π := orderedTest X
    let L := logSize D.N
    let R := Real.sqrt 2 * U * (864 * D.β^4) * (1 + 1 / Real.log 2)
    let price := ∑ j, strictEarlyBranchNativePriceV1 (P j)
    |price| ≤ R * L^(k+1) / Real.sqrt (signedMass D) *
      (7*C*Real.sqrt A*L * (a/Real.sqrt (signedMass D)) +
        signedMesh D * Real.sqrt (C*signedBand D i*orderedOverflow D π a)) ∧
    |price| ≤ (R * (7*C*Real.sqrt A + Real.sqrt C)) * L^(k+2) * reservedCone D i π a := by
  intro π L R price
  have hFinite : IsFiniteMeasure π := by
    refine ⟨lt_top_iff_ne_top.2 ?_⟩
    intro ht
    have h := dom.2.2.2.1
    change 0 < π.real univ at h
    simp [Measure.real,ht] at h
  let _ := hFinite
  let domain : sourceTestDomain D K tag := ⟨dom.1.1,dom.1.2.1,dom.1⟩
  obtain ⟨hEnv,hSplit⟩ := reservedRawThermalExteriorEnvelope_integral_leV4 dom ha hA hC trace
    (reservedPhysicalThermalSquare_measurableV4 D dom.2.1)
  obtain ⟨_,hScale⟩ := rawPrefixEnvelopeScaleV4 dom ha hA hC trace
  have hPrice := strictEarlyBranchNativePriceAbs_le_envelopeV1 domain hU op test ha hExterior hRank
    P hAlign hDisjoint hEnv
  have hL : 0 < L := by
    unfold L logSize
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hPos : 0 ≤ R * L^(k+1) := by
    dsimp only [R]
    positivity
  refine ⟨hPrice.trans (mul_le_mul_of_nonneg_left hSplit (div_nonneg hPos (Real.sqrt_nonneg _))),?_⟩
  calc
    _ ≤ R * L^(k+1) / Real.sqrt (signedMass D) *
        (∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) := hPrice
    _ = (R * L^(k+1)) * ((∫ z, reservedRawThermalExteriorEnvelopeV4 D a z ∂π) /
        Real.sqrt (signedMass D)) := by ring
    _ ≤ (R * L^(k+1)) * ((7*C*Real.sqrt A + Real.sqrt C) * L * reservedCone D i π a) :=
      mul_le_mul_of_nonneg_left hScale hPos
    _ = _ := by
      have he : L^(k+2) = L^(k+1)*L := by
        rw [show k+2 = k+1+1 by ring, Real.rpow_add hL, Real.rpow_one]
      rw [he]
      ring

theorem strictEarlyBranchNativeUniformConePriceV1
    (thermal : BandThermalTraceLogSquaredStatement) (pin : UnaryPinStatement)
    (β C : ℝ) (hβ : 1 < β) (hC : 0 ≤ C) :
    ∃ B k : ℝ, 0 < B ∧ 0 ≤ k ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (i : ℕ)
        (E : ExtractionInput) (precision : ℝ) (X : IndexedTest),
        D.β = β → ReservedTrialTestV2On D K i E precision X → MomentTrial D →
        ∀ a G : ℝ, signedMesh D ≤ a →
          ReservedExteriorDomainV2 D K tag i (orderedTest X) C G →
          ∀ {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior},
            (∀ z ∈ exterior, |responseWeight D z| ≤ 2) →
            ∀ {n : ℕ} {key : ReservedSourceKeyV2}, key.rankCount = 1 →
            ∀ P : Fin n → ReservedPairedNativePieceV3 D (orderedTest X) (min a 1) true paired key,
              StrictEarlyBranchExteriorAlignmentV1 P →
              (Pairwise fun i j => Disjoint (P i).native.occupied (P j).native.occupied) →
              |∑ j, strictEarlyBranchNativePriceV1 (P j)| ≤
                B * logSize D.N^k * reservedCone D i (orderedTest X) a := by
  obtain ⟨A,hA,hTrace⟩ := thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨U,j,hU,hj,hUnary⟩ := reservedRawPrefixUniformRankOperatorV4_of_pin pin β hβ
  let B := (Real.sqrt 2 * U * (864 * β^4) * (1 + 1 / Real.log 2)) *
    (7*C*Real.sqrt A + Real.sqrt C)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B+1,j+2,by linarith,by linarith,?_⟩
  intro D K tag i E precision X hD test moment a G ha dom exterior paired weight n key hRank P hAlign hDisjoint
  have hPrice := (strictEarlyBranchNativeConePriceV1 test hU.le (hUnary D K tag hD dom.1)
    dom ha hA.le hC (hTrace D hD moment).1 weight hRank P hAlign hDisjoint).2
  have hL : 0 ≤ logSize D.N := by
    unfold logSize
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hMass : 0 ≤ signedMass D := by
    have hρ := dom.2.1.le
    unfold signedMass clockMass fieldSpeed
    positivity
  have hCone : 0 ≤ reservedCone D i (orderedTest X) a :=
    add_nonneg (div_nonneg (hT.trans ha) hMass) (mul_nonneg hT (Real.sqrt_nonneg _))
  calc
    _ ≤ B * logSize D.N^(j+2) * reservedCone D i (orderedTest X) a := by
      simpa only [B,hD] using hPrice
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hL _)) hCone

end SKUpper.Route
