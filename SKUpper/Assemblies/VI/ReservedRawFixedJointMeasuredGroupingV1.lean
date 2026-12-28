module
public import SKUpper.Assemblies.VI.ReservedRawFixedJointRankCellV1
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route

variable {D : Trial} {π : Measure (Level × Level)} {i J : ℕ} {C V a : ℝ}
  {cover : ReservedReceiverCoverV2 D π i C V a} {z : Level × Level}

private theorem rawFixedJointRankCells_pack_measurable
    (Ω : ReservedMeasuredTypeV2) (ν : Measure Ω.carrier) [IsFiniteMeasure ν]
    (sectionValue : Ω.carrier → ℝ) (hMeas : Measurable sectionValue)
    (hIntegrable : Integrable sectionValue ν) {B : ℝ} (hB : 0 ≤ B)
    (hCell : ∀ᵐ t ∂ν, sectionValue t ≠ 0 →
      ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z,
        cell.bound = B ∧ cell.value = sectionValue t) :
    ∃ (Ω' : ReservedMeasuredTypeV2) (ν' : Measure Ω'.carrier)
      (cell : Ω'.carrier → ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z),
      Integrable (fun t => (cell t).value) ν' ∧ Integrable (fun t => (cell t).bound) ν' ∧
      (∫ t, (cell t).bound ∂ν') ≤ B * ν.real univ ∧
      (∫ t, (cell t).value ∂ν') = ∫ t, sectionValue t ∂ν := by
  by_cases hExists : ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z, cell.bound = B
  · obtain ⟨anchor,hAnchor⟩ := hExists
    let active := {t | sectionValue t ≠ 0}
    have hActive : MeasurableSet active := (measurableSet_eq_fun hMeas measurable_const).compl
    let cell (t : Ω.carrier) : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z :=
      if h : ∃ c : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z,
          c.bound = B ∧ c.value = sectionValue t then h.choose else anchor
    have hBound (t : Ω.carrier) : (cell t).bound = B := by
      unfold cell
      split
      next h => exact h.choose_spec.1
      next h => exact hAnchor
    have hValue : (fun t => (cell t).value) =ᵐ[ν.restrict active] sectionValue := by
      filter_upwards [ae_restrict_mem hActive, ae_mono Measure.restrict_le_self hCell] with t ht hc
      exact (show (cell t).value = sectionValue t from by
        unfold cell
        rw [dite_eq_left (hc ht)]
        exact (hc ht).choose_spec.2)
    refine ⟨Ω,ν.restrict active,cell, (hIntegrable.restrict).congr hValue.symm,
      (integrable_const B).congr (.of_forall fun t => (hBound t).symm), ?_, ?_⟩
    · rw [integral_congr_ae (.of_forall hBound), integral_const, smul_eq_mul]
      rw [mul_comm ((ν.restrict active).real univ) B]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self (s := active) (μ := ν) univ)) hB
    · rw [integral_congr_ae hValue, ← integral_indicator hActive]
      apply integral_congr_ae
      exact .of_forall fun t => by
        by_cases ht : t ∈ active
        · exact indicator_of_mem ht _
        · rw [indicator_of_notMem ht]
          exact (not_ne_iff.mp ht).symm
  · have hZero : sectionValue =ᵐ[ν] (fun _ => 0) := hCell.mono fun t ht => by
      by_contra! hv
      exact hExists ⟨(ht hv).choose, (ht hv).choose_spec.1⟩
    refine ⟨⟨Empty,⊥⟩,0,Empty.elim,integrable_zero_measure,integrable_zero_measure,?_,?_⟩
    · simp only [integral_zero_measure]
      exact mul_nonneg hB ENNReal.toReal_nonneg
    · rw [integral_congr_ae hZero, integral_zero_measure, integral_zero]

theorem rawFixedJointRankCells_pack
    (Ω : ReservedMeasuredTypeV2) (ν : Measure Ω.carrier) [IsFiniteMeasure ν]
    (sectionValue : Ω.carrier → ℝ) (hIntegrable : Integrable sectionValue ν)
    {B : ℝ} (hB : 0 ≤ B)
    (hCell : ∀ᵐ t ∂ν, sectionValue t ≠ 0 →
      ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z,
        cell.bound = B ∧ cell.value = sectionValue t) :
    ∃ (Ω' : ReservedMeasuredTypeV2) (ν' : Measure Ω'.carrier)
      (cell : Ω'.carrier → ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z),
      Integrable (fun t => (cell t).value) ν' ∧ Integrable (fun t => (cell t).bound) ν' ∧
      (∫ t, (cell t).bound ∂ν') ≤ B * ν.real univ ∧
      (∫ t, (cell t).value ∂ν') = ∫ t, sectionValue t ∂ν := by
  let rep := hIntegrable.aemeasurable.mk sectionValue
  have hRep : sectionValue =ᵐ[ν] rep := hIntegrable.aemeasurable.ae_eq_mk
  have hNative : ∀ᵐ t ∂ν, rep t ≠ 0 →
      ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z,
        cell.bound = B ∧ cell.value = rep t := by
    filter_upwards [hRep,hCell] with t ht hc
    rwa [← ht]
  obtain ⟨Ω',ν',cell,hV,hInt,hBound,hValue⟩ :=
    rawFixedJointRankCells_pack_measurable (cover := cover) (J := J) Ω ν rep
      hIntegrable.aemeasurable.measurable_mk (hIntegrable.congr hRep) hB hNative
  exact ⟨Ω',ν',cell,hV,hInt,hBound,hValue.trans (integral_congr_ae hRep.symm)⟩

theorem rawFixedJointRouteGroupingOn_of_sections {B Q : ℝ} (hB : 0 ≤ B)
    (hSections : ∀ᵐ z ∂π, ∃ (Ω : ReservedMeasuredTypeV2) (ν : Measure Ω.carrier)
      (_ : IsFiniteMeasure ν) (sectionValue : Ω.carrier → ℝ),
      Integrable sectionValue ν ∧
      B * ν.real univ ≤ Q ∧
      reservedRawPrefixRouteFiberV4 cover J .fixedJoint z = ∫ t, sectionValue t ∂ν ∧
      (∀ᵐ t ∂ν, sectionValue t ≠ 0 →
        ∃ cell : ReservedRawPrefixRankCellOnV4 cover J .fixedJoint z,
          cell.bound = B ∧ cell.value = sectionValue t)) :
    ReservedRawPrefixRouteGroupingOnV4 cover J .fixedJoint Q 0 := by
  refine ⟨fun _ => 0,integrable_zero _ _ _,by simp,?_⟩
  filter_upwards [hSections] with z hz
  obtain ⟨Ω,ν,hFinite,value,hI,hQ,hFiber,hCell⟩ := hz
  let _ : IsFiniteMeasure ν := hFinite
  obtain ⟨Ω',ν',cell,hV,hB',hBound,hValue⟩ :=
    rawFixedJointRankCells_pack (cover := cover) (J := J) Ω ν value hI hB hCell
  refine ⟨Ω',ν',cell,hV,hB',hBound.trans hQ,?_⟩
  simp only [hFiber,hValue,sub_self,abs_zero,le_refl]

theorem rawFixedJoint_activeBand_count (D : Trial) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hFloor : (D.N : ℝ) ^ (-C₀) ≤ D.s) :
    ∃ I : Finset ℕ, (∀ b, (cdfBand D b).Nonempty → b ∈ I) ∧
      (I.card : ℝ) ≤ (1 + C₀ / Real.log 2) * logSize D.N := by
  refine ⟨cdfBandIndices D,?_,cdfBand_count D hC₀ hFloor⟩
  intro b hb
  obtain ⟨t,ht⟩ := hb
  have hpow : (2 : ℝ)^b ≤ D.s⁻¹ := by
    have ht' : bandValue D.s b ≤ 1 := ht.1
    rwa [inv_eq_one_div,le_div_iff₀ D.floorRange.1]
  have hinv : 0 < D.s⁻¹ := inv_pos.mpr D.floorRange.1
  have hlog : (b : ℝ) ≤ Real.logb 2 D.s⁻¹ :=
    (Real.le_logb_iff_rpow_le one_lt_two hinv).2 (by simpa only [Real.rpow_natCast] using hpow)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlog))

theorem rawFixedJoint_bandRankMass_le {R : Type} [Fintype R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (D : Trial) (I : Finset ℕ) (m : ℕ) :
    let Ω : ReservedMeasuredTypeV2 := ⟨(↥I × R) × (Fin m → ℝ),inferInstance⟩
    let ν : Measure Ω.carrier := (Measure.count : Measure (↥I × R)).prod
      (Measure.pi fun _ : Fin m => freeRanks D.s)
    ν.real univ ≤ (I.card : ℝ) * (Fintype.card R : ℝ) := by
  let μ := Measure.pi fun _ : Fin m => freeRanks D.s
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  have hm : μ univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun j hj => reservedRankMass_le_one D
  change ((Measure.count : Measure (↥I × R)).prod μ).real univ ≤ _
  rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
    Measure.count_apply_finite _ Set.finite_univ,
    Set.Finite.toFinset_univ,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,ENNReal.toReal_natCast,Nat.cast_mul]
  exact mul_le_of_le_one_right (by positivity)
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm)

end SKUpper.Route
