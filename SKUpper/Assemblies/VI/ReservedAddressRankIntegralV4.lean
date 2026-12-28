module

public import SKUpper.Marked.GenealogyRanks

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace SKUpper

private local instance addressChoice_singletons (v : ℕ) : MeasurableSingletonClass (AddressChoice v) :=
  ⟨by
    intro b
    rcases b with a | a
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inl_image
    · simpa only [Set.image_singleton] using (measurableSet_singleton a).inr_image⟩

private theorem addressChoice_free_measurableEmbedding {v : ℕ} (i : Fin (v+1)) :
    MeasurableEmbedding (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) := by
  have h : MeasurableEmbedding (@Sum.inr (Fin (v+1)) (Fin (v+1) × ℝ)) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩
  exact h.comp (measurableEmbedding_prodMk_left i)

theorem reservedLegalRankFiber_measurableV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    MeasurableSet {w | legalAddress T (i, freeQuantile D w)} := by
  have hf : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  change MeasurableSet (freeQuantile D ⁻¹'
    ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i)))
  exact hf ((measurableSet_singleton _).union measurableSet_Ioo)

theorem reservedStructuralCoefficient_nonnegV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v + 1)) :
    0 ≤ ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) := by
  have hi : (1 : ℝ) ≤ (outgoingCount T i : ℝ) := by exact_mod_cast outgoingCount_pos T i
  exact mul_nonneg (sub_nonneg.mpr hi) (Paper.parisiCDF_nonneg _ _)

theorem integral_addressRankMeasure_eq_fibersV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (F : AddressChoice v → ℝ)
    (hF : Integrable F (addressRankMeasure D T)) :
    (∫ b, F b ∂addressRankMeasure D T) =
      ∑ i : Fin (v + 1),
        ((((outgoingCount T i : ℝ) - 1) * cdf D (T.level i)) * F (.inl i) +
        ∫ w in {w | legalAddress T (i, freeQuantile D w)}, F (.inr (i,w)) ∂freeRanks D.s) := by
  unfold addressRankMeasure at hF ⊢
  have hParts := integrable_finsetSum_measure.mp hF
  rw [integral_finsetSum_measure hParts]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hStructural, hFree⟩ := integrable_add_measure.mp (hParts i hi)
  rw [integral_add_measure hStructural hFree, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (reservedStructuralCoefficient_nonnegV4 D T i)]
  rw [(addressChoice_free_measurableEmbedding i).integral_map]
  rfl

private theorem addressRank_fiber_eq_coefficient_aeV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v + 1)) (F : AddressChoice v → ℝ) :
    ({w | legalAddress T (i, freeQuantile D w)}.indicator fun w => F (.inr (i,w))) =ᵐ[freeRanks D.s]
      fun w => addressCoefficient D T (.inr (i,w)) * F (.inr (i,w)) := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
  by_cases h : legalAddress T (i, freeQuantile D w)
  · have hh : legalChoice D T (.inr (i,w)) := ⟨hw,h⟩
    simp [h, addressCoefficient, hh]
  · have hh : ¬ legalChoice D T (.inr (i,w)) := fun H => h H.2
    simp [h, addressCoefficient, hh]

theorem integral_addressRank_fiber_eq_coefficientV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v + 1)) (F : AddressChoice v → ℝ) :
    (∫ w in {w | legalAddress T (i, freeQuantile D w)}, F (.inr (i,w)) ∂freeRanks D.s) =
      ∫ w, addressCoefficient D T (.inr (i,w)) * F (.inr (i,w)) ∂freeRanks D.s := by
  rw [← integral_indicator (reservedLegalRankFiber_measurableV4 D T i)]
  exact integral_congr_ae (addressRank_fiber_eq_coefficient_aeV4 D T i F)

theorem integrable_addressRankMeasure_iff_fibersV4 (D : Trial) {v k : ℕ}
    (T : MarkedSkeleton v k) (F : AddressChoice v → ℝ) :
    Integrable F (addressRankMeasure D T) ↔
      ∀ i : Fin (v + 1),
        Integrable (fun w => addressCoefficient D T (.inr (i,w)) * F (.inr (i,w))) (freeRanks D.s) := by
  unfold addressRankMeasure
  rw [integrable_finsetSum_measure]
  simp only [Finset.mem_univ, forall_const, integrable_add_measure]
  apply forall_congr'
  intro i
  have hAtom : Integrable F (ENNReal.ofReal (((outgoingCount T i : ℝ) - 1) * cdf D (T.level i)) •
      Measure.dirac (.inl i)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [and_iff_right hAtom, (addressChoice_free_measurableEmbedding i).integrable_map_iff]
  change IntegrableOn (fun w => F (.inr (i,w))) {w | legalAddress T (i, freeQuantile D w)}
    (freeRanks D.s) ↔ _
  rw [← integrable_indicator_iff (reservedLegalRankFiber_measurableV4 D T i)]
  exact integrable_congr (addressRank_fiber_eq_coefficient_aeV4 D T i F)

end SKUpper
