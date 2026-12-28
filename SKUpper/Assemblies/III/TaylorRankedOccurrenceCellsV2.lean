module
public import SKUpper.Assemblies.III.TaylorThirdOccurrenceV2
public import SKUpper.Marked.ComparisonJetMass
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Classical

namespace SKUpper

def taylorCreationRankLawV2 (D : Trial) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => freeRanks D.s)

instance (D : Trial) (n : ℕ) : IsFiniteMeasure (taylorCreationRankLawV2 D n) := by
  let _ := Marked.freeRanks_finite D
  unfold taylorCreationRankLawV2
  infer_instance

private theorem taylor_rankMass_le_one (D : Trial) : (freeRanks D.s) univ ≤ 1 := by
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  exact_mod_cast (show 1 - D.s ≤ 1 by linarith [D.floorRange.1])

private theorem taylor_rankLawMass_le_one (D : Trial) (n : ℕ) :
    (taylorCreationRankLawV2 D n) univ ≤ 1 := by
  let _ := Marked.freeRanks_finite D
  rw [taylorCreationRankLawV2, Measure.pi_univ]
  exact Finset.prod_le_one (fun _ _ => taylor_rankMass_le_one D)

private theorem taylor_creationQuantile_measurable (D : Trial) {n : ℕ} (i : Fin n) :
    Measurable (fun r : Fin n → ℝ => freeQuantile D (r i)) :=
  (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply i)

theorem taylorCreationRankLaw_mapV2 (D : Trial) {n : ℕ} (i : Fin n) :
    (taylorCreationRankLawV2 D n).map (fun r => freeQuantile D (r i)) =
      (∏ _j ∈ (Finset.univ : Finset (Fin n)).erase i, (freeRanks D.s) univ) • freeMeasure D := by
  let _ := Marked.freeRanks_finite D
  have hm : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  change ((Measure.pi (fun _ : Fin n => freeRanks D.s)).map
    (freeQuantile D ∘ Function.eval i)) = _
  rw [← Measure.map_map hm (measurable_pi_apply i), Measure.pi_map_eval,
    Measure.map_smul _ hm.aemeasurable, hmap]

private theorem taylorCreationRank_map_integrable {D : Trial} {n : ℕ} (i : Fin n)
    {f : Level → ℝ} (hfi : Integrable f (freeMeasure D)) :
    Integrable f ((taylorCreationRankLawV2 D n).map (fun r => freeQuantile D (r i))) := by
  rw [taylorCreationRankLaw_mapV2]
  exact hfi.smul_measure (ne_of_lt (lt_of_le_of_lt
    (Finset.prod_le_one (fun _ _ => taylor_rankMass_le_one D))
      ENNReal.one_lt_top))

theorem taylorCreationRank_integrableV2 {D : Trial} {n : ℕ} (i : Fin n)
    {f : Level → ℝ} (hfi : Integrable f (freeMeasure D)) :
    Integrable (fun r => f (freeQuantile D (r i))) (taylorCreationRankLawV2 D n) := by
  have hm := taylorCreationRank_map_integrable i hfi
  exact (integrable_map_measure hm.aestronglyMeasurable
    (taylor_creationQuantile_measurable D i).aemeasurable).mp hm

theorem taylorCreationRankIntegral_leV2 {D : Trial} {n : ℕ} (i : Fin n)
    {f : Level → ℝ} (hfi : Integrable f (freeMeasure D)) (h₀ : ∀ q, 0 ≤ f q) :
    (∫ r, f (freeQuantile D (r i)) ∂taylorCreationRankLawV2 D n) ≤
      ∫ q, f q ∂freeMeasure D := by
  let C := ∏ _j ∈ (Finset.univ : Finset (Fin n)).erase i, (freeRanks D.s) univ
  have hC : C ≤ 1 :=
    Finset.prod_le_one (fun _ _ => taylor_rankMass_le_one D)
  have hm := taylorCreationRank_map_integrable i hfi
  rw [← integral_map (taylor_creationQuantile_measurable D i).aemeasurable hm.aestronglyMeasurable,
    taylorCreationRankLaw_mapV2, integral_smul_measure, smul_eq_mul]
  have hC' : C.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hC
  exact mul_le_of_le_one_left (integral_nonneg h₀) hC'

def taylorOccurrenceChargeAtV2 {D : Trial} {n : ℕ} (original : Fin 2 → ℝ)
    (fresh : Level → ℝ) (r : Fin n → ℝ) : Fin 2 ⊕ Fin n → ℝ :=
  Sum.elim original (fun a => fresh (freeQuantile D (r a)))

theorem taylorRankedCell_abs_integral_leV2 {D : Trial} {n k : ℕ}
    (occurrence : Fin k → Fin 2 ⊕ Fin n) (original : Fin 2 → ℝ) {fresh : Level → ℝ}
    (hOriginal : ∀ i, 0 ≤ original i) (hFresh : ∀ q, 0 ≤ fresh q)
    (hint : Integrable fresh (freeMeasure D))
    (pay : (Fin n → ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hPay : ∀ᵐ r ∂taylorCreationRankLawV2 D n,
      |pay r| ≤ C * ∑ a, taylorOccurrenceChargeAtV2 (D := D) original fresh r (occurrence a)) :
    |∫ r, pay r ∂taylorCreationRankLawV2 D n| ≤
      C * (k : ℝ) * (original 0 + original 1 + ∫ q, fresh q ∂freeMeasure D) := by
  let μ := taylorCreationRankLawV2 D n
  let charge (a : Fin 2 ⊕ Fin n) (r : Fin n → ℝ) :=
    taylorOccurrenceChargeAtV2 (D := D) original fresh r a
  let total := original 0 + original 1 + ∫ q, fresh q ∂freeMeasure D
  have hmass : μ.real univ ≤ 1 := by
    simpa only [Measure.real, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (taylor_rankLawMass_le_one D n)
  have hI (a : Fin 2 ⊕ Fin n) : Integrable (charge a) μ := by
    cases a with
    | inl a => exact integrable_const (original a)
    | inr a => exact taylorCreationRank_integrableV2 a hint
  have hbound (a : Fin 2 ⊕ Fin n) : (∫ r, charge a r ∂μ) ≤ total := by
    cases a with
    | inl a =>
      change (∫ _ : Fin n → ℝ, original a ∂μ) ≤ _
      rw [integral_const, smul_eq_mul]
      refine (mul_le_of_le_one_left (hOriginal a) hmass).trans ?_
      fin_cases a <;> dsimp [total] <;>
        linarith only [hOriginal 0, hOriginal 1, integral_nonneg (μ := freeMeasure D) (f := fresh) (fun q => hFresh q)]
    | inr a =>
      exact (taylorCreationRankIntegral_leV2 a hint hFresh).trans
        (le_add_of_nonneg_left (add_nonneg (hOriginal 0) (hOriginal 1)))
  have hsum : Integrable (fun r => C * ∑ a, charge (occurrence a) r) μ :=
    (integrable_finsetSum _ (fun a _ => hI (occurrence a))).const_mul C
  calc
    _ ≤ ∫ r, C * ∑ a, charge (occurrence a) r ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le hsum (by simpa only [Real.norm_eq_abs] using hPay)
    _ = C * ∑ a, ∫ r, charge (occurrence a) r ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => hI (occurrence a))]
    _ ≤ C * ∑ _ : Fin k, total :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hbound (occurrence a)) hC
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, total]

end SKUpper
