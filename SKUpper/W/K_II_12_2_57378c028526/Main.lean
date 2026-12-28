module
public import SKUpper.Statements.II.RankCoefficientExpansionParts

open MeasureTheory Set Filter ProbabilityTheory Function

namespace SKUpper

private theorem integral_condExp_mul_test {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {f t : Ω → ℝ}
    (hf : Integrable f P) (ht : AEStronglyMeasurable t P) {C : ℝ}
    (htBound : ∀ᵐ x ∂P, ‖t x‖ ≤ C) :
    (∫ x, P[f | m] x * t x ∂P) = ∫ x, f x * P[t | m] x ∂P := by
  have htInt : Integrable t P := (integrable_const C).mono' ht htBound
  have htProjBound : ∀ᵐ x ∂P, ‖P[t | m] x‖ ≤ C :=
    ae_bdd_norm_condExp_of_ae_bdd_norm htBound
  calc
    (∫ x, P[f | m] x * t x ∂P) = ∫ x, P[P[f | m] * t | m] x ∂P :=
      (integral_condExp hm).symm
    _ = ∫ x, P[f | m] x * P[t | m] x ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        (integrable_condExp.mul_bdd ht htBound) htInt)
    _ = ∫ x, P[f * P[t | m] | m] x ∂P :=
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
        (hf.mul_bdd integrable_condExp.aestronglyMeasurable htProjBound) hf)).symm
    _ = _ := integral_condExp hm

private theorem integral_label_mul_test {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    {μ : Measure I} [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
    {f : I → Ω → ℝ} (hf : Integrable (uncurry f) (μ.prod P)) {t : Ω → ℝ}
    (ht : AEStronglyMeasurable t P) {C : ℝ} (htBound : ∀ᵐ x ∂P, ‖t x‖ ≤ C) :
    (∫ x, (∫ i, f i x ∂μ) * t x ∂P) = ∫ i, ∫ x, f i x * t x ∂P ∂μ := by
  have htProdBound : ∀ᵐ z ∂μ.prod P, ‖t z.2‖ ≤ C :=
    Measure.quasiMeasurePreserving_snd.ae htBound
  have hProduct : Integrable (uncurry (fun i x => f i x * t x)) (μ.prod P) :=
    hf.mul_bdd ht.comp_snd htProdBound
  calc
    (∫ x, (∫ i, f i x ∂μ) * t x ∂P) = ∫ x, ∫ i, f i x * t x ∂μ ∂P := by
      simp only [integral_mul_const]
    _ = _ := (integral_integral_swap hProduct).symm

private theorem ae_labelIntegral_eq_condExp {I Ω : Type*} [MeasurableSpace I]
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure I} [IsFiniteMeasure μ]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {f g : I → Ω → ℝ}
    (hf : Integrable (uncurry f) (μ.prod P)) (hg : Integrable (uncurry g) (μ.prod P))
    (hProj : ∀ᵐ i ∂μ, g i =ᵐ[P] P[f i | m]) :
    (fun x => ∫ i, g i x ∂μ) =ᵐ[P] P[(fun x => ∫ i, f i x ∂μ) | m] := by

  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hg.integral_prod_right
    integrable_condExp ?_
  intro s hs _
  let t : Ω → ℝ := s.indicator (fun _ => 1)
  have ht : AEStronglyMeasurable t P := (measurable_const.indicator hs).aestronglyMeasurable
  have htBound : ∀ᵐ x ∂P, ‖t x‖ ≤ 1 := Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [t, hx]
  have htProjBound : ∀ᵐ x ∂P, ‖P[t | m] x‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm htBound
  have integral_test (v : Ω → ℝ) : (∫ x, v x * t x ∂P) = ∫ x in s, v x ∂P := by
    rw [← integral_indicator hs]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [t, hx]
  have hSection : (fun i => ∫ x, g i x * t x ∂P) =ᵐ[μ]
      (fun i => ∫ x, f i x * P[t | m] x ∂P) := by
    filter_upwards [hProj, hf.prod_right_ae] with i hi hfi
    calc
      (∫ x, g i x * t x ∂P) = ∫ x, P[f i | m] x * t x ∂P := by
        apply integral_congr_ae
        filter_upwards [hi] with x hx using congrArg (fun y => y * t x) hx
      _ = _ := integral_condExp_mul_test hm hfi ht htBound
  calc
    (∫ x in s, (∫ i, g i x ∂μ) ∂P) = ∫ x, (∫ i, g i x ∂μ) * t x ∂P :=
      (integral_test _).symm
    _ = ∫ i, ∫ x, g i x * t x ∂P ∂μ := integral_label_mul_test hg ht htBound
    _ = ∫ i, ∫ x, f i x * P[t | m] x ∂P ∂μ := integral_congr_ae hSection
    _ = ∫ x, (∫ i, f i x ∂μ) * P[t | m] x ∂P :=
      (integral_label_mul_test hf integrable_condExp.aestronglyMeasurable htProjBound).symm
    _ = ∫ x, P[(fun x => ∫ i, f i x ∂μ) | m] x * t x ∂P :=
      (integral_condExp_mul_test hm hf.integral_prod_right ht htBound).symm
    _ = ∫ x in s, P[(fun x => ∫ i, f i x ∂μ) | m] x ∂P := integral_test _

public theorem rankCoefficientExpansionReverseHaarPartition_of_deps :
    RankCoefficientExpansionForwardHaarPartitionStatement →
      RankCoefficientExpansionReverseHaarPartitionStatement := by
  intro forward D I Ω _ _ μ _ P _ F S k b₀ hCoeff U W B hU hUBound hW u h hh q
  let c := rankContrast D.s k u h
  obtain ⟨hContrastMeas, hCost, _⟩ := forward.1 D 0 I S k b₀ hCoeff
  have hc : Measurable c := hContrastMeas u h hh
  have hcBound (i : I) : |c i| ≤ b₀ := by
    let costs := (rankCells u).map (fun j => |rankContrast D.s k u j i|)
    have hmem : |c i| ∈ costs := List.mem_map_of_mem hh
    have hNonneg : ∀ a ∈ costs, 0 ≤ a := by
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact abs_nonneg _
    exact (List.single_le_sum hNonneg _ hmem).trans (hCost u i)
  obtain ⟨hWMeas, hWBound, hWProj⟩ := hW
  have hWq : Measurable (uncurry (fun i x => W i q x)) :=
    hWMeas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have weightedIntegrable {A : I → Ω → ℝ} (hA : Measurable (uncurry A))
      (hBound : ∀ᵐ i ∂μ, ∀ᵐ x ∂P, |A i x| ≤ B) :
      Integrable (uncurry (fun i x => c i * A i x)) (μ.prod P) := by
    have hProdBound : ∀ᵐ z ∂μ.prod P, |A z.1 z.2| ≤ B :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_le hA.abs measurable_const)).2 hBound
    refine (integrable_const (b₀ * B)).mono'
      ((hc.comp measurable_fst).mul hA).aestronglyMeasurable ?_
    filter_upwards [hProdBound] with z hz
    change ‖c z.1 * A z.1 z.2‖ ≤ b₀ * B
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hcBound z.1) hz (abs_nonneg _) ((abs_nonneg _).trans (hcBound z.1))
  refine ae_labelIntegral_eq_condExp (F.le q)
    (weightedIntegrable hU (Eventually.of_forall hUBound))
    (weightedIntegrable hWq (Eventually.of_forall fun i =>
      Eventually.of_forall (hWBound i q))) ?_
  filter_upwards [hWProj] with i hi
  change (fun x => c i * W i q x) =ᵐ[P] P[(fun x => c i * U i x) | F q]
  calc
    (fun x => c i * W i q x) =ᵐ[P] (fun x => c i * P[U i | F q] x) := by
      filter_upwards [hi.1 q] with x hx using congrArg (fun y => c i * y) hx
    _ =ᵐ[P] P[(fun x => c i * U i x) | F q] := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        (condExp_smul (μ := P) (c i) (U i) (F q)).symm

end SKUpper
