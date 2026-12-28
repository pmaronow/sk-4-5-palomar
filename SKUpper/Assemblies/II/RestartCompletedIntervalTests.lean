module
public import SKUpper.Statements.II.RestartInnovationParts

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SKUpper

private theorem raw_representative_of_completed_prefix {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (G : MeasurableSpace Ω) {A : Set Ω}
    (hA : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}] A) :
    ∃ B : Set Ω, MeasurableSet[G] B ∧ A =ᵐ[P] B := by
  have hle : G ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0} ≤
      eventuallyMeasurableSpace G (ae P) :=
    sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun _ hU =>
      ⟨∅, MeasurableSet.empty, ae_eq_empty.mpr hU⟩)
  exact hle A hA

private theorem setIntegral_completion_of_measurable {Ω : Type} {m : MeasurableSpace Ω}
    (P : Measure Ω) {A : Set Ω} {f : Ω → ℝ} (hA : MeasurableSet[m] A)
    (hf : Measurable[m] f) :
    (∫ ω : Ω in A, f ω ∂P.completion) = ∫ ω in A, f ω ∂P := by
  let mc := @NullMeasurableSpace.instMeasurableSpace Ω m P
  let Pc : @Measure Ω mc := P.completion
  have hm : m ≤ mc := le_eventuallyMeasurableSpace
  have htrim : Pc.trim hm = P :=
    @Measure.ext Ω m _ _ fun _ hU => trim_measurableSet_eq hm hU
  have hrestrict : (Pc.restrict A).trim hm = P.restrict A :=
    (restrict_trim hm Pc hA).symm.trans
      (congrArg (fun Q : @Measure Ω m => Q.restrict A) htrim)
  exact (integral_trim (β := Ω) (μ := Pc.restrict A) hm hf.stronglyMeasurable).trans
    (congrArg (fun Q : @Measure Ω m => ∫ ω, f ω ∂Q) hrestrict)

theorem augmented_interval_test_of_raw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (G : Level → MeasurableSpace Ω) (hG : ∀ t, G t ≤ m)
    (L R : Level → Ω → ℝ) (hL : ∀ t, Measurable (L t)) (hR : ∀ t, Measurable (R t))
    {s b : Level} (hsb : s < b) {A : Set Ω}
    (hA : MeasurableSet[augmentedPast P G s] A)
    (hraw : ∀ t, s < t → t ≤ b → ∀ B, MeasurableSet[G t] B →
      (∫ ω in B, L t ω ∂P) = ∫ ω in B, R t ω ∂P)
    (hLlim : Tendsto (fun t => ∫ ω in A, L t ω ∂P.completion) (𝓝[>] s)
      (𝓝 (∫ ω in A, L s ω ∂P.completion)))
    (hRlim : Tendsto (fun t => ∫ ω in A, R t ω ∂P.completion) (𝓝[>] s)
      (𝓝 (∫ ω in A, R s ω ∂P.completion))) :
    (∫ ω in A, L s ω ∂P.completion) = ∫ ω in A, R s ω ∂P.completion := by
  have hstop : s ≠ 1 := ne_of_lt (hsb.trans_le b.property.2)
  let : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hsb⟩
  apply tendsto_nhds_unique_of_eventuallyEq hLlim hRlim
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi s) (a := s),
    nhdsWithin_le_nhds (Iio_mem_nhds hsb)] with t ht htb
  have hle : augmentedPast P G s ≤
      G t ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0} := by
    unfold augmentedPast
    rw [ite_eq_right hstop]
    exact iInf_le (fun r : {r : Level // s < r} =>
      G r.val ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}) ⟨t, ht⟩
  obtain ⟨B, hB, hAB⟩ := raw_representative_of_completed_prefix P (G t) (hle _ hA)
  have hBm : MeasurableSet[m] B := hG t _ hB
  have hABc : A =ᵐ[P.completion] B := hAB
  rw [Measure.restrict_congr_set hABc]
  exact (setIntegral_completion_of_measurable P hBm (hL t)).trans
    ((hraw t ht htb.le B hB).trans (setIntegral_completion_of_measurable P hBm (hR t)).symm)

theorem tendsto_setIntegral_Ioc_prod_right {τ Ω : Type} [LinearOrder τ]
    [TopologicalSpace τ] [OrderTopology τ] [FirstCountableTopology τ] [MeasurableSpace τ] [OpensMeasurableSpace τ]
    [MeasurableSpace Ω] (Q : Measure (τ × Ω)) {A : Set Ω} (hA : MeasurableSet A)
    (f : τ × Ω → ℝ) (hf : Integrable f Q) (s b : τ) :
    Tendsto (fun r => ∫ u in Ioc r b ×ˢ A, f u ∂Q) (𝓝[>] s)
      (𝓝 (∫ u in Ioc s b ×ˢ A, f u ∂Q)) := by
  simp_rw [← integral_indicator (measurableSet_Ioc.prod hA)]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
    (.of_forall fun r => hf.aestronglyMeasurable.indicator (measurableSet_Ioc.prod hA))
    (.of_forall fun r => .of_forall fun u => norm_indicator_le_norm_self f u)
    hf.norm ?_
  refine .of_forall fun u => ?_
  by_cases hu : u ∈ Ioc s b ×ˢ A
  · rw [indicator_of_mem hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu.1.1)] with r hr
    exact (indicator_of_mem (show u ∈ Ioc r b ×ˢ A from
      ⟨⟨hr, hu.1.2⟩, hu.2⟩) f).symm
  · rw [indicator_of_notMem hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi s) (a := s)] with r hr
    exact (indicator_of_notMem (fun h : u ∈ Ioc r b ×ˢ A =>
      hu ⟨⟨hr.trans h.1.1, h.1.2⟩, h.2⟩) f).symm

theorem tendsto_setIntegral_Ioc_prod_left {τ Ω : Type} [LinearOrder τ]
    [TopologicalSpace τ] [OrderTopology τ] [FirstCountableTopology τ] [MeasurableSpace τ]
    [OpensMeasurableSpace τ] [MeasurableSpace Ω] (Q : Measure (τ × Ω))
    {A : Set Ω} (hA : MeasurableSet A) (f : τ × Ω → ℝ) (hf : Integrable f Q)
    (s b : τ) (hb : Q (({b} : Set τ) ×ˢ (univ : Set Ω)) = 0) :
    Tendsto (fun r => ∫ u in Ioc s r ×ˢ A, f u ∂Q) (𝓝[<] b)
      (𝓝 (∫ u in Ioc s b ×ˢ A, f u ∂Q)) := by
  simp_rw [← integral_indicator (measurableSet_Ioc.prod hA)]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
    (.of_forall fun r => hf.aestronglyMeasurable.indicator (measurableSet_Ioc.prod hA))
    (.of_forall fun r => .of_forall fun u => norm_indicator_le_norm_self f u)
    hf.norm ?_
  have hne : ∀ᵐ u ∂Q, u.1 ≠ b := by
    filter_upwards [compl_mem_ae_iff.mpr hb] with u hu hEq
    exact hu (show u ∈ ({b} : Set τ) ×ˢ (univ : Set Ω) from
      ⟨mem_singleton_iff.mpr hEq, mem_univ _⟩)
  filter_upwards [hne] with u hu'
  by_cases hu : u ∈ Ioc s b ×ˢ A
  · rw [indicator_of_mem hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_le_of_ne hu.1.2 hu'))] with r hr
    exact (indicator_of_mem (show u ∈ Ioc s r ×ˢ A from
      ⟨⟨hu.1.1, hr.le⟩, hu.2⟩) f).symm
  · rw [indicator_of_notMem hu]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin (s := Iio b) (a := b)] with r hr
    exact (indicator_of_notMem (fun h : u ∈ Ioc s r ×ˢ A =>
      hu ⟨⟨h.1.1, h.1.2.trans (show r < b from hr).le⟩, h.2⟩) f).symm

theorem augmented_rectangle_test_of_raw {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (G : Level → MeasurableSpace Ω)
    (hG : ∀ t, G t ≤ m)
    (clock : Measure Level) [SFinite clock]
    (L : Level → Ω → ℝ) (hL : ∀ t, Measurable (L t))
    (f : Level × Ω → ℝ) (hf : Measurable f)
    (hfi : Integrable f (clock.prod P))
    (hfic : Integrable (fun u : Level × NullMeasurableSpace Ω P => f (u.1, u.2))
      (clock.prod P.completion))
    {s b : Level} (hsb : s < b) {A : Set Ω}
    (hA : MeasurableSet[augmentedPast P G s] A)
    (hraw : ∀ t, s < t → t ≤ b → ∀ B, MeasurableSet[G t] B →
      (∫ ω in B, L t ω ∂P) = ∫ u in Ioc t b ×ˢ B, f u ∂(clock.prod P))
    (hLlim : Tendsto (fun t => ∫ ω in A, L t ω ∂P.completion) (𝓝[>] s)
      (𝓝 (∫ ω in A, L s ω ∂P.completion))) :
    (∫ ω in A, L s ω ∂P.completion) =
      ∫ u in Ioc s b ×ˢ A, f (u.1, u.2) ∂(clock.prod P.completion) := by
  let R (t : Level) (ω : Ω) := ∫ r in Ioc t b, f (r, ω) ∂clock
  have hRm (t : Level) : Measurable (R t) :=
    ((hf.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := clock.restrict (Ioc t b))).measurable
  have hEq {Y : Type} [MeasurableSpace Y] (Q : Measure Y) [SFinite Q]
      (g : Level × Y → ℝ) (hint : Integrable g (clock.prod Q))
      (r : Level) (B : Set Y) :
      (∫ ω in B, ∫ t in Ioc r b, g (t, ω) ∂clock ∂Q) =
        ∫ u in Ioc r b ×ˢ B, g u ∂(clock.prod Q) := by
    rw [← Measure.prod_restrict]
    exact (integral_prod_symm _ (hint.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm
  let : IsFiniteMeasure P.completion := ⟨measure_lt_top P univ⟩
  have hA' : MeasurableSet[@NullMeasurableSpace.instMeasurableSpace Ω m P] A := by
    have hstop : s ≠ 1 := ne_of_lt (hsb.trans_le b.property.2)
    have hle : augmentedPast P G s ≤
        G b ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0} := by
      unfold augmentedPast
      rw [ite_eq_right hstop]
      exact iInf_le (fun r : {r : Level // s < r} =>
        G r.val ⊔ MeasurableSpace.generateFrom {U : Set Ω | P U = 0}) ⟨b, hsb⟩
    exact (sup_le ((hG b).trans le_eventuallyMeasurableSpace)
      (MeasurableSpace.generateFrom_le fun _ hU => NullMeasurableSet.of_null hU)) _
      (hle _ hA)
  have hEqc (r : Level) :
      (∫ ω in A, R r ω ∂P.completion) =
        ∫ u in Ioc r b ×ˢ A, f (u.1, u.2) ∂(clock.prod P.completion) :=
    hEq P.completion _ hfic r A
  have hRlim : Tendsto (fun t => ∫ ω in A, R t ω ∂P.completion) (𝓝[>] s)
      (𝓝 (∫ ω in A, R s ω ∂P.completion)) := by
    simp_rw [hEqc]
    exact tendsto_setIntegral_Ioc_prod_right (clock.prod P.completion) hA'
      (fun u => f (u.1, u.2)) hfic s b
  exact (augmented_interval_test_of_raw P G hG L R hL hRm hsb hA
    (fun t ht htb B hB => (hraw t ht htb B hB).trans (hEq P f hfi t B).symm)
    hLlim hRlim).trans (hEqc s)

end SKUpper
