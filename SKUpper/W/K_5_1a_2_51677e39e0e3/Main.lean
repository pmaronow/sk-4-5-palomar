module
public import SKUpper.Statements.II.VarianceMapTransportParts

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace SKUpper

private theorem geom_rho_pos (D : Trial) (hgeom : VarianceClockGeometry D) : 0 < D.ρ := by
  obtain ⟨hdom, -⟩ := hgeom
  exact (show 0 < D.ρ ∧ (1 : Level) ∉ freeSupport D from hdom).1

private theorem geom_scalar_pos (D : Trial) (hgeom : VarianceClockGeometry D) :
    0 < scalarSpeed D := by
  obtain ⟨-, -, h, -⟩ := hgeom
  exact h

private theorem geom_exists_e (D : Trial) (hgeom : VarianceClockGeometry D) :
    ∃ e : Level ≃ₜ Level, ∀ q, e q = varianceMap D q := by
  obtain ⟨-, -, -, h, -⟩ := hgeom
  exact h

private theorem geom_mono (D : Trial) (hgeom : VarianceClockGeometry D) :
    StrictMono (varianceMap D) := by
  obtain ⟨-, -, -, -, h, -⟩ := hgeom
  exact h

private theorem geom_zero (D : Trial) (hgeom : VarianceClockGeometry D) :
    varianceMap D 0 = 0 := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hgeom
  exact h

private theorem geom_sec (D : Trial) (hgeom : VarianceClockGeometry D) :
    ∀ p q : Level, p < q →
      fieldSpeed D.β D.ρ / scalarSpeed D * ((q : ℝ) - (p : ℝ)) ≤
          (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ∧
        (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hgeom
  exact h

private theorem fieldSpeed_pos (D : Trial) (hgeom : VarianceClockGeometry D) :
    0 < fieldSpeed D.β D.ρ := by
  have hρ : 0 < D.ρ := geom_rho_pos D hgeom
  unfold fieldSpeed
  exact mul_pos (pow_pos D.positiveBeta 2) hρ

private theorem varianceMap_measurable (D : Trial) (hgeom : VarianceClockGeometry D) :
    Measurable (varianceMap D) := by
  obtain ⟨e, he⟩ := geom_exists_e D hgeom
  have hc : (⇑e) = varianceMap D := funext fun q => he q
  rw [← hc]
  exact e.continuous.measurable

private theorem varianceMap_zeroOverlap (D : Trial) (hgeom : VarianceClockGeometry D) :
    varianceMap D QuantitativePaper.zeroOverlap = QuantitativePaper.zeroOverlap := by
  have h0 : (0 : Level) = QuantitativePaper.zeroOverlap := Subtype.ext rfl
  rw [← h0]
  exact geom_zero D hgeom

private theorem varianceMap_gap (D : Trial) (hgeom : VarianceClockGeometry D) :
    ∀ p q : Level, p < q →
      (q : ℝ) - (p : ℝ) ≤
        (scalarSpeed D / fieldSpeed D.β D.ρ) *
          ((varianceMap D q : ℝ) - (varianceMap D p : ℝ)) := by
  intro p q hpq
  have hfield := fieldSpeed_pos D hgeom
  have hspeed := geom_scalar_pos D hgeom
  have h := (geom_sec D hgeom p q hpq).1
  have hmul : (scalarSpeed D / fieldSpeed D.β D.ρ) *
      (fieldSpeed D.β D.ρ / scalarSpeed D) = 1 := by
    have hf0 : fieldSpeed D.β D.ρ ≠ 0 := hfield.ne'
    have hs0 : scalarSpeed D ≠ 0 := hspeed.ne'
    rw [div_mul_div_comm, mul_comm (scalarSpeed D) (fieldSpeed D.β D.ρ),
      div_self (mul_ne_zero hf0 hs0)]
  have hL : 0 ≤ scalarSpeed D / fieldSpeed D.β D.ρ :=
    div_nonneg hspeed.le hfield.le
  calc (q : ℝ) - (p : ℝ)
      = (scalarSpeed D / fieldSpeed D.β D.ρ) *
          ((fieldSpeed D.β D.ρ / scalarSpeed D) * ((q : ℝ) - (p : ℝ))) := by
        rw [← mul_assoc, hmul, one_mul]
    _ ≤ (scalarSpeed D / fieldSpeed D.β D.ρ) *
          ((varianceMap D q : ℝ) - (varianceMap D p : ℝ)) :=
        mul_le_mul_of_nonneg_left h hL

private theorem varianceMap_antilipschitz (D : Trial) (hgeom : VarianceClockGeometry D) :
    AntilipschitzWith (Real.toNNReal (scalarSpeed D / fieldSpeed D.β D.ρ))
      (fun q : Level => (varianceMap D q : ℝ)) := by
  have hfield := fieldSpeed_pos D hgeom
  have hspeed := geom_scalar_pos D hgeom
  have hL : 0 ≤ scalarSpeed D / fieldSpeed D.β D.ρ :=
    div_nonneg hspeed.le hfield.le
  have hgap := varianceMap_gap D hgeom
  have hmono := geom_mono D hgeom
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  simp only [Subtype.dist_eq, Real.dist_eq]
  rw [Real.coe_toNNReal _ hL]
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hg := hgap p q hpq
    have hpq' : (p : ℝ) < (q : ℝ) := Subtype.coe_lt_coe.2 hpq
    have hφ : (varianceMap D p : ℝ) < (varianceMap D q : ℝ) :=
      Subtype.coe_lt_coe.2 (hmono hpq)
    rw [abs_of_neg (sub_neg.2 hpq'), abs_of_neg (sub_neg.2 hφ)]
    calc -((p : ℝ) - (q : ℝ)) = (q : ℝ) - (p : ℝ) := by ring
      _ ≤ _ := hg
      _ = _ := by ring
  · simp
  · have hg := hgap q p hqp
    have hqp' : (q : ℝ) < (p : ℝ) := Subtype.coe_lt_coe.2 hqp
    have hφ : (varianceMap D q : ℝ) < (varianceMap D p : ℝ) :=
      Subtype.coe_lt_coe.2 (hmono hqp)
    rw [abs_of_pos (sub_pos.2 hqp'), abs_of_pos (sub_pos.2 hφ)]
    exact hg

private theorem imageCDF_eq (D : Trial) (hgeom : VarianceClockGeometry D) (q : Level) :
    imageCDF D (varianceMap D q) = cdf D q := by
  have hφm := varianceMap_measurable D hgeom
  have hmono := geom_mono D hgeom
  have hset : varianceMap D ⁻¹' {t : Level | (t : ℝ) ≤ (varianceMap D q : ℝ)} =
      {t : Level | (t : ℝ) ≤ (q : ℝ)} := by
    ext t
    exact hmono.le_iff_le
  have hms : MeasurableSet {t : Level | (t : ℝ) ≤ (varianceMap D q : ℝ)} :=
    measurable_subtype_coe measurableSet_Iic
  show ENNReal.toReal (Measure.map (varianceMap D) (D.profile.val : Measure Level)
      {t : Level | (t : ℝ) ≤ (varianceMap D q : ℝ)}) =
    ENNReal.toReal ((D.profile.val : Measure Level) {t : Level | (t : ℝ) ≤ (q : ℝ)})
  rw [Measure.map_apply hφm hms, hset]

private theorem imageFree_Iic (D : Trial) (hgeom : VarianceClockGeometry D) (q : Level) :
    imageFreeMeasure D (Iic (varianceMap D q)) = freeMeasure D (Iic q) := by
  have hφm := varianceMap_measurable D hgeom
  have hmono := geom_mono D hgeom
  have hset : varianceMap D ⁻¹' Iic (varianceMap D q) = Iic q := by
    ext t
    exact hmono.le_iff_le
  show Measure.map (varianceMap D) (freeMeasure D) (Iic (varianceMap D q)) =
    freeMeasure D (Iic q)
  rw [Measure.map_apply hφm measurableSet_Iic, hset]

private theorem imageFree_Iio (D : Trial) (hgeom : VarianceClockGeometry D) (q : Level) :
    imageFreeMeasure D (Iio (varianceMap D q)) = freeMeasure D (Iio q) := by
  have hφm := varianceMap_measurable D hgeom
  have hmono := geom_mono D hgeom
  have hset : varianceMap D ⁻¹' Iio (varianceMap D q) = Iio q := by
    ext t
    exact hmono.lt_iff_lt
  show Measure.map (varianceMap D) (freeMeasure D) (Iio (varianceMap D q)) =
    freeMeasure D (Iio q)
  rw [Measure.map_apply hφm measurableSet_Iio, hset]

private theorem imageProfile_mem_floor (D : Trial) (hgeom : VarianceClockGeometry D) :
    imageProfile D ∈ QuantitativePaper.scalarFloor D.s := by
  have hz : varianceMap D 0 = 0 := geom_zero D hgeom
  have h0 : Paper.parisiCDF (imageProfile D) 0 = cdf D 0 := by
    have h := imageCDF_eq D hgeom 0
    rw [hz] at h
    exact h
  rw [QuantitativePaper.mem_scalarFloor_iff, QuantitativePaper.zeroMass_eq_parisiCDF_zero, h0]
  exact QuantitativePaper.scalarFloor_cdf_lower D.profile.property (show (0 : ℝ) ≤ 0 from le_rfl)

private theorem image_decomp (D : Trial) (hgeom : VarianceClockGeometry D) :
    ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap + imageFreeMeasure D =
      (imageProfile D : Measure Level) := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hroot := QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs
    D.profile.property
  have hφm := varianceMap_measurable D hgeom
  have h := congrArg (Measure.map (varianceMap D)) hroot
  rw [Measure.map_add _ _ hφm, Measure.map_smul _ hφm.aemeasurable,
    Measure.map_dirac' hφm, varianceMap_zeroOverlap D hgeom] at h
  exact h

private theorem imageFree_eq_parisi (D : Trial) (hgeom : VarianceClockGeometry D) :
    imageFreeMeasure D = QuantitativeFollowup.parisiFreeMeasure (imageProfile D) D.s := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hdec := image_decomp D hgeom
  have hroot' := QuantitativeFollowup.root_add_parisiFreeMeasure (imageProfile D) D.s hs
    (imageProfile_mem_floor D hgeom)
  apply Measure.ext
  intro A _
  have h1 := congrArg (fun μ : Measure Level => μ A) hdec
  have h2 := congrArg (fun μ : Measure Level => μ A) hroot'
  simp only [Measure.add_apply] at h1 h2
  have hfin : (ENNReal.ofReal D.s • Measure.dirac QuantitativePaper.zeroOverlap) A ≠ ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
  exact (ENNReal.add_right_inj hfin).1 (h1.trans h2.symm)

private theorem imageFree_atom (D : Trial) (hgeom : VarianceClockGeometry D)
    (hfree : ∀ q : Level, freeMeasure D {q} = 0) :
    ∀ q : Level, imageFreeMeasure D {q} = 0 := by
  have hφm := varianceMap_measurable D hgeom
  have hmono := geom_mono D hgeom
  obtain ⟨e, he⟩ := geom_exists_e D hgeom
  intro q
  have hsurj : ∃ p : Level, varianceMap D p = q :=
    ⟨e.symm q, by rw [← he]; exact e.apply_symm_apply q⟩
  obtain ⟨p, hp⟩ := hsurj
  show Measure.map (varianceMap D) (freeMeasure D) {q} = 0
  rw [Measure.map_apply hφm (measurableSet_singleton q)]
  refine measure_mono_null ?_ (hfree p)
  intro x hx
  have hx' : varianceMap D x = q := hx
  show x = p
  exact hmono.injective (hx'.trans hp.symm)

private theorem parisiCDF_continuousOn_of_decomp (μ : Paper.ParisiMeasure) (s : ℝ)
    (ν : Measure Level)
    (hdecomp : ENNReal.ofReal s • Measure.dirac QuantitativePaper.zeroOverlap + ν =
      (μ : Measure Level))
    (hatom : ∀ q : Level, ν {q} = 0) :
    ContinuousOn (fun x : ℝ => Paper.parisiCDF μ x) (Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure ((μ : Measure Level).map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  obtain ⟨F, hFdef⟩ : ∃ F : StieltjesFunction ℝ,
      F = ProbabilityTheory.cdf ((μ : Measure Level).map Subtype.val) := ⟨_, rfl⟩
  have hF : ∀ x : ℝ, Paper.parisiCDF μ x = F x := by
    intro x
    rw [hFdef, ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.map_apply measurable_subtype_coe measurableSet_Iic]
    rfl
  have hmeasF : F.measure = (μ : Measure Level).map Subtype.val := by
    rw [hFdef]
    exact ProbabilityTheory.measure_cdf _
  have hfun : (fun x : ℝ => Paper.parisiCDF μ x) = ⇑F := funext hF
  rw [hfun]
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · subst h0
    exact (F.right_continuous 0).mono (fun y hy => hy.1)
  · obtain ⟨q, hq⟩ : ∃ q : Level, (q : ℝ) = x := ⟨⟨x, hx⟩, rfl⟩
    have hzq : QuantitativePaper.zeroOverlap ≠ q := by
      intro h
      have h' : (0 : ℝ) = (q : ℝ) := congrArg Subtype.val h
      rw [hq] at h'
      linarith
    have hm0 : ((μ : Measure Level).map Subtype.val) {x} = 0 := by
      rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
      have hpre : (Subtype.val ⁻¹' ({x} : Set ℝ) : Set Level) = {q} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hy
          exact Subtype.ext (hy.trans hq.symm)
        · intro hy
          rw [hy, hq]
      rw [hpre, ← hdecomp, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hatom q,
        add_zero]
      simp [Measure.dirac_apply' QuantitativePaper.zeroOverlap (measurableSet_singleton q), hzq]
    have hm0' : F.measure {x} = 0 := by
      rw [hmeasF]
      exact hm0
    have hjump := F.measure_singleton x
    rw [hm0'] at hjump
    have hsub : F x - Function.leftLim F x ≤ 0 := ENNReal.ofReal_eq_zero.mp hjump.symm
    have hleftEq : Function.leftLim F x = F x := by
      have h1 : Function.leftLim F x ≤ F x := F.mono.leftLim_le (le_refl x)
      have h2 : F x ≤ Function.leftLim F x := by linarith
      exact le_antisymm h1 h2
    have hleft : ContinuousWithinAt F (Iio x) x :=
      (Monotone.continuousWithinAt_Iio_iff_leftLim_eq F.mono).2 hleftEq
    have hright : ContinuousWithinAt F (Ioi x) x :=
      (F.right_continuous x).mono Ioi_subset_Ici_self
    exact (continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩).continuousWithinAt

private theorem cont_cdf (D : Trial)
    (hfree : ∀ q : Level, freeMeasure D {q} = 0) :
    Continuous (fun q : Level => cdf D q) := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hroot := QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs
    D.profile.property
  exact continuousOn_iff_continuous_domRestrict.1
    (parisiCDF_continuousOn_of_decomp D.profile.val D.s (freeMeasure D) hroot hfree)

private theorem cont_imageCDF (D : Trial) (hgeom : VarianceClockGeometry D)
    (hfree : ∀ q : Level, freeMeasure D {q} = 0) :
    Continuous (fun p : Level => imageCDF D p) :=
  continuousOn_iff_continuous_domRestrict.1
    (parisiCDF_continuousOn_of_decomp (imageProfile D) D.s (imageFreeMeasure D)
      (image_decomp D hgeom) (imageFree_atom D hgeom hfree))

private theorem map_free_density (D : Trial) (hgeom : VarianceClockGeometry D) (C : ℝ≥0)
    (hbound : Measure.map Subtype.val (freeMeasure D) ≤
      (C : ℝ≥0∞) • (volume : Measure ℝ)) :
    Measure.map Subtype.val (imageFreeMeasure D) ≤
      ENNReal.ofReal ((C : ℝ) * (scalarSpeed D / fieldSpeed D.β D.ρ)) • (volume : Measure ℝ) := by
  have hφm := varianceMap_measurable D hgeom
  have hanti := varianceMap_antilipschitz D hgeom
  have hF : Measurable (fun q : Level => (varianceMap D q : ℝ)) :=
    continuous_subtype_val.measurable.comp hφm
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨A, hA⟩ : ∃ A : Set Level, A = (fun q : Level => (varianceMap D q : ℝ)) ⁻¹' s :=
    ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact hF hs
  have hBm : MeasurableSet (Subtype.val '' A) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hAm
  have hLHS : (Measure.map Subtype.val (imageFreeMeasure D)) s = freeMeasure D A := by
    rw [Measure.map_apply measurable_subtype_coe hs, imageFreeMeasure,
      Measure.map_apply hφm (measurable_subtype_coe hs), hA]
    rfl
  have hRHS : Measure.map Subtype.val (freeMeasure D) (Subtype.val '' A) = freeMeasure D A := by
    rw [Measure.map_apply measurable_subtype_coe hBm]
    congr 1
    exact Set.preimage_image_eq A Subtype.val_injective
  have hvol : volume (Subtype.val '' A) ≤
      ((Real.toNNReal (scalarSpeed D / fieldSpeed D.β D.ρ) : ℝ≥0) : ℝ≥0∞) * volume s := by
    calc volume (Subtype.val '' A)
        = Measure.hausdorffMeasure (1 : ℝ) (Subtype.val '' A) := by
          rw [hausdorffMeasure_real]
      _ = Measure.hausdorffMeasure (1 : ℝ) A :=
          isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one) A
      _ ≤ ((Real.toNNReal (scalarSpeed D / fieldSpeed D.β D.ρ) : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) *
          Measure.hausdorffMeasure (1 : ℝ) s := by
          rw [hA]
          exact hanti.hausdorffMeasure_preimage_le zero_le_one s
      _ = ((Real.toNNReal (scalarSpeed D / fieldSpeed D.β D.ρ) : ℝ≥0) : ℝ≥0∞) * volume s := by
          rw [ENNReal.rpow_one, hausdorffMeasure_real]
  have hdom := Measure.le_iff.1 hbound (Subtype.val '' A) hBm
  rw [hRHS, Measure.smul_apply, smul_eq_mul] at hdom
  rw [Measure.smul_apply, smul_eq_mul, hLHS]
  have hL : 0 ≤ scalarSpeed D / fieldSpeed D.β D.ρ :=
    div_nonneg (geom_scalar_pos D hgeom).le (fieldSpeed_pos D hgeom).le
  calc freeMeasure D A
      ≤ (C : ℝ≥0∞) * volume (Subtype.val '' A) := hdom
    _ ≤ (C : ℝ≥0∞) * (((Real.toNNReal (scalarSpeed D / fieldSpeed D.β D.ρ) : ℝ≥0) : ℝ≥0∞) *
          volume s) := mul_le_mul_of_nonneg_left hvol zero_le
    _ = ENNReal.ofReal ((C : ℝ) * (scalarSpeed D / fieldSpeed D.β D.ρ)) * volume s := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
        exact (mul_assoc _ _ _).symm

theorem varianceMapTransportWholeProfileTransport_of_deps :
    VarianceMapTransportWholeProfileTransportStatement := by
  intro D hgeom hfree
  unfold VarianceClockMassTransport
  refine ⟨fun q => ⟨imageCDF_eq D hgeom q, imageFree_Iic D hgeom q, imageFree_Iio D hgeom q⟩,
    imageProfile_mem_floor D hgeom, imageFree_eq_parisi D hgeom, cont_cdf D hfree,
    cont_imageCDF D hgeom hfree, imageFree_atom D hgeom hfree,
    fun C hC => map_free_density D hgeom C hC⟩

end SKUpper
