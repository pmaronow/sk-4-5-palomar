module
public import SKUpper.Statements.IV.CurvatureCutsParts

noncomputable section

open MeasureTheory Set Filter Function
open scoped BigOperators ENNReal Topology

namespace SKUpper

private def cutSpan (s : Set ℝ) : ℝ := sSup s - sInf s

private theorem cutSpan_nonneg {s : Set ℝ} (hl : BddBelow s) (hu : BddAbove s) :
    0 ≤ cutSpan s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [cutSpan]
  · exact sub_nonneg.mpr (csInf_le_csSup hs hl hu)

private theorem cutSpan_le {s : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ d) : cutSpan s ≤ d := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [cutSpan] using hd
  · apply sub_le_iff_le_add.mpr
    apply csSup_le hs
    intro x hx
    have hx' : x - d ≤ sInf s := le_csInf hs fun y hy => by
      linarith [(le_abs_self (x - y)).trans (h x hx y hy)]
    linarith

private theorem levelImage_bounds (A : Set Level) :
    BddBelow ((fun p : Level => (p : ℝ)) '' A) ∧
    BddAbove ((fun p : Level => (p : ℝ)) '' A) :=
  ⟨⟨0, by rintro _ ⟨p, -, rfl⟩; exact p.property.1⟩,
   ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.property.2⟩⟩

private theorem intervalParts_ordered {A B : Set Level}
    (hA : IsIntervalPart A) (hB : IsIntervalPart B) (hAB : Disjoint A B) :
    (∀ x ∈ A, ∀ y ∈ B, x ≤ y) ∨ (∀ y ∈ B, ∀ x ∈ A, y ≤ x) := by
  by_cases h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y
  · exact Or.inl h
  · push Not at h
    obtain ⟨x, hx, y, hy, hyx⟩ := h
    right
    intro b hb a ha
    by_contra! hab
    by_cases hay : a ≤ y
    · exact Set.disjoint_left.mp hAB (hA a ha x hx ⟨hay, hyx.le⟩) hy
    · exact Set.disjoint_left.mp hAB ha (hB y hy b hb ⟨(lt_of_not_ge hay).le, hab.le⟩)

private theorem sum_cutSpan_le {ι : Type*} [Fintype ι] (A : ι → Set Level)
    (hA : ∀ j, IsIntervalPart (A j)) (hd : Pairwise (Disjoint on A))
    {I : Set Level} (hAI : ∀ j, A j ⊆ I) {F : Level → ℝ} (hF : MonotoneOn F I)
    {l r : ℝ} (hlr : l ≤ r) (hbound : ∀ p ∈ I, F p ∈ Icc l r) :
    (∑ j, cutSpan (F '' A j)) ≤ r - l := by
  let s := fun j => F '' A j
  let O := fun j => Ioo (sInf (s j)) (sSup (s j))
  have hs : ∀ j, s j ⊆ Icc l r := fun j => by
    rintro _ ⟨p, hp, rfl⟩
    exact hbound p (hAI j hp)
  have hl : ∀ j, BddBelow (s j) := fun j => bddBelow_Icc.mono (hs j)
  have hu : ∀ j, BddAbove (s j) := fun j => bddAbove_Icc.mono (hs j)
  have hV : ∀ j, volume.real (O j) = cutSpan (s j) := fun j =>
    Real.volume_real_Ioo_of_le (sub_nonneg.mp (cutSpan_nonneg (hl j) (hu j)))
  have hdO : Pairwise (Disjoint on O) := by
    intro j k hjk
    rcases (s j).eq_empty_or_nonempty with hj | hj
    · simp [O, hj]
    rcases (s k).eq_empty_or_nonempty with hk | hk
    · simp [O, hk]
    have sep {a b : ι} (ha : (s a).Nonempty) (hb : (s b).Nonempty)
        (hab : ∀ p ∈ A a, ∀ q ∈ A b, p ≤ q) : Disjoint (O a) (O b) := by
      have hle : sSup (s a) ≤ sInf (s b) := by
        apply csSup_le ha
        rintro _ ⟨p, hp, rfl⟩
        apply le_csInf hb
        rintro _ ⟨q, hq, rfl⟩
        exact hF (hAI a hp) (hAI b hq) (hab p hp q hq)
      exact Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hle) (hx.2.trans' hy.1)
    exact (intervalParts_ordered (hA j) (hA k) (hd hjk)).elim (sep hj hk)
      (fun h => (sep hk hj h).symm)
  have hsub : (⋃ j, O j) ⊆ Ioo l r := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rcases (s j).eq_empty_or_nonempty with h | h
    · simp [O, h] at hj
    exact ⟨(le_csInf h fun y hy => (hs j hy).1).trans_lt hj.1,
      hj.2.trans_le (csSup_le h fun y hy => (hs j hy).2)⟩
  calc
    (∑ j, cutSpan (F '' A j)) = volume.real (⋃ j, O j) := by
      rw [measureReal_iUnion_fintype hdO (fun _ => measurableSet_Ioo)
        (fun _ => by simp [O, Real.volume_Ioo])]
      exact Finset.sum_congr rfl fun j _ => (hV j).symm
    _ ≤ volume.real (Ioo l r) := measureReal_mono hsub (by simp [Real.volume_Ioo])
    _ = r - l := Real.volume_real_Ioo_of_le hlr

private theorem cumulativeVariation_bounds (P : Level → ℝ)
    (hP : eVariationOn P univ < ⊤) :
    let F := fun p : Level => (eVariationOn P (Iic p)).toReal
    Monotone F ∧ (∀ p, F p ∈ Icc 0 (eVariationOn P univ).toReal) ∧
      ∀ x y : Level, x ≤ y → |P x - P y| ≤ F y - F x := by
  intro F
  have hfin (A : Set Level) : eVariationOn P A ≠ ⊤ :=
    ne_top_of_le_ne_top hP.ne (eVariationOn.mono P (subset_univ A))
  refine ⟨fun x y hxy => ENNReal.toReal_mono (hfin _) (eVariationOn.mono P (Iic_subset_Iic.mpr hxy)),
    fun p => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hP.ne
      (eVariationOn.mono P (subset_univ (Iic p)))⟩, ?_⟩
  intro x y hxy
  have hadd : eVariationOn P (Iic x) + eVariationOn P (Icc x y) ≤ eVariationOn P (Iic y) :=
    (eVariationOn.add_le_union P (fun _ ha _ hb => ha.trans hb.1)).trans
      (eVariationOn.mono P (union_subset (Iic_subset_Iic.mpr hxy) Icc_subset_Iic_self))
  have hsum := ENNReal.toReal_mono (hfin _) hadd
  rw [ENNReal.toReal_add (hfin _) (hfin _)] at hsum
  have hdist := ENNReal.toReal_mono (hfin (Icc x y))
    (eVariationOn.edist_le P (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy))
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at hdist
  exact hdist.trans (le_sub_iff_add_le.mpr (by simpa [F, add_comm] using hsum))

private theorem sum_oscillation_le {ι : Type*} [Fintype ι] (A : ι → Set Level)
    (hA : ∀ j, IsIntervalPart (A j)) (hd : Pairwise (Disjoint on A))
    (P : Level → ℝ) (hP : eVariationOn P univ < ⊤) :
    (∀ j, 0 ≤ scalarPrimitiveOscillation P (A j)) ∧
    (∑ j, scalarPrimitiveOscillation P (A j)) ≤ (eVariationOn P univ).toReal := by
  let F := fun p : Level => (eVariationOn P (Iic p)).toReal
  obtain ⟨hm, hb, hv⟩ := cumulativeVariation_bounds P hP
  have hs (j : ι) : F '' A j ⊆ Icc 0 (eVariationOn P univ).toReal := by
    rintro _ ⟨p, -, rfl⟩
    exact hb p
  have hl (j : ι) := bddBelow_Icc.mono (hs j)
  have hu (j : ι) := bddAbove_Icc.mono (hs j)
  have hub (j : ι) :
      ∀ t ∈ ({0} ∪ {r | ∃ x ∈ A j, ∃ y ∈ A j, r = |P x - P y|} : Set ℝ),
        t ≤ cutSpan (F '' A j) := by
    rintro t (ht | ⟨x, hx, y, hy, rfl⟩)
    · rw [mem_singleton_iff.mp ht]
      exact cutSpan_nonneg (hl j) (hu j)
    have hdir (a b : Level) (ha : a ∈ A j) (hb' : b ∈ A j) (hab : a ≤ b) :
        |P a - P b| ≤ cutSpan (F '' A j) :=
      (hv a b hab).trans (sub_le_sub (le_csSup (hu j) (mem_image_of_mem F hb'))
        (csInf_le (hl j) (mem_image_of_mem F ha)))
    exact (le_total x y).elim (hdir x y hx hy) (fun h => by
      rw [abs_sub_comm]
      exact hdir y x hy hx h)
  refine ⟨fun j => le_csSup ⟨_, hub j⟩ (mem_union_left _ (mem_singleton _)), ?_⟩
  refine (Finset.sum_le_sum fun j _ => csSup_le ⟨0, mem_union_left _ (mem_singleton _)⟩
    (hub j)).trans ?_
  simpa only [sub_zero] using
    sum_cutSpan_le A hA hd (fun j => subset_univ (A j)) (hm.monotoneOn univ)
      ENNReal.toReal_nonneg (fun p _ => hb p)

private theorem nearVariation_le {D : Trial} {I : Set Level} {C v : ℝ}
    (hI : ScalarNearCurvatureOn D I C v) {p : Level} (hp : p ∈ I) :
    nearVariation D I p ≤ C * v := by
  let s := (fun q : Level => (q : ℝ)) '' I
  have hs : s.Nonempty := ⟨(p : ℝ), mem_image_of_mem _ hp⟩
  have hinf : sInf s ∈ closure s := csInf_mem_closure hs (levelImage_bounds I).1
  have hsub : {x : Level | sInf s ≤ (x : ℝ) ∧ x ≤ p} ⊆ closure I := by
    intro x hx
    change sInf s ≤ (x : ℝ) ∧ x ≤ p at hx
    rcases hx.1.eq_or_lt with heq | hlt
    · rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      change (x : ℝ) ∈ closure s
      rwa [← heq]
    · obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := exists_lt_of_csInf_lt hs hlt
      exact subset_closure (hI.2.1 y hy p hp ⟨hyx.le, hx.2⟩)
  have hv := ENNReal.toReal_mono hI.2.2.2.2.1.ne (eVariationOn.mono (rightCurvature D) hsub)
  have hP := hI.2.2.2.2.2.1 p (subset_closure hp)
  have heq : {y : ℝ | ∃ q ∈ I, (q : ℝ) = y} = s := rfl
  unfold nearVariation
  rw [heq]
  exact hv.trans (by linarith [abs_nonneg (rightCurvature D p)])

private theorem variationCell_index_unique {D : Trial} {I : Set Level} {b : ℝ}
    (hb : 0 < b) {j k : ℕ} {p : Level}
    (hj : p ∈ variationCell D I b j) (hk : p ∈ variationCell D I b k) : j = k := by
  have hle {a c : ℕ} (ha : p ∈ variationCell D I b a)
      (hc : p ∈ variationCell D I b c) : c ≤ a := by
    by_contra! h
    have hc' : ((a + 1 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hc' (by positivity)))
      (hc.2.1.trans_lt ha.2.2)
  exact (hle hk hj).antisymm (hle hj hk)

private theorem physicalInterior_measurable : MeasurableSet (physicalInterior : Set Level) :=
  measurable_subtype_coe measurableSet_Ioo

private theorem testMeasure_mono (D : Trial) {A B : Set Level} (h : A ⊆ B) :
    scalarTestMeasure D A ≤ scalarTestMeasure D B :=
  Measure.restrict_mono (inter_subset_inter_left _ (preimage_mono h)) le_rfl

private theorem testMeasure_band_le {D : Trial} {i : ℕ} {far : ℝ}
    (hm : Function.Injective (varianceMap D)) {A : Set Level} (hA : A ⊆ scalarNearBand D i far) :
    scalarTestMeasure D A ≤ (freeMeasure D).restrict (cdfBand D i) := by
  apply Measure.restrict_mono ?_ le_rfl
  intro q hq
  obtain ⟨r, hr, heq⟩ := hA hq.1
  exact (hm heq) ▸ hr.1

private theorem testMeasure_iUnion {ι : Type*} [Fintype ι] (D : Trial)
    (hmap : Measurable (varianceMap D)) (A : ι → Set Level)
    (hm : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Disjoint on A)) :
    scalarTestMeasure D (⋃ j, A j) = ∑ j, scalarTestMeasure D (A j) := by
  unfold scalarTestMeasure
  rw [preimage_iUnion, iUnion_inter]
  rw [Measure.restrict_iUnion, Measure.sum_fintype]
  · intro j k hjk
    exact (hd hjk).preimage (varianceMap D) |>.mono inter_subset_left inter_subset_left
  · exact fun j => ((hm j).preimage hmap).inter physicalInterior_measurable

private theorem testMeasure_union (D : Trial) (hmap : Measurable (varianceMap D))
    {A B : Set Level} (hB : MeasurableSet B) (hd : Disjoint A B) :
    scalarTestMeasure D (A ∪ B) = scalarTestMeasure D A + scalarTestMeasure D B := by
  unfold scalarTestMeasure
  rw [preimage_union, union_inter_distrib_right, Measure.restrict_union]
  · exact (hd.preimage _).mono inter_subset_left inter_subset_left
  · exact (hB.preimage hmap).inter physicalInterior_measurable

private theorem testMeasure_sum_mass {ι : Type*} [Fintype ι] (D : Trial)
    (hmap : Measurable (varianceMap D)) (A : ι → Set Level)
    (hm : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Disjoint on A)) :
    (scalarTestMeasure D (⋃ j, A j)).real univ =
      ∑ j, (scalarTestMeasure D (A j)).real univ := by
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  rw [testMeasure_iUnion D hmap A hm hd]
  simp only [Measure.real, Measure.finsetSum_apply]
  exact ENNReal.toReal_sum fun j _ => by
    unfold scalarTestMeasure
    exact measure_ne_top _ _

private theorem testError_integrable (D : Trial) (hρ : 0 < D.ρ)
    (hmap : Measurable (varianceMap D)) (P : Level → ℝ) (hP : Measurable P)
    (hbP : BddAbove (range fun p => |P p|)) :
    Integrable (fun q => |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)|)
      (freeMeasure D) := by
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hfield : 0 < fieldSpeed D.β D.ρ :=
    mul_pos (pow_pos D.positiveBeta _) hρ
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hinc : 0 ≤ incidentVariance D := by unfold incidentVariance; positivity
  have hs : 0 < scalarSpeed D := add_pos_of_pos_of_nonneg hfield hinc
  have hcont : Continuous (scalarDisplacement D) := by
    refine Continuous.sub ?_ continuous_subtype_val
    exact (FRSB.continuousOn_Gamma _ (Real.sqrt_pos.mpr hs).ne' _).comp_continuous
      continuous_subtype_val (fun p => p.property)
  obtain ⟨u, hu⟩ := (isCompact_range hcont.abs).bddAbove
  obtain ⟨w, hw⟩ := hbP
  refine (integrable_const (u + w)).mono' (((hcont.measurable.comp hmap).sub
    (hP.comp hmap)).abs.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (abs_sub _ _).trans (add_le_add (hu (mem_range_self _)) (hw (mem_range_self _)))

private theorem price_cutFamily {ι : Type*} [Fintype ι] {D : Trial} {i : ℕ}
    {C k far : ℝ} (hC : 0 ≤ C) (hM : 0 < clockMass D.N D.β D.ρ) (hv : 0 < bandValue D.s i)
    (hprice : IntervalFamilyPriceOn D i C k) (hmap : Function.Injective (varianceMap D))
    (hmeas : Measurable (varianceMap D))
    (A : ι → Set Level) (hA : ∀ j, A j ⊆ scalarNearBand D i far) :
    let M := clockMass D.N D.β D.ρ
    let v := bandValue D.s i
    let l := ∑ j, cutSpan ((fun p : Level => (p : ℝ)) '' A j)
    let a := ∑ j, (scalarTestMeasure D (A j)).real univ
    (∑ j, integratedVariance D (scalarTestMeasure D (A j))) ≤
      C * logSize D.N ^ k *
        ((Fintype.card ι : ℝ)/(M*v) + (M*v)^(-(2/3 : ℝ))*l^(2/3 : ℝ)*a^(1/3 : ℝ)) := by
  classical
  intro M v l a
  let f := (Fintype.equivFin ι).symm
  let s := fun j => (fun p : Level => (p : ℝ)) '' A (f j)
  let μ := fun j => scalarTestMeasure D (A (f j))
  have h := (hprice .scalar _ μ (fun j => sInf (s j)) (fun j => sSup (s j))
    (fun j => by
      have hbd := levelImage_bounds (A (f j))
      refine ⟨sub_nonneg.mp (cutSpan_nonneg hbd.1 hbd.2), testMeasure_band_le hmap (hA _), ?_⟩
      unfold μ scalarTestMeasure
      have hc : MeasurableSet (BandIntervalAxis.coordinate D .scalar ⁻¹' Icc (sInf (s j)) (sSup (s j))) :=
        (measurable_subtype_coe.comp hmeas) measurableSet_Icc
      rw [Measure.restrict_restrict hc, inter_eq_right.mpr]
      intro q hq
      have hmem : (varianceMap D q : ℝ) ∈ s j := mem_image_of_mem _ hq.1
      exact ⟨csInf_le hbd.1 hmem, le_csSup hbd.2 hmem⟩)).2
  dsimp only at h
  have hn : ((Finset.univ.filter fun j => μ j ≠ 0).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Finset.card_filter_le (s := Finset.univ) (fun j => μ j ≠ 0)).trans
      (by simp : (Finset.univ : Finset (Fin (Fintype.card ι))).card ≤ Fintype.card ι)
  refine (show (∑ j, integratedVariance D (scalarTestMeasure D (A j))) =
      (∑ j, integratedVariance D (μ j)) from (f.sum_comp _).symm).le.trans ?_
  refine h.trans ?_
  have hl : (∑ j, (sSup (s j) - sInf (s j))) = l :=
    f.sum_comp (fun j => cutSpan ((fun p : Level => (p : ℝ)) '' A j))
  have ha : (∑ j, (μ j).real univ) = a :=
    f.sum_comp (fun j => (scalarTestMeasure D (A j)).real univ)
  rw [hl, ha]
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) D.N])
    linarith
  gcongr

private theorem normalize_price_power {M v L a : ℝ}
    (hM : 0 ≤ M) (hv : 0 ≤ v) (hL : 0 ≤ L) (ha : 0 ≤ a) :
    (M*v)^(-(2/3 : ℝ))*L^(2/3 : ℝ)*a^(1/3 : ℝ) =
      M^(-(2/3 : ℝ))*((L/v)^2*a)^(1/3 : ℝ) := by
  have hpow : ((L/v)^2)^(1/3 : ℝ) = L^(2/3 : ℝ)*v^(-(2/3 : ℝ)) := by
    rw [← Real.rpow_natCast_mul (div_nonneg hL hv) 2,
      show ((2 : ℕ) : ℝ) * (1/3) = 2/3 by norm_num, Real.div_rpow hL hv,
      Real.rpow_neg hv, div_eq_mul_inv]
  rw [Real.mul_rpow hM hv, Real.mul_rpow (sq_nonneg _) ha, hpow]
  ring

private theorem third_pow_cube {x : ℝ} (hx : 0 ≤ x) : (x^3)^(1/3 : ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx 3, show ((3 : ℕ) : ℝ)*(1/3) = 1 by norm_num, Real.rpow_one]

private theorem third_pow_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^(1/3 : ℝ) ≤ x^(1/3 : ℝ) + y^(1/3 : ℝ) := by
  let u := x^(1/3 : ℝ)
  let w := y^(1/3 : ℝ)
  have hu : 0 ≤ u := Real.rpow_nonneg hx _
  have hw : 0 ≤ w := Real.rpow_nonneg hy _
  have hcu (z : ℝ) (hz : 0 ≤ z) : (z^(1/3 : ℝ))^3 = z := by
    rw [← Real.rpow_mul_natCast hz, show (1/3 : ℝ)*((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have h : x+y ≤ (u+w)^3 := by
    nlinarith only [hcu x hx, hcu y hy, mul_nonneg (sq_nonneg u) hw, mul_nonneg hu (sq_nonneg w)]
  exact (Real.rpow_le_rpow (add_nonneg hx hy) h (by norm_num)).trans_eq
    (third_pow_cube (add_nonneg hu hw))

private theorem balanced_price_bound {M v b d n η X K L U a m : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hb : 0 < b) (hd : 1 ≤ d)
    (hn : 0 ≤ n) (hη : 0 ≤ η) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hU : 0 ≤ U) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hηX : η = X*b^3/v) (hnv : n ≤ d*v/b)
    (hL2 : L^2 ≤ n*(8*(2*η*n+K)/(3*b))) (hUv : U ≤ d*v)
    (hav : a ≤ 2*v) (hmX : m ≤ X) :
    (n/(M*v) + (M*v)^(-(2/3 : ℝ))*L^(2/3 : ℝ)*a^(1/3 : ℝ)) +
      (2*n/(M*v) + (M*v)^(-(2/3 : ℝ))*U^(2/3 : ℝ)*m^(1/3 : ℝ)) ≤
    5*d*((M*b)⁻¹ + M^(-(2/3 : ℝ))*(X^(1/3 : ℝ) + (K/b^2)^(1/3 : ℝ))) := by
  have hd0 : 0 ≤ d := by linarith
  have hd2 : d^2 ≤ d^3 := by nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd)]
  have hd1 : d ≤ d^2 := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd)]
  have hull :
      (L/v)^2*a ≤ (4*d)^3*(X+K/b^2) := by
    calc
      (L/v)^2*a ≤ (L/v)^2*(2*v) := by gcongr
      _ = (2/v)*L^2 := by field_simp
      _ ≤ (2/v)*((d*v/b)*(8*(2*η*(d*v/b)+K)/(3*b))) := by
        apply mul_le_mul_of_nonneg_left (hL2.trans ?_) (by positivity)
        gcongr
      _ = (32/3)*d^2*X + (16/3)*d*(K/b^2) := by
        rw [hηX]
        field_simp
        ring
      _ ≤ (4*d)^3*X + (4*d)^3*(K/b^2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (by nlinarith only [hd2, sq_nonneg d]) hX)
          (mul_le_mul_of_nonneg_right (by nlinarith only [hd1, hd2, hd0]) (by positivity))
      _ = _ := by ring
  have hH : ((L/v)^2*a)^(1/3 : ℝ) ≤
      4*d*(X^(1/3 : ℝ) + (K/b^2)^(1/3 : ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) hull (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), third_pow_cube (by positivity)]
    gcongr
    exact third_pow_add_le hX (by positivity)
  have outside : (U/v)^2*m ≤ d^3*X := by
    have hUd : U/v ≤ d := (div_le_iff₀ hv).2 hUv
    calc
      (U/v)^2*m ≤ d^2*X := by gcongr
      _ ≤ d^3*X := mul_le_mul_of_nonneg_right hd2 hX
  have hO : ((U/v)^2*m)^(1/3 : ℝ) ≤ d*X^(1/3 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) outside (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hX, third_pow_cube hd0]
  have hcount : n/(M*v) ≤ d*(M*b)⁻¹ := by
    calc
      n/(M*v) ≤ (d*v/b)/(M*v) := by gcongr
      _ = _ := by field_simp
  rw [normalize_price_power hM.le hv.le hL ha, normalize_price_power hM.le hv.le hU hm]
  let Y := X^(1/3 : ℝ) + (K/b^2)^(1/3 : ℝ)
  let p := M^(-(2/3 : ℝ))
  have hxy : X^(1/3 : ℝ) ≤ Y := le_add_of_nonneg_right (by positivity)
  have hR : 0 ≤ (M*b)⁻¹ := by positivity
  have hp : 0 ≤ p := Real.rpow_nonneg hM.le _
  change n/(M*v) + p*((L/v)^2*a)^(1/3 : ℝ) +
      (2*n/(M*v) + p*((U/v)^2*m)^(1/3 : ℝ)) ≤ 5*d*((M*b)⁻¹ + p*Y)
  calc
    _ = 3*(n/(M*v)) + p*(((L/v)^2*a)^(1/3 : ℝ) + ((U/v)^2*m)^(1/3 : ℝ)) := by ring
    _ ≤ 3*(d*(M*b)⁻¹) + p*(4*d*Y + d*Y) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hcount (by norm_num))
        (mul_le_mul_of_nonneg_left
          (add_le_add hH (hO.trans (mul_le_mul_of_nonneg_left hxy hd0))) hp)
    _ ≤ 5*d*((M*b)⁻¹ + p*Y) := by
      nlinarith only [mul_nonneg hd0 hR]

private theorem balanced_error_power {v t b : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    (Real.sqrt (v*t/b^3))^(1/3 : ℝ) = v^(1/6 : ℝ)*t^(1/6 : ℝ)/Real.sqrt b := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1/2 : ℝ)*(1/3) = 1/6 by norm_num, Real.div_rpow (mul_nonneg hv ht) (by positivity),
    Real.mul_rpow hv ht, ← Real.rpow_natCast_mul hb 3, show ((3 : ℕ) : ℝ)*(1/6) = 1/2 by norm_num,
    Real.sqrt_eq_rpow]

private theorem balanced_variation_power {K b : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) :
    (K/b^2)^(1/3 : ℝ) = K^(1/3 : ℝ)*b^(-(2/3 : ℝ)) := by
  rw [Real.div_rpow hK (by positivity), ← Real.rpow_natCast_mul hb 2,
    show ((2 : ℕ) : ℝ)*(1/3) = 2/3 by norm_num, Real.rpow_neg hb, div_eq_mul_inv]

private theorem two_outside_parts {ι : Type*} (A B : ι → Set Level)
    (hA : Pairwise (Disjoint on A))
    (h : ∀ j, ∃ L R : Set Level, L ∪ R = A j \ B j ∧ Disjoint L R ∧
      MeasurableSet L ∧ MeasurableSet R ∧ IsIntervalPart L ∧ IsIntervalPart R) :
    ∃ O : ι × Bool → Set Level, (⋃ z, O z) = ⋃ j, A j \ B j ∧
      (∀ z, MeasurableSet (O z) ∧ IsIntervalPart (O z)) ∧ Pairwise (Disjoint on O) := by
  choose L R hsplit using h
  let O : ι × Bool → Set Level := fun z => if z.2 then R z.1 else L z.1
  have hsub (z : ι × Bool) : O z ⊆ A z.1 \ B z.1 := by
    rw [← (hsplit z.1).1]
    rcases z with ⟨j, _ | _⟩
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨O, ?_, ?_, ?_⟩
  · ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z.1, hsub z hz⟩
    · rintro ⟨j, hj⟩
      rw [← (hsplit j).1] at hj
      exact hj.elim (fun h => ⟨(j, false), h⟩) (fun h => ⟨(j, true), h⟩)
  · rintro ⟨j, _ | _⟩
    · exact ⟨(hsplit j).2.2.1, (hsplit j).2.2.2.2.1⟩
    · exact ⟨(hsplit j).2.2.2.1, (hsplit j).2.2.2.2.2⟩
  · rintro ⟨j, s⟩ ⟨k, t⟩ hne
    by_cases hjk : j = k
    · subst k
      cases s <;> cases t
      · exact (hne rfl).elim
      · exact (hsplit j).2.1
      · exact (hsplit j).2.1.symm
      · exact (hne rfl).elim
    · exact (hA hjk).mono ((hsub _).trans sdiff_subset) ((hsub _).trans sdiff_subset)

private theorem testVariance_sum {ι : Type*} [Fintype ι] (D : Trial)
    (hmap : Measurable (varianceMap D)) (A : ι → Set Level)
    (hm : ∀ j, MeasurableSet (A j)) (hd : Pairwise (Disjoint on A))
    {J : Set Level} (hAJ : ∀ j, A j ⊆ J)
    (hV : Integrable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D)
      (scalarTestMeasure D J)) :
    integratedVariance D (scalarTestMeasure D (⋃ j, A j)) =
      ∑ j, integratedVariance D (scalarTestMeasure D (A j)) := by
  unfold integratedVariance
  rw [testMeasure_iUnion D hmap A hm hd]
  exact integral_finsetSum_measure fun j _ => hV.mono_measure (testMeasure_mono D (hAJ j))

private theorem price_balanced_legs {ι : Type*} [Fintype ι] {D : Trial} {i : ℕ}
    {far C₀ k₀ Cv d b η X : ℝ} (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv) (hd : 1 ≤ d) (hCd : Cv ≤ d)
    (hM : 0 < clockMass D.N D.β D.ρ) (hv : 0 < bandValue D.s i)
    (hb : 0 < b) (hη : 0 < η) (hX : 0 ≤ X)
    (hηX : η = X*b^3/(bandValue D.s i))
    (hprice : IntervalFamilyPriceOn D i C₀ k₀) (hband : ScalarNearBandOn D i far Cv)
    {P : Level → ℝ} (hPV : eVariationOn P univ < ⊤) (hK : 0 ≤ scalarPrimitiveBV P)
    (hVK : (eVariationOn P univ).toReal ≤ scalarPrimitiveBV P)
    {J : Set Level} (hJI : J ⊆ scalarNearBand D i far)
    (heX : scalarPrimitiveError D P J ≤ η*X)
    (hf : Integrable (fun q => |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)|)
      (scalarTestMeasure D J))
    (hV : Integrable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D)
      (scalarTestMeasure D J))
    (A B : ι → Set Level) (hJ : (⋃ j, A j) = J)
    (hn : (Fintype.card ι : ℝ) ≤ d*(bandValue D.s i)/b)
    (hAd : Pairwise (Disjoint on A)) (hA : ∀ j, MeasurableSet (A j) ∧ IsIntervalPart (A j))
    (hB : ∀ j, MeasurableSet (B j))
    (hdiam : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, |(x : ℝ) - (y : ℝ)| ≤
      Real.sqrt (8*(2*η + scalarPrimitiveOscillation P (A j))/(3*b)))
    (hout : ∀ j, ∀ p ∈ A j \ B j, η < |scalarDisplacement D p - P p|)
    (hsplit : ∀ j, ∃ L R : Set Level, L ∪ R = A j \ B j ∧ Disjoint L R ∧
      MeasurableSet L ∧ MeasurableSet R ∧ IsIntervalPart L ∧ IsIntervalPart R) :
    integratedVariance D (scalarTestMeasure D J) ≤
      (C₀*(5*d)) * logSize D.N ^ k₀ *
        ((clockMass D.N D.β D.ρ*b)⁻¹ + (clockMass D.N D.β D.ρ)^(-(2/3 : ℝ)) *
          (X^(1/3 : ℝ) + (scalarPrimitiveBV P/b^2)^(1/3 : ℝ))) := by
  classical
  let I := scalarNearBand D i far
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let K := scalarPrimitiveBV P
  let n : ℝ := Fintype.card ι
  let f := fun q => |scalarDisplacement D (varianceMap D q) - P (varianceMap D q)|
  let coord := fun p : Level => (p : ℝ)
  let H := fun j => A j ∩ B j
  let Y := ⋃ j, H j
  obtain ⟨O, hO, hOm, hOd⟩ := two_outside_parts A B hAd hsplit
  let T := ⋃ z, O z
  have hmeas := hband.2.2.1.measurable
  have hinj := hband.2.1.injective
  have hAJ : ∀ j, A j ⊆ J := fun j => hJ ▸ subset_iUnion A j
  have hHJ (j : ι) : H j ⊆ J := inter_subset_left.trans (hAJ j)
  have hYJ : Y ⊆ J := iUnion_subset hHJ
  have hTJ : T ⊆ J := by
    change (⋃ z, O z) ⊆ J
    rw [hO]
    exact iUnion_subset fun j => sdiff_subset.trans (hAJ j)
  have hOJ (z : ι × Bool) : O z ⊆ J := (subset_iUnion O z).trans hTJ
  have hpart : Y ∪ T = J := by
    change (⋃ j, H j) ∪ (⋃ z, O z) = J
    rw [hO]
    apply subset_antisymm (union_subset hYJ (by simpa only [T, hO] using hTJ))
    intro p hp
    rw [← hJ, mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    by_cases h : p ∈ B j
    · exact Or.inl (mem_iUnion.mpr ⟨j, hj, h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, hj, h⟩)
  have hYT : Disjoint Y T := by
    apply Set.disjoint_left.mpr
    intro p hpY hpT
    obtain ⟨j, hpA, hpB⟩ := mem_iUnion.mp hpY
    change p ∈ ⋃ z, O z at hpT
    rw [hO, mem_iUnion] at hpT
    obtain ⟨k, hpAk, hpBk⟩ := hpT
    by_cases h : j = k
    · exact hpBk (h ▸ hpB)
    · exact Set.disjoint_left.mp (hAd h) hpA hpAk
  have hHm (j : ι) : MeasurableSet (H j) := (hA j).1.inter (hB j)
  have hHd : Pairwise (Disjoint on H) :=
    fun _ _ h => (hAd h).mono inter_subset_left inter_subset_left
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun z => (hOm z).1

  have hS : integratedVariance D (scalarTestMeasure D J) =
      (∑ j, integratedVariance D (scalarTestMeasure D (H j))) +
        ∑ z, integratedVariance D (scalarTestMeasure D (O z)) := by
    rw [← testVariance_sum D hmeas H hHm hHd hHJ hV,
      ← testVariance_sum D hmeas O (fun z => (hOm z).1) hOd hOJ hV]
    have hμ : scalarTestMeasure D J = scalarTestMeasure D Y + scalarTestMeasure D T := by
      rw [← hpart, testMeasure_union D hmeas hTm hYT]
    unfold integratedVariance
    rw [hμ]
    exact integral_add_measure (hV.mono_measure (testMeasure_mono D hYJ))
      (hV.mono_measure (testMeasure_mono D hTJ))
  let a := ∑ j, (scalarTestMeasure D (H j)).real univ
  let m := ∑ z, (scalarTestMeasure D (O z)).real univ
  let : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  have hav : a ≤ 2*v := by
    change (∑ j, (scalarTestMeasure D (H j)).real univ) ≤ _
    rw [← testMeasure_sum_mass D hmeas H hHm hHd]
    have hle := testMeasure_band_le hinj (hYJ.trans hJI)
    have hfin : ((freeMeasure D).restrict (cdfBand D i)) univ ≠ ∞ := measure_ne_top _ _
    exact (ENNReal.toReal_mono hfin (hle univ)).trans hband.2.2.2.2.1
  have hmX : m ≤ X := by
    change (∑ z, (scalarTestMeasure D (O z)).real univ) ≤ _
    rw [← testMeasure_sum_mass D hmeas O (fun z => (hOm z).1) hOd]
    change (scalarTestMeasure D T).real univ ≤ X
    apply le_of_mul_le_mul_left _ hη
    have hfT := hf.mono_measure (testMeasure_mono D hTJ)
    have hmem : ∀ᵐ q ∂scalarTestMeasure D T, η ≤ f q := by
      apply (ae_restrict_mem ((hTm.preimage hmeas).inter physicalInterior_measurable)).mono
      intro q hq
      have hp : varianceMap D q ∈ T := hq.1
      change varianceMap D q ∈ ⋃ z, O z at hp
      rw [hO, mem_iUnion] at hp
      obtain ⟨j, hj⟩ := hp
      exact (hout j _ hj).le
    have hconst : Integrable (fun _ : Level => η) (scalarTestMeasure D T) :=
      (integrable_const η : Integrable _ (freeMeasure D)).mono_measure Measure.restrict_le_self
    calc
      η * (scalarTestMeasure D T).real univ ≤ ∫ q, f q ∂scalarTestMeasure D T := by
        simpa only [integral_const, smul_eq_mul, mul_comm] using integral_mono_ae hconst hfT hmem
      _ ≤ scalarPrimitiveError D P J := integral_mono_measure (testMeasure_mono D hTJ)
        (Eventually.of_forall fun q => abs_nonneg _) hf
      _ ≤ η*X := heX
  let l := fun j => cutSpan (coord '' H j)
  let L := ∑ j, l j
  let U := ∑ z, cutSpan (coord '' O z)
  have hlen (s : Set Level) : 0 ≤ cutSpan (coord '' s) :=
    cutSpan_nonneg (levelImage_bounds s).1 (levelImage_bounds s).2
  have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => hlen (H j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun z _ => hlen (O z)
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hUv : U ≤ d*v := by
    let s := coord '' I
    have hi : ∀ p ∈ I, coord p ∈ Icc (sInf s) (sSup s) := fun p hp =>
      ⟨csInf_le (levelImage_bounds I).1 (mem_image_of_mem coord hp),
        le_csSup (levelImage_bounds I).2 (mem_image_of_mem coord hp)⟩
    have hspan : cutSpan s ≤ Cv*v := by
      apply cutSpan_le (mul_nonneg hCv hv.le)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact hband.2.2.2.2.2 p (subset_closure hp) q (subset_closure hq)
    calc
      U ≤ cutSpan s := sum_cutSpan_le O (fun z => (hOm z).2) hOd
        (fun z => (hOJ z).trans hJI) (fun _ _ _ _ h => h)
        (sub_nonneg.mp (hlen I)) hi
      _ ≤ Cv*v := hspan
      _ ≤ d*v := mul_le_mul_of_nonneg_right hCd hv.le
  obtain ⟨hosc, hsum⟩ := sum_oscillation_le A (fun j => (hA j).2) hAd P hPV
  let w := fun j => 8*(2*η + scalarPrimitiveOscillation P (A j))/(3*b)
  have hw (j : ι) : 0 ≤ w j := by dsimp [w]; positivity [hosc j]
  have hpoint (j : ι) : l j ^ 2 ≤ w j := by
    have hj : l j ≤ Real.sqrt (w j) := by
      apply cutSpan_le (Real.sqrt_nonneg _)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact hdiam j p hp.2 q hq.2
    exact (pow_le_pow_left₀ (hlen (H j)) hj 2).trans_eq (Real.sq_sqrt (hw j))
  have hL2 : L^2 ≤ n*(8*(2*η*n+K)/(3*b)) := by
    calc
      L^2 ≤ n * ∑ j, w j := by
        simpa [L, n] using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
          (f := fun _ : ι => (1 : ℝ)) (g := w) Finset.univ
          (fun _ _ => zero_le_one) (fun j _ => hw j) (fun j _ => by simpa using hpoint j)
      _ = n*(8*(2*η*n + ∑ j, scalarPrimitiveOscillation P (A j))/(3*b)) := by
        dsimp only [w]
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, Finset.card_univ]
        dsimp only [n]
        ring
      _ ≤ n*(8*(2*η*n+K)/(3*b)) := by gcongr; exact hsum.trans hVK
  have hpriceH := price_cutFamily hC₀ hM hv hprice hinj hmeas H (fun j => (hHJ j).trans hJI)
  have hpriceO := price_cutFamily hC₀ hM hv hprice hinj hmeas O (fun z => (hOJ z).trans hJI)
  have hc : (Fintype.card (ι × Bool) : ℝ) = 2*n := by simp [n, Fintype.card_prod, mul_comm]
  dsimp only at hpriceH hpriceO
  rw [hc] at hpriceO
  let c := C₀ * logSize D.N ^ k₀
  have hc0 : 0 ≤ c := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) D.N])
    exact mul_nonneg hC₀ (Real.rpow_nonneg (by unfold logSize; linarith) _)
  have hsumPrice := add_le_add hpriceH hpriceO
  rw [← mul_add] at hsumPrice
  have hbound := balanced_price_bound hM hv hb hd (Nat.cast_nonneg _) hη.le hX hK
    hL hU ha hm hηX hn hL2 hUv hav hmX
  rw [hS]
  refine hsumPrice.trans ((mul_le_mul_of_nonneg_left hbound hc0).trans_eq ?_)
  dsimp only [c, M]
  ring

public theorem W.K_IV_5_3b_76e5208c93e2.main :
    CurvatureCutsDyadicCurvatureLegsStatement → CurvatureCutsLegSublevelStatement →
      CurvatureCutsTestedSubsetPriceStatement := by
  classical
  intro hdyadic hsub C₀ k₀ Cv hC₀ hk₀ hCv
  let d := 10*Cv + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hCd : Cv ≤ d := by dsimp [d]; linarith
  refine ⟨C₀*(5*d), mul_pos hC₀ (mul_pos (by norm_num) (zero_lt_one.trans_le hd)), k₀, hk₀, ?_⟩
  intro D i far b P hρ hb hprice hband hPm hPb hPV I J v M S e K
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hM : 0 < M := mul_pos (by exact_mod_cast D.positiveSize)
    (mul_pos (pow_pos D.positiveBeta _) hρ)
  have hlog : 0 ≤ logSize D.N := by
    unfold logSize
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (D.N : ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) D.N])
    linarith
  have he : 0 ≤ e := integral_nonneg fun _ => abs_nonneg _
  have hsup : 0 ≤ sSup (range fun p => |P p|) :=
    (abs_nonneg (P 0)).trans (le_csSup hPb (mem_range_self (0 : Level)))
  have hVK : (eVariationOn P univ).toReal ≤ K := le_add_of_nonneg_left hsup
  have hK : 0 ≤ K := ENNReal.toReal_nonneg.trans hVK
  let F := fun t : ℝ => (C₀*(5*d)) * logSize D.N ^ k₀ *
    ((M*b)⁻¹ + M^(-(2/3 : ℝ)) *
      (v^(1/6 : ℝ)*t^(1/6 : ℝ)/Real.sqrt b + K^(1/3 : ℝ)*b^(-(2/3 : ℝ))))
  refine ⟨?_, show S ≤ F e from ?_⟩
  · intro hJ
    simp [S, e, hJ, scalarTestMeasure, scalarPrimitiveError, integratedVariance]
  have hF₀ : 0 ≤ F e := by dsimp only [F]; positivity
  by_cases hJ : J = ∅
  · have hS : S = 0 := by simp [S, hJ, scalarTestMeasure, integratedVariance]
    exact hS ▸ hF₀
  by_cases hV : Integrable (fun q => ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D)
      (scalarTestMeasure D J)
  swap
  · have hS : S = 0 := integral_undef hV
    exact hS ▸ hF₀
  obtain ⟨_, _, hdy⟩ := hdyadic Cv hCv
  obtain ⟨_, _, _, _, _, htested⟩ := hdy D I b v hb hv hband.1
  have hhitLeg := (htested b hb).2.2
  have hJI : J ⊆ I := fun _ ⟨_, hp, _⟩ => hp.1
  have hbCv : b ≤ Cv*v := by
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hJ
    obtain ⟨j, _, q, hq, hqlo, _⟩ := hp
    have h := hband.1.2.2.2.2.2.1 q (subset_closure hq.1)
    linarith [ENNReal.toReal_nonneg (a := eVariationOn (rightCurvature D) (closure I))]
  let n := ⌊4*Cv*v/b⌋₊ + 1
  have hindex {j : ℕ} {p : Level} (hp : p ∈ variationCell D I b j) : j < n := by
    have hj : (j : ℝ) ≤ 4*Cv*v/b := by
      apply (le_div_iff₀ hb).mpr
      linarith [hp.2.1, nearVariation_le hband.1 hp.1]
    exact Nat.lt_succ_of_le (Nat.le_floor hj)
  let ι := Fin n × Bool
  have hcard : (Fintype.card ι : ℝ) ≤ d*v/b := by
    have hfloor := Nat.floor_le (show 0 ≤ 4*Cv*v/b by positivity)
    have hone : 1 ≤ Cv*v/b := (le_div_iff₀ hb).2 (by simpa using hbCv)
    have hn : (n : ℝ) ≤ 5*Cv*v/b := calc
      (n : ℝ) = (⌊4*Cv*v/b⌋₊ : ℕ) + (1 : ℝ) := by simp [n]
      _ ≤ 4*Cv*v/b + Cv*v/b := add_le_add hfloor hone
      _ = 5*Cv*v/b := by ring
    calc
      (Fintype.card ι : ℝ) = 2*(n : ℝ) := by simp [ι, Fintype.card_prod, mul_comm]
      _ ≤ 2*(5*Cv*v/b) := by gcongr
      _ = (10*Cv)*v/b := by ring
      _ ≤ d*v/b := by gcongr; dsimp [d]; linarith
  let cell : Fin n → Set Level := fun j => if variationCellHits D I b j then
      variationCell D I b j else ∅
  have hcell (j : Fin n) : cell j ⊆ variationCell D I b j := by
    by_cases h : variationCellHits D I b j <;> simp [cell, h]
  have hleg (j : Fin n) : CurvatureLegOn D (cell j) b := by
    by_cases h : variationCellHits D I b j
    · simpa [cell, h] using (hhitLeg j h).2.2
    · simp [cell, h, CurvatureLegOn, variationLeg, IsIntervalPart, AntitoneOn, MonotoneOn]
  let A : ι → Set Level := fun z => variationLeg D (cell z.1) z.2
  have hAc (z : ι) : A z ⊆ cell z.1 := inter_subset_left
  have hA (z : ι) : MeasurableSet (A z) ∧ IsIntervalPart (A z) := by
    have hm : A z ∈
        ({variationLeg D (cell z.1) false, variationLeg D (cell z.1) true} : Set (Set Level)) := by
      rcases z with ⟨j, _ | _⟩ <;> simp [A]
    obtain ⟨hm', hi, _⟩ := (hleg z.1).2.2.1 (A z) hm
    exact ⟨hm', hi⟩
  have hAd : Pairwise (Disjoint on A) := by
    rintro ⟨j, s⟩ ⟨k, t⟩ hne
    by_cases hjk : j = k
    · subst k
      cases s <;> cases t
      · exact (hne rfl).elim
      · exact (hleg j).2.1
      · exact (hleg j).2.1.symm
      · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun p hp hq => hjk (Fin.ext
        (variationCell_index_unique hb (hcell j (hAc _ hp)) (hcell k (hAc _ hq))))
  have hAJ : (⋃ z, A z) = J := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨j, s⟩, hp⟩
      have hpc := hAc (j, s) hp
      by_cases hh : variationCellHits D I b j
      · exact ⟨j, hcell j hpc, hh⟩
      · simp [cell, hh] at hpc
    · rintro ⟨j, hp, hh⟩
      let j' : Fin n := ⟨j, hindex hp⟩
      have hp' : p ∈ cell j' := by
        dsimp only [cell, j']
        rw [ite_eq_left (show variationCellHits D I b j from hh)]
        exact hp
      rw [← (hleg j').1] at hp'
      exact hp'.elim (fun h => ⟨(j', false), h⟩) (fun h => ⟨(j', true), h⟩)
  have hf := (testError_integrable D hρ hband.2.2.1.measurable P hPm hPb).mono_measure
    (Measure.restrict_le_self (s := (varianceMap D ⁻¹' J) ∩ physicalInterior))

  have hbound (t : ℝ) (ht : e < t) : S ≤ F t := by
    have ht₀ := he.trans_lt ht
    let X := Real.sqrt (v*t/b^3)
    have hX : 0 < X := Real.sqrt_pos.mpr (by positivity)
    let η := X*b^3/v
    have hη : 0 < η := by dsimp only [η]; positivity
    have hηt : η*X = t := by
      have hX2 : X^2 = v*t/b^3 := Real.sq_sqrt (by positivity)
      calc
        η*X = X^2*b^3/v := by dsimp only [η]; ring
        _ = t := by rw [hX2]; field_simp
    let B := fun j => variationLegBalanceHull D P (A j) η
    have hB (j : ι) : MeasurableSet (B j) := by
      unfold B variationLegBalanceHull
      dsimp only
      split <;> simp [measurableSet_Icc]
    have hprod (j : ι) := hsub D P (cell j.1) b η hb hη hPb (hleg j.1) j.2
    have hresult := price_balanced_legs hC₀.le hCv.le hd hCd hM hv hb hη hX.le
      (show η = X*b^3/v from rfl) hprice hband hPV hK hVK hJI
      (show e ≤ η*X by rw [hηt]; exact ht.le) hf hV A B hAJ hcard hAd hA hB
      (fun j => (hprod j).1) (fun j => (hprod j).2.1) (fun j => (hprod j).2.2)
    have hxpow : X^(1/3 : ℝ) = v^(1/6 : ℝ)*t^(1/6 : ℝ)/Real.sqrt b :=
      balanced_error_power hv.le ht₀.le hb.le
    rw [hxpow, balanced_variation_power hK hb.le] at hresult
    exact hresult
  have hFc : Continuous F := by
    dsimp only [F]
    fun_prop (disch := norm_num)
  have : NeBot (𝓝[>] e) := nhdsWithin_Ioi_neBot le_rfl
  have hlim : Tendsto F (𝓝[>] e) (𝓝 (F e)) := hFc.continuousAt.continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin (a := e) (s := Ioi e)] with t ht
  exact hbound t ht

end SKUpper
