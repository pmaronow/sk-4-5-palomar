module
public import SKUpper.Statements.II.VarianceMapBasic

open Set MeasureTheory QuantitativeFollowup

namespace SKUpper

private theorem anchorMean_eq_overlap (D : Trial) {x : ℝ} (hx : x ≠ 1) :
    anchorMean D x = expectedSelfOverlap D (projIcc 0 1 zero_le_one x) := by
  by_cases hzero : x = 0
  · subst x
    have hz : expectedSelfOverlap D (⟨0, by norm_num⟩ : Level) = 0 :=
      vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    simpa [anchorMean] using hz.symm
  · simp [anchorMean, hx, hzero]

private theorem anchorMean_mem_Icc (D : Trial) (x : ℝ) :
    anchorMean D x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x = 1
  · simp [anchorMean, hx]
  · rw [anchorMean_eq_overlap D hx]
    exact vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) _

private theorem isClosed_realFreeSupport (D : Trial) :
    IsClosed ((fun q : Level => (q : ℝ)) '' freeSupport D) :=
  (((freeMeasure D).isClosed_support.isCompact).image continuous_subtype_val).isClosed

private theorem finite_endpointAnchors : ({(0 : ℝ), 1} : Set ℝ).Finite :=
  (finite_singleton 1).insert 0

private theorem isClosed_clockAnchors (D : Trial) : IsClosed (clockAnchors D) :=
  (isClosed_realFreeSupport D).union finite_endpointAnchors.isClosed

private theorem continuousOn_anchorMean (D : Trial) (hD : VarianceMapDomain D) :
    ContinuousOn (anchorMean D) (clockAnchors D) := by
  have hoverlap : Continuous (fun x : ℝ => expectedSelfOverlap D (projIcc 0 1 zero_le_one x)) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).comp continuous_projIcc
  have hsupport :
      ContinuousOn (anchorMean D) ((fun q : Level => (q : ℝ)) '' freeSupport D) := by
    refine hoverlap.continuousOn.congr ?_
    rintro _ ⟨q, hq, rfl⟩
    exact anchorMean_eq_overlap D (fun h => hD.2 ((Subtype.ext h : q = 1) ▸ hq))
  exact hsupport.union_of_isClosed (finite_endpointAnchors.continuousOn _)
    (isClosed_realFreeSupport D) finite_endpointAnchors.isClosed

private theorem exists_clockGap (D : Trial) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hxA : x ∉ clockAnchors D) :
    ∃ l r : ℝ, l ∈ clockAnchors D ∧ r ∈ clockAnchors D ∧ x ∈ Ioo l r ∧
      ∀ z ∈ clockAnchors D, z ∉ Ioo l r := by
  have hleft : BddAbove (clockAnchors D ∩ Iic x) := ⟨x, fun _ hz => hz.2⟩
  have hright : BddBelow (clockAnchors D ∩ Ici x) := ⟨x, fun _ hz => hz.2⟩
  have hl : sSup (clockAnchors D ∩ Iic x) ∈ clockAnchors D ∩ Iic x :=
    ((isClosed_clockAnchors D).inter isClosed_Iic).csSup_mem
      ⟨0, by simp [clockAnchors], hx.1⟩ hleft
  have hr : sInf (clockAnchors D ∩ Ici x) ∈ clockAnchors D ∩ Ici x :=
    ((isClosed_clockAnchors D).inter isClosed_Ici).csInf_mem
      ⟨1, by simp [clockAnchors], hx.2⟩ hright
  refine ⟨_, _, hl.1, hr.1, ⟨lt_of_le_of_ne hl.2 ?_, lt_of_le_of_ne hr.2 ?_⟩, ?_⟩
  · intro h
    exact hxA (h ▸ hl.1)
  · intro h
    exact hxA (h.symm ▸ hr.1)
  · intro z hz hgap
    rcases le_total z x with hzx | hxz
    · exact hgap.1.not_ge (le_csSup hleft ⟨hz, hzx⟩)
    · exact hgap.2.not_ge (csInf_le hright ⟨hz, hxz⟩)

private theorem extendedMean_eq_affine (D : Trial) {l r : ℝ}
    (hl : l ∈ clockAnchors D) (hr : r ∈ clockAnchors D)
    (hgap : ∀ z ∈ clockAnchors D, z ∉ Ioo l r) {y : Level} (hy : (y : ℝ) ∈ Ioo l r) :
    extendedMean D y =
      (1 - ((y : ℝ) - l) / (r - l)) * anchorMean D l +
        ((y : ℝ) - l) / (r - l) * anchorMean D r := by
  have hleft : IsGreatest (clockAnchors D ∩ Iic (y : ℝ)) l := by
    refine ⟨⟨hl, hy.1.le⟩, ?_⟩
    intro z hz
    exact le_of_not_gt (fun hz' => hgap z hz.1 ⟨hz', lt_of_le_of_lt hz.2 hy.2⟩)
  have hright : IsLeast (clockAnchors D ∩ Ici (y : ℝ)) r := by
    refine ⟨⟨hr, hy.2.le⟩, ?_⟩
    intro z hz
    exact le_of_not_gt (fun hz' => hgap z hz.1 ⟨lt_of_lt_of_le hy.1 hz.2, hz'⟩)
  have hyA : (y : ℝ) ∉ clockAnchors D := fun h => hgap _ h hy
  simp [extendedMean, hyA, hleft.csSup_eq, hright.csInf_eq]
  ring

private theorem gapWeight_mem_Icc {l y r : ℝ} (hy : y ∈ Ioo l r) :
    (y - l) / (r - l) ∈ Icc (0 : ℝ) 1 := by
  have hden := sub_pos.mpr (hy.1.trans hy.2)
  exact ⟨div_nonneg (sub_nonneg.mpr hy.1.le) hden.le,
    (div_le_one hden).2 (sub_le_sub_right hy.2.le l)⟩

private theorem abs_blend_sub_le (a b c w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |(1 - w) * a + w * b - c| ≤ (1 - w) * |a - c| + w * |b - c| := by
  rw [show (1 - w) * a + w * b - c = (1 - w) * (a - c) + w * (b - c) by ring]
  calc
    _ ≤ |(1 - w) * (a - c)| + |w * (b - c)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg hw0]

private theorem gap_distance {l r x y w : ℝ} (hly : l ≤ y) (hyr : y ≤ r)
    (hx : x ≤ l ∨ r ≤ x) (hw : (1 - w) * l + w * r = y) :
    (1 - w) * |l - x| + w * |r - x| = |y - x| := by
  rcases hx with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonneg (sub_nonneg.mpr (hx.trans (hly.trans hyr))),
      abs_of_nonneg (sub_nonneg.mpr (hx.trans hly))]
    linear_combination hw
  · rw [abs_of_nonpos (sub_nonpos.mpr ((hly.trans hyr).trans hx)),
      abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hyr.trans hx))]
    linear_combination -hw

private theorem continuousAt_extendedMean_anchor (D : Trial) (hD : VarianceMapDomain D)
    {x : Level} (hx : (x : ℝ) ∈ clockAnchors D) : ContinuousAt (extendedMean D) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_anchorMean D hD (x : ℝ) hx) (ε / 2) (half_pos hε)

  have hcontrol (z : ℝ) (hz : z ∈ clockAnchors D) :
      |anchorMean D z - anchorMean D (x : ℝ)| ≤ ε / 2 + |z - (x : ℝ)| / δ := by
    by_cases hd : |z - (x : ℝ)| < δ
    · have h := hnear hz (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h
      exact h.le.trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hδ.le))
    · have ha := anchorMean_mem_Icc D z
      have hb := anchorMean_mem_Icc D (x : ℝ)
      have hdiff : |anchorMean D z - anchorMean D (x : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      have hr : 1 ≤ |z - (x : ℝ)| / δ := (le_div_iff₀ hδ).2 (by simpa using le_of_not_gt hd)
      exact hdiff.trans (hr.trans (le_add_of_nonneg_left (half_pos hε).le))
  refine ⟨ε / 2 * δ, mul_pos (half_pos hε) hδ, ?_⟩
  intro y hy
  change dist (y : ℝ) (x : ℝ) < ε / 2 * δ at hy
  rw [Real.dist_eq] at hy ⊢
  have hyBound : ε / 2 + |(y : ℝ) - (x : ℝ)| / δ < ε := by
    have h := (div_lt_iff₀ hδ).2 hy
    linarith only [h]
  rw [show extendedMean D x = anchorMean D (x : ℝ) by simp [extendedMean, hx]]
  by_cases hyA : (y : ℝ) ∈ clockAnchors D
  · rw [show extendedMean D y = anchorMean D (y : ℝ) by simp [extendedMean, hyA]]
    exact (hcontrol _ hyA).trans_lt hyBound
  · obtain ⟨l, r, hl, hr, hygap, hgap⟩ := exists_clockGap D y.property hyA
    rw [extendedMean_eq_affine D hl hr hgap hygap]
    let w := ((y : ℝ) - l) / (r - l)
    change |(1 - w) * anchorMean D l + w * anchorMean D r - anchorMean D (x : ℝ)| < ε
    have hw : w ∈ Icc (0 : ℝ) 1 := gapWeight_mem_Icc hygap
    have hwx : (1 - w) * l + w * r = (y : ℝ) := by
      have hden := sub_pos.mpr (hygap.1.trans hygap.2)
      have heq : w * (r - l) = (y : ℝ) - l := div_mul_cancel₀ _ hden.ne'
      linear_combination heq
    have hxside : (x : ℝ) ≤ l ∨ r ≤ (x : ℝ) := by
      by_cases h : (x : ℝ) ≤ l
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun h' => hgap _ hx ⟨lt_of_not_ge h, h'⟩))
    have hdist := gap_distance hygap.1.le hygap.2.le hxside hwx
    calc
      _ ≤ (1 - w) * |anchorMean D l - anchorMean D (x : ℝ)| +
            w * |anchorMean D r - anchorMean D (x : ℝ)| := abs_blend_sub_le _ _ _ _ hw.1 hw.2
      _ ≤ (1 - w) * (ε / 2 + |l - (x : ℝ)| / δ) +
            w * (ε / 2 + |r - (x : ℝ)| / δ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hcontrol l hl) (sub_nonneg.mpr hw.2))
          (mul_le_mul_of_nonneg_left (hcontrol r hr) hw.1)
      _ = ε / 2 + |(y : ℝ) - (x : ℝ)| / δ := by rw [← hdist]; ring
      _ < ε := hyBound

private theorem continuous_extendedMean (D : Trial) (hD : VarianceMapDomain D) :
    Continuous (extendedMean D) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : ℝ) ∈ clockAnchors D
  · exact continuousAt_extendedMean_anchor D hD hx
  · obtain ⟨l, r, hl, hr, hxgap, hgap⟩ := exists_clockGap D x.property hx
    have hcont : Continuous (fun y : Level =>
        (1 - ((y : ℝ) - l) / (r - l)) * anchorMean D l +
          ((y : ℝ) - l) / (r - l) * anchorMean D r) := by fun_prop
    have hopen : IsOpen ((fun y : Level => (y : ℝ)) ⁻¹' Ioo l r) :=
      isOpen_Ioo.preimage continuous_subtype_val
    apply hcont.continuousAt.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hxgap] with y hy
    exact extendedMean_eq_affine D hl hr hgap hy

end SKUpper

open SKUpper

public theorem SKUpper.W.K_S_VarianceMapBasic_extension_8302e257f5f6.main : SKUpper.VarianceMapExtensionStatement := by
  intro D hD
  refine ⟨continuous_extendedMean D hD, ?_, ?_⟩
  · intro q
    by_cases hq : (q : ℝ) ∈ clockAnchors D
    · simpa [extendedMean, hq] using anchorMean_mem_Icc D (q : ℝ)
    · obtain ⟨l, r, hl, hr, hqgap, hgap⟩ := exists_clockGap D q.property hq
      rw [extendedMean_eq_affine D hl hr hgap hqgap]
      have hw := gapWeight_mem_Icc hqgap
      exact convex_Icc (𝕜 := ℝ) 0 1 (anchorMean_mem_Icc D l) (anchorMean_mem_Icc D r)
        (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel 1 _)
  · intro q hq
    have hqA : (q : ℝ) ∈ clockAnchors D := Or.inl ⟨q, hq, rfl⟩
    have hq1 : (q : ℝ) ≠ 1 := fun h => hD.2 ((Subtype.ext h : q = 1) ▸ hq)
    simpa [extendedMean, hqA] using anchorMean_eq_overlap D hq1
