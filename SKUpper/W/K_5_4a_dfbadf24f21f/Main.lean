module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.RestrictedWindows
public import SKUpper.Statements.II.MomentWindowGoals
import FourPapersCommon.BoundedLayercake
import FourPapersCommon.MonotoneFiniteBins
import FourPapersCommon.TruncatedPowerIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped ENNReal BigOperators
namespace SKUpper

instance rvPhysicalProbability (D : Trial) : IsProbabilityMeasure (physicalLaw D) := by
  change IsProbabilityMeasure (vectorMeasureSpinPathLaw (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D))
  exact vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private def rvQuantileSet (η : Measure Level) (w : ℝ) : Set ℝ :=
  {x | x ∈ Icc 0 1 ∧ w ≤ η.real {q | (q : ℝ) ≤ x}}

private def rvQuantileCDF (η : Measure Level) (x : ℝ) : ℝ :=
  η.real {q | (q : ℝ) ≤ x}

private theorem rvQuantileCDF_mono (η : Measure Level) [IsFiniteMeasure η]
    {x y : ℝ} (hxy : x ≤ y) : rvQuantileCDF η x ≤ rvQuantileCDF η y := by
  unfold rvQuantileCDF
  exact measureReal_mono (fun q (hq : (q : ℝ) ≤ x) => (le_trans hq hxy : (q : ℝ) ≤ y))
    (measure_ne_top η _)

private theorem rvQuantileCDF_top (η : Measure Level) (x : ℝ) (hx : 1 ≤ x) :
    rvQuantileCDF η x = η.real univ := by
  unfold rvQuantileCDF
  congr 1
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact le_trans q.2.2 hx

private theorem rvQuantile_mono (η : Measure Level) [IsFiniteMeasure η]
    {w₁ w₂ : ℝ} (h₁₂ : w₁ ≤ w₂) (hw₂ : w₂ ≤ η.real univ) :
    (restrictedQuantile η w₁ : ℝ) ≤ (restrictedQuantile η w₂ : ℝ) := by
  change max 0 (min 1 (sInf (rvQuantileSet η w₁))) ≤
    max 0 (min 1 (sInf (rvQuantileSet η w₂)))
  apply max_le_max le_rfl
  apply min_le_min_left
  have hb : BddBelow (rvQuantileSet η w₁) := ⟨0, by
    intro x hx
    exact hx.1.1⟩
  have hnonempty : (rvQuantileSet η w₂).Nonempty := by
    refine ⟨1, ⟨⟨by norm_num, le_rfl⟩, ?_⟩⟩
    change w₂ ≤ rvQuantileCDF η 1
    rw [rvQuantileCDF_top η 1 le_rfl]
    exact hw₂
  exact csInf_le_csInf hb hnonempty (by
    intro x hx
    exact ⟨hx.1, h₁₂.trans hx.2⟩)

private theorem rvQuantile_zero_of_mass_lt (η : Measure Level)
    [IsFiniteMeasure η] {w : ℝ} (hw : η.real univ < w) :
    (restrictedQuantile η w : ℝ) = 0 := by
  have hempty : rvQuantileSet η w = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨hxi, hwx⟩
    have hcx : rvQuantileCDF η x ≤ η.real univ := by
      rw [← rvQuantileCDF_top η 1 le_rfl]
      exact rvQuantileCDF_mono η hxi.2
    change w ≤ rvQuantileCDF η x at hwx
    linarith
  change max 0 (min 1 (sInf (rvQuantileSet η w))) = 0
  rw [hempty]
  simp

private theorem rvQuantile_measurable (η : Measure Level) [IsFiniteMeasure η] :
    Measurable (restrictedQuantile η) := by
  let m := η.real univ
  have hmono : Monotone (fun w : Iic m => (restrictedQuantile η w : ℝ)) := by
    intro w₁ w₂ h₁₂
    exact rvQuantile_mono η h₁₂ w₂.2
  have hsub : Measurable (fun w : ℝ => Set.projIic m w) := by
    change Measurable (fun w : ℝ => (⟨min m w, min_le_left m w⟩ : Iic m))
    exact Measurable.subtype_mk (measurable_const.min measurable_id)
  have hext : Measurable (fun w : ℝ =>
      (restrictedQuantile η (Set.projIic m w) : ℝ)) := hmono.measurable.comp hsub
  have hval : Measurable (fun w : ℝ =>
      if w ≤ m then (restrictedQuantile η (Set.projIic m w) : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic hext measurable_const
  have hEq : (fun w : ℝ => (restrictedQuantile η w : ℝ)) =
      (fun w => if w ≤ m then (restrictedQuantile η (Set.projIic m w) : ℝ) else 0) := by
    funext w
    by_cases hw : w ≤ m
    · simp [hw, Set.projIic_of_mem, m]
    · have hz : (restrictedQuantile η w : ℝ) = 0 :=
        rvQuantile_zero_of_mass_lt η (lt_of_not_ge hw)
      simp [hw, hz]
  have hval' : Measurable (fun w : ℝ => (restrictedQuantile η w : ℝ)) := by
    rw [hEq]
    exact hval
  exact Measurable.subtype_mk hval'

private theorem rvQuantile_sublevel_iff (η : Measure Level) [IsFiniteMeasure η]
    {w : ℝ} (hwm : w ≤ η.real univ) (x : Level) :
    (restrictedQuantile η w : ℝ) ≤ x ↔ w ≤ rvQuantileCDF η x := by
  let A := rvQuantileSet η w
  have hA : A.Nonempty := by
    refine ⟨1, ?_⟩
    change 1 ∈ rvQuantileSet η w
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change w ≤ rvQuantileCDF η 1
    rw [rvQuantileCDF_top η 1 le_rfl]
    exact hwm
  have hbA : BddBelow A := ⟨0, by
    intro y hy
    exact hy.1.1⟩
  have hlow : 0 ≤ sInf A := le_csInf hA (by
    intro y hy
    exact hy.1.1)
  have h1 : 1 ∈ A := by
    change 1 ∈ rvQuantileSet η w
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    change w ≤ rvQuantileCDF η 1
    rw [rvQuantileCDF_top η 1 le_rfl]
    exact hwm
  have hupp : sInf A ≤ 1 := csInf_le hbA h1
  have hproj : (restrictedQuantile η w : ℝ) = sInf A := by
    change (Set.projIcc 0 1 (by norm_num : (0:ℝ) ≤ 1) (sInf A) : ℝ) = sInf A
    rw [Set.projIcc_of_mem (by norm_num : (0:ℝ) ≤ 1)
      (show sInf A ∈ Icc 0 1 from ⟨hlow, hupp⟩)]
  constructor
  · intro hq
    have hq' : sInf A ≤ x := by simpa [hproj] using hq
    by_contra hnot
    have hxF : rvQuantileCDF η x < w := lt_of_not_ge hnot
    let S : ℕ → Set Level := fun n => {q | (q : ℝ) ≤ x + 1 / ((n:ℝ) + 1)}
    have hant : Antitone S := by
      intro n k hnk q hq
      have hden : (n:ℝ) + 1 ≤ (k:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
      have hrec : 1 / ((k:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hden
      change (q:ℝ) ≤ x + 1 / ((n:ℝ) + 1)
      have hq' : (q:ℝ) ≤ x + 1 / ((k:ℝ) + 1) := hq
      linarith
    have hSmeas (n : ℕ) : MeasurableSet (S n) := by
      change MeasurableSet (Subtype.val ⁻¹' Iic (x + 1 / ((n:ℝ) + 1)))
      exact measurableSet_Iic.preimage measurable_subtype_coe
    have hinter : (⋂ n : ℕ, S n) = {q : Level | (q:ℝ) ≤ x} := by
      ext q
      simp only [Set.mem_iInter, S, Set.mem_setOf_eq]
      constructor
      · intro h
        by_contra hqx
        have hd : 0 < (q:ℝ) - x := sub_pos.mpr (lt_of_not_ge hqx)
        obtain ⟨n, hn⟩ := exists_nat_gt (((q:ℝ) - x)⁻¹)
        have hn0 : 0 < (n:ℝ) := by
          have hp : 0 < (((q:ℝ) - x)⁻¹) := inv_pos.mpr hd
          exact lt_trans hp hn
        have hrec : 1 / (n:ℝ) < (q:ℝ) - x := by
          have := one_div_lt_one_div_of_lt (inv_pos.mpr hd) hn
          simpa [one_div, inv_inv] using this
        have hrec' : 1 / ((n:ℝ) + 1) ≤ 1 / (n:ℝ) := by
          apply one_div_le_one_div_of_le hn0
          linarith
        have hqn := h n
        linarith
      · intro hq n
        have hnpos : 0 ≤ 1 / ((n:ℝ) + 1) := by positivity
        exact le_add_of_nonneg_right hnpos |>.trans (by linarith [hq])
    have hfinS : ∃ n, η (S n) ≠ ∞ := by
      refine ⟨0, ne_of_lt ?_⟩
      apply (measure_mono (subset_univ (S 0))).trans_lt
      exact IsFiniteMeasure.measure_univ_lt_top
    have hcont := tendsto_measure_iInter_atTop (μ := η) (s := S)
      (fun n => (hSmeas n).nullMeasurableSet) hant hfinS
    have hfinLim : η (⋂ n, S n) ≠ ∞ := by
      apply ne_of_lt
      apply (measure_mono (subset_univ _)).trans_lt
      exact IsFiniteMeasure.measure_univ_lt_top
    have hcontReal : Tendsto (fun n => (η (S n)).toReal) atTop
        (nhds (rvQuantileCDF η x)) := by
      have hcont' := (ENNReal.tendsto_toReal hfinLim).comp hcont
      convert hcont' using 1
      · funext n
        rfl
      · rw [hinter]
        rfl
    have hbound (n : ℕ) : w ≤ (η (S n)).toReal := by
      have hsInf : sInf A < x + 1 / ((n:ℝ) + 1) := by
        have hpos' : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      obtain ⟨y, hyA, hyl⟩ := exists_lt_of_csInf_lt hA hsInf
      have hwy : w ≤ rvQuantileCDF η y := by
        change y ∈ rvQuantileSet η w at hyA
        exact hyA.2
      have hle := rvQuantileCDF_mono η (le_of_lt hyl)
      change w ≤ rvQuantileCDF η (x + 1 / ((n:ℝ) + 1))
      exact hwy.trans hle
    have hlim : rvQuantileCDF η x ∈ Ici w :=
      isClosed_Ici.mem_of_tendsto hcontReal (Filter.Eventually.of_forall hbound)
    exact not_lt_of_ge hlim hxF
  · intro hw
    rw [hproj]
    exact csInf_le hbA (by
      change (x : ℝ) ∈ rvQuantileSet η w
      exact ⟨x.2, hw⟩)

private theorem rvRankSlice_eq (η : Measure Level) [IsFiniteMeasure η] :
    rankSlice η 0 (η.real univ) = η := by
  let m : ℝ := η.real univ
  let q := restrictedQuantile η
  have hq : Measurable q := rvQuantile_measurable η
  have htop (x : ℝ) (hx : 1 ≤ x) : rvQuantileCDF η x = m := by
    simpa [m] using rvQuantileCDF_top η x hx
  have hFle (a : Level) : rvQuantileCDF η (a : ℝ) ≤ m := by
    rw [← htop 1 le_rfl]
    exact rvQuantileCDF_mono η a.property.2
  have hfiniteRank : IsFiniteMeasure (rankSlice η 0 m) := by
    refine ⟨?_⟩
    rw [rankSlice, Measure.map_apply hq MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure (rankSlice η 0 m) := hfiniteRank
  apply Measure.ext_of_Iic
  intro a
  have hFid : rvQuantileCDF η (a : ℝ) = η.real (Iic a) := rfl
  by_cases hFm : rvQuantileCDF η (a : ℝ) < m
  · have hpre : (q ⁻¹' Iic a) ∩ Ioo 0 m = Ioc 0 (rvQuantileCDF η (a : ℝ)) := by
      ext w
      constructor
      · intro hw
        rcases hw with ⟨hqa, hwm⟩
        change (q w : ℝ) ≤ a at hqa
        exact ⟨hwm.1, (rvQuantile_sublevel_iff η (le_of_lt hwm.2) a).mp hqa⟩
      · intro hw
        rcases hw with ⟨hw0, hwF⟩
        constructor
        · change (q w : ℝ) ≤ a
          apply (rvQuantile_sublevel_iff η (le_trans hwF (le_of_lt hFm)) a).mpr
          exact hwF
        · exact ⟨hw0, lt_of_le_of_lt hwF hFm⟩
    rw [rankSlice, Measure.map_apply hq measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage hq), hpre,
      Real.volume_Ioc, sub_zero]
    simp [hFid, MeasureTheory.ofReal_measureReal]
  · have hmF : rvQuantileCDF η (a : ℝ) = m := le_antisymm (hFle a) (le_of_not_gt hFm)
    have hpre : (q ⁻¹' Iic a) ∩ Ioo 0 m = Ioo 0 m := by
      ext w
      constructor
      · exact fun hw => hw.2
      · intro hw
        constructor
        · change (q w : ℝ) ≤ a
          apply (rvQuantile_sublevel_iff η (le_of_lt hw.2) a).mpr
          rw [hmF]
          exact le_of_lt hw.2
        · exact hw
    rw [rankSlice, Measure.map_apply hq measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage hq), hpre,
      Real.volume_Ioo, sub_zero, ← hmF, hFid, MeasureTheory.ofReal_measureReal]

private theorem rv_min_two_le (a y : ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    min a (2 * y) ≤ 2 * min a y := by
  rcases le_total a y with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact min_le_right _ _

private theorem rv_min_add_le (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min a (x + y) ≤ min a x + min a y := by
  rcases le_total a x with h1 | h1 <;> rcases le_total a y with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    linarith [min_le_left a (x + y)]
  · rw [min_eq_left h1, min_eq_right h2]
    linarith [min_le_left a (x + y)]
  · rw [min_eq_right h1, min_eq_left h2]
    linarith [min_le_left a (x + y)]
  · rw [min_eq_right h1, min_eq_right h2]
    linarith [min_le_right a (x + y)]

private theorem rvE_bounds (D : Trial) (x : Level) :
    0 ≤ expectedSelfOverlap D x ∧ expectedSelfOverlap D x ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) x

private def rvV (D : Trial) (x : Level) : ℝ :=
  ∫ z, centeredSelf D x z ^ 2 ∂physicalLaw D

private theorem rvV_bounds (D : Trial) (hN : 0 < D.N) (x : Level) :
    0 ≤ rvV D x ∧ rvV D x ≤ 1 := by
  constructor
  · exact integral_nonneg (fun z => sq_nonneg _)
  · have hpt : ∀ z, centeredSelf D x z ^ 2 ≤ 1 := by
      intro z
      have h1 := vectorSelfOverlap_bounds hN D.profile.val D.β (oldTime D) (oldTimeBound D) x z
      have h2 := rvE_bounds D x
      have h3 : centeredSelf D x z = vectorSelfOverlap (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) x z - expectedSelfOverlap D x := rfl
      rw [h3]
      nlinarith [h1.1, h1.2, h2.1, h2.2]
    calc rvV D x ≤ ∫ z, (1:ℝ) ∂physicalLaw D :=
          integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
            (integrable_const (1:ℝ)) (ae_of_all _ hpt)
      _ = 1 := by simp

private theorem rvQ_le (η : Measure Level) [IsFiniteMeasure η] {a b : ℝ} (h : a ≤ b)
    (hb : b ≤ η.real univ) : restrictedQuantile η a ≤ restrictedQuantile η b := by
  exact_mod_cast rvQuantile_mono η h hb

private theorem rv_exists_Ioo {p : ℝ → Prop} {a b : ℝ} (hab : a < b)
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo a b)), p x) : ∃ x ∈ Ioo a b, p x := by
  have hne : volume.restrict (Ioo a b) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict (Ioo a b))) := ae_neBot.2 hne
  obtain ⟨x, hx, hpx⟩ := ((ae_restrict_mem measurableSet_Ioo).and hp).exists
  exact ⟨x, hx, hpx⟩

private theorem rvWindowMean_bounds (D : Trial) (η : Measure Level) [IsFiniteMeasure η]
    (he : Measurable (expectedSelfOverlap D))
    (l r A B : ℝ) (hlr : l < r)
    (hRange : ∀ v ∈ Ioo l r, expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A B)
    (hprob : IsProbabilityMeasure (windowLaw η l r)) :
    A ≤ windowMean D (windowLaw η l r) ∧ windowMean D (windowLaw η l r) ≤ B := by
  have hq : Measurable (restrictedQuantile η) := rvQuantile_measurable η
  have hRangeRank : ∀ᵐ v ∂(volume.restrict (Ioo l r)),
      expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact hRange v hv
  have hRangeMap : ∀ᵐ w ∂((volume.restrict (Ioo l r)).map (restrictedQuantile η)),
      expectedSelfOverlap D w ∈ Icc A B :=
    (ae_map_iff (p := fun w => expectedSelfOverlap D w ∈ Icc A B) hq.aemeasurable
      (he measurableSet_Icc)).2 hRangeRank
  have hRangePi : ∀ᵐ w ∂(windowLaw η l r), expectedSelfOverlap D w ∈ Icc A B := by
    change ∀ᵐ w ∂((ENNReal.ofReal (r - l))⁻¹ • (volume.restrict (Ioo l r)).map
      (restrictedQuantile η)), expectedSelfOverlap D w ∈ Icc A B
    exact hRangeMap.filter_mono (Measure.ae_smul_measure_le _)
  haveI : IsProbabilityMeasure (windowLaw η l r) := hprob
  have hEint : Integrable (expectedSelfOverlap D) (windowLaw η l r) := by
    apply Integrable.of_bound he.aestronglyMeasurable 1
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (rvE_bounds D w).1]
      exact (rvE_bounds D w).2
  have hLower := integral_mono_ae (integrable_const A) hEint (hRangePi.mono fun w hw => hw.1)
  have hUpper := integral_mono_ae hEint (integrable_const B) (hRangePi.mono fun w hw => hw.2)
  constructor
  · simpa [windowMean, integral_const] using hLower
  · simpa [windowMean, integral_const] using hUpper

private theorem rv_sq_bound (x w μL μR sL sR : ℝ) (hw : 0 ≤ w) (hμL : -w ≤ μL)
    (hμR : μR ≤ w) (hzL : μL + sL ≤ x) (hzR : x ≤ μR + sR) :
    x ^ 2 ≤ 2 * w ^ 2 + (2 * sL ^ 2 + 2 * sR ^ 2) := by
  have hx1 : -w + sL ≤ x := by linarith
  have hx2 : x ≤ w + sR := by linarith
  rcases le_total 0 x with hx0 | hx0
  · nlinarith [mul_le_mul hx2 hx2 hx0 (le_trans hx0 hx2), sq_nonneg (w - sR), sq_nonneg sL]
  · have hneg : 0 ≤ -x := neg_nonneg.mpr hx0
    have hle : -x ≤ w - sL := by linarith
    nlinarith [mul_le_mul hle hle hneg (by linarith), sq_nonneg (w + sL), sq_nonneg sR]

private theorem rvLocal (D : Trial) (hWindows : RestrictedWindowsStatement)
    (hEmeas : Measurable (expectedSelfOverlap D))
    (j : ℕ) (η : Measure Level) [IsFiniteMeasure η] (hMoment : MomentTrial D)
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (mass : ℝ) (hMass : 0 < mass)
    (hmassEq : mass = clockMass D.N D.β D.ρ * bandValue D.s j)
    (m : ℝ) (hm : η.real univ = m)
    (A B l u r : ℝ) (hl0 : 0 ≤ l) (hlu : l < u) (hur : u < r) (hrm : r ≤ m)
    (hLeftRange : ∀ v ∈ Ioo l u, expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A B)
    (hRightRange : ∀ v ∈ Ioo u r, expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A B)
    (hAtRange : expectedSelfOverlap D (restrictedQuantile η u) ∈ Icc A B) :
    rvV D (restrictedQuantile η u) ≤
      2 * (B - A) ^ 2 + 32 / (mass * (u - l)) + 32 / (mass * (r - u)) := by
  have hN : 0 < D.N := by have := hMoment.1; omega
  have hu0 : 0 < u := lt_of_le_of_lt hl0 hlu
  have hum : u < η.real univ := by rw [hm]; linarith
  have hleft := hWindows D j η hMoment hEtaDom l u hl0 hlu (by rw [hm]; linarith)
  have hright := hWindows D j η hMoment hEtaDom u r hu0.le hur (by rw [hm]; exact hrm)
  rcases hleft with ⟨hprobL, _, fL, _, _, _, hforallL⟩
  rcases hright with ⟨hprobR, _, fR, _, _, _, hforallR⟩
  have hLeftMean := rvWindowMean_bounds D η hEmeas l u A B hlu hLeftRange hprobL
  have hRightMean := rvWindowMean_bounds D η hEmeas u r A B hur hRightRange hprobR
  rcases hforallL u hu0 hum with ⟨hmemL, henergyL, _, hcompareL⟩
  rcases hforallR u hu0 hum with ⟨hmemR, henergyR, hcompareR, _⟩
  have henergyL' : (∫ z, (projectedWindowScore D (restrictedQuantile η u) (windowLaw η l u) z) ^ 2
      ∂physicalLaw D) ≤ 16 / (mass * (u - l)) := by
    rw [hmassEq]
    exact henergyL
  have henergyR' : (∫ z, (projectedWindowScore D (restrictedQuantile η u) (windowLaw η u r) z) ^ 2
      ∂physicalLaw D) ≤ 16 / (mass * (r - u)) := by
    rw [hmassEq]
    exact henergyR
  have hcompL : ∀ᵐ z ∂physicalLaw D,
      windowMean D (windowLaw η l u) - expectedSelfOverlap D (restrictedQuantile η u)
        + projectedWindowScore D (restrictedQuantile η u) (windowLaw η l u) z
        ≤ centeredSelf D (restrictedQuantile η u) z := hcompareL le_rfl
  have hcompR : ∀ᵐ z ∂physicalLaw D,
      centeredSelf D (restrictedQuantile η u) z
        ≤ windowMean D (windowLaw η u r) - expectedSelfOverlap D (restrictedQuantile η u)
          + projectedWindowScore D (restrictedQuantile η u) (windowLaw η u r) z :=
    hcompareR le_rfl
  have hdiffL := abs_le.mp (show |windowMean D (windowLaw η l u)
      - expectedSelfOverlap D (restrictedQuantile η u)| ≤ B - A by
    rw [abs_le]
    constructor <;> linarith [hLeftMean.1, hLeftMean.2, hAtRange.1, hAtRange.2])
  have hdiffR := abs_le.mp (show |windowMean D (windowLaw η u r)
      - expectedSelfOverlap D (restrictedQuantile η u)| ≤ B - A by
    rw [abs_le]
    constructor <;> linarith [hRightMean.1, hRightMean.2, hAtRange.1, hAtRange.2])
  have hw0 : 0 ≤ B - A := by linarith [hAtRange.1, hAtRange.2]
  have hCenterLp : MemLp (centeredSelf D (restrictedQuantile η u)) 2 (physicalLaw D) := by
    have hX : Measurable (fun z => vectorSelfOverlap (n := D.N) D.profile.val D.β
        (oldTime D) (oldTimeBound D) (restrictedQuantile η u) z) :=
      measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) _
    refine MemLp.of_bound (hX.sub measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun z => ?_)
    have h1 := vectorSelfOverlap_bounds hN D.profile.val D.β (oldTime D) (oldTimeBound D)
      (restrictedQuantile η u) z
    have h2 := rvE_bounds D (restrictedQuantile η u)
    rw [Real.norm_eq_abs, abs_le]
    unfold centeredSelf selfOverlap
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hpoint : ∀ᵐ z ∂physicalLaw D,
      centeredSelf D (restrictedQuantile η u) z ^ 2 ≤
        2 * (B - A) ^ 2 + (2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η l u) z) ^ 2 + 2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η u r) z) ^ 2) := by
    filter_upwards [hcompL, hcompR] with z hzL hzR
    exact rv_sq_bound _ (B - A) _ _ _ _ hw0 hdiffL.1 hdiffR.2 hzL hzR
  have hsumInt : ∫ z, (2 * (B - A) ^ 2 + (2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η l u) z) ^ 2 + 2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η u r) z) ^ 2)) ∂physicalLaw D
      = 2 * (B - A) ^ 2 + (2 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η l u) z) ^ 2 ∂physicalLaw D
        + 2 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η u r) z) ^ 2 ∂physicalLaw D) := by
    have h1 : Integrable (fun z => 2 * (projectedWindowScore D (restrictedQuantile η u)
        (windowLaw η l u) z) ^ 2) (physicalLaw D) := hmemL.integrable_sq.const_mul 2
    have h2 : Integrable (fun z => 2 * (projectedWindowScore D (restrictedQuantile η u)
        (windowLaw η u r) z) ^ 2) (physicalLaw D) := hmemR.integrable_sq.const_mul 2
    have h12 : Integrable (fun z => 2 * (projectedWindowScore D (restrictedQuantile η u)
        (windowLaw η l u) z) ^ 2 + 2 * (projectedWindowScore D (restrictedQuantile η u)
        (windowLaw η u r) z) ^ 2) (physicalLaw D) := h1.add h2
    rw [integral_add (integrable_const _) h12, integral_const, integral_add h1 h2,
      integral_const_mul, integral_const_mul, probReal_univ, one_smul]
  have hgI : Integrable (fun z => 2 * (B - A) ^ 2 + (2 * (projectedWindowScore D
      (restrictedQuantile η u) (windowLaw η l u) z) ^ 2 + 2 * (projectedWindowScore D
      (restrictedQuantile η u) (windowLaw η u r) z) ^ 2)) (physicalLaw D) :=
    (integrable_const _).add (by
      have h1 : Integrable (fun z => 2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η l u) z) ^ 2) (physicalLaw D) := hmemL.integrable_sq.const_mul 2
      have h2 : Integrable (fun z => 2 * (projectedWindowScore D (restrictedQuantile η u)
          (windowLaw η u r) z) ^ 2) (physicalLaw D) := hmemR.integrable_sq.const_mul 2
      exact h1.add h2)
  have hInt := integral_mono_ae hCenterLp.integrable_sq hgI hpoint
  have eL : 2 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
      (windowLaw η l u) z) ^ 2 ∂physicalLaw D ≤ 32 / (mass * (u - l)) := by
    have : 32 / (mass * (u - l)) = 2 * (16 / (mass * (u - l))) := by ring
    rw [this]
    linarith
  have eR : 2 * ∫ z, (projectedWindowScore D (restrictedQuantile η u)
      (windowLaw η u r) z) ^ 2 ∂physicalLaw D ≤ 32 / (mass * (r - u)) := by
    have : 32 / (mass * (r - u)) = 2 * (16 / (mass * (r - u))) := by ring
    rw [this]
    linarith
  show ∫ z, centeredSelf D (restrictedQuantile η u) z ^ 2 ∂physicalLaw D ≤ _
  linarith [hInt, hsumInt, eL, eR]

private theorem rvEssRange (D : Trial) (hEmono : Monotone (expectedSelfOverlap D))
    (hEmeas : Measurable (expectedSelfOverlap D)) (η : Measure Level) [IsFiniteMeasure η]
    (w : ℝ) (hw : w ∈ Ioo 0 (η.real univ)) :
    essInf (expectedSelfOverlap D) η ≤ expectedSelfOverlap D (restrictedQuantile η w) ∧
      expectedSelfOverlap D (restrictedQuantile η w) ≤ essSup (expectedSelfOverlap D) η := by
  have hηP : η = (volume.restrict (Ioo 0 (η.real univ))).map (restrictedQuantile η) :=
    (rvRankSlice_eq η).symm
  have hqm : Measurable (restrictedQuantile η) := rvQuantile_measurable η
  have hbdUp : IsBoundedUnder (· ≤ ·) (ae η) (expectedSelfOverlap D) :=
    isBoundedUnder_of ⟨1, fun x => (rvE_bounds D x).2⟩
  have hbdLo : IsBoundedUnder (· ≥ ·) (ae η) (expectedSelfOverlap D) :=
    isBoundedUnder_of ⟨0, fun x => (rvE_bounds D x).1⟩
  have hSup : ∀ᵐ x ∂η, expectedSelfOverlap D x ≤ essSup (expectedSelfOverlap D) η :=
    ae_le_essSup hbdUp
  have hInf : ∀ᵐ x ∂η, essInf (expectedSelfOverlap D) η ≤ expectedSelfOverlap D x :=
    ae_essInf_le hbdLo
  obtain ⟨S, hS⟩ : ∃ S, S = essSup (expectedSelfOverlap D) η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = essInf (expectedSelfOverlap D) η := ⟨_, rfl⟩
  rw [← hS] at hSup
  rw [← hL] at hInf
  have hSupP : ∀ᵐ x ∂(volume.restrict (Ioo 0 (η.real univ))),
      expectedSelfOverlap D (restrictedQuantile η x) ≤ S := by
    have h := hSup
    rw [hηP] at h
    exact (ae_map_iff (p := fun x => expectedSelfOverlap D x ≤ S) hqm.aemeasurable
      (measurableSet_le hEmeas measurable_const)).1 h
  have hInfP : ∀ᵐ x ∂(volume.restrict (Ioo 0 (η.real univ))),
      L ≤ expectedSelfOverlap D (restrictedQuantile η x) := by
    have h := hInf
    rw [hηP] at h
    exact (ae_map_iff (p := fun x => L ≤ expectedSelfOverlap D x) hqm.aemeasurable
      (measurableSet_le measurable_const hEmeas)).1 h
  constructor
  · obtain ⟨w', hw', hw'L⟩ := rv_exists_Ioo hw.1
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hw.2.le) hInfP)
    have hmono : expectedSelfOverlap D (restrictedQuantile η w')
        ≤ expectedSelfOverlap D (restrictedQuantile η w) :=
      hEmono (rvQ_le η hw'.2.le hw.2.le)
    rw [← hL]
    exact hw'L.trans hmono
  · obtain ⟨w', hw', hw'S⟩ := rv_exists_Ioo hw.2
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hw.1.le) hSupP)
    have hmono : expectedSelfOverlap D (restrictedQuantile η w)
        ≤ expectedSelfOverlap D (restrictedQuantile η w') :=
      hEmono (rvQ_le η hw'.1.le hw'.2.le)
    rw [← hS]
    exact hmono.trans hw'S

private theorem rvDiam_nonneg (D : Trial) (η : Measure Level) [IsFiniteMeasure η]
    (hpos : 0 < η.real univ) : 0 ≤ restrictedMeanDiameter D η := by
  have hne : η ≠ 0 := by
    intro h
    simp [h] at hpos
  haveI : NeBot (ae η) := ae_neBot.2 hne
  have hbdUp : IsBoundedUnder (· ≤ ·) (ae η) (expectedSelfOverlap D) :=
    isBoundedUnder_of ⟨1, fun x => (rvE_bounds D x).2⟩
  have hbdLo : IsBoundedUnder (· ≥ ·) (ae η) (expectedSelfOverlap D) :=
    isBoundedUnder_of ⟨0, fun x => (rvE_bounds D x).1⟩
  obtain ⟨x, hx1, hx2⟩ := ((ae_essInf_le hbdLo).and (ae_le_essSup hbdUp)).exists
  unfold restrictedMeanDiameter
  linarith

private theorem rvFiniteOf (D : Trial) (j : ℕ) (η : Measure Level)
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j)) :
    η univ ≤ ENNReal.ofReal (1 - D.s) := by
  have h1 := (Measure.le_iff'.mp hEtaDom) univ
  rw [Measure.restrict_apply_univ] at h1
  have hfree : freeMeasure D univ = ENNReal.ofReal (1 - D.s) :=
    parisiFreeMeasure_univ D.profile.val D.s
  have h2 : freeMeasure D (cdfBand D j) ≤ freeMeasure D univ := measure_mono (subset_univ _)
  exact h1.trans (h2.trans (le_of_eq hfree))

private theorem rvBinBound (D : Trial) (hMoment : MomentTrial D)
    (hWindows : RestrictedWindowsStatement) (hEmeas : Measurable (expectedSelfOverlap D))
    (j : ℕ) (η : Measure Level) [IsFiniteMeasure η]
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (mass : ℝ) (hMass : 0 < mass) (hmassEq : mass = clockMass D.N D.β D.ρ * bandValue D.s j)
    (m : ℝ) (hm : η.real univ = m) (B : Set ℝ) (hBI : B ⊆ Ioo 0 m) (hB : B.OrdConnected)
    (A d τ : ℝ) (hd : 0 < d) (hdτ : 4 * d ^ 2 ≤ τ) (hτ : 0 < τ)
    (hA : ∀ w ∈ B, expectedSelfOverlap D (restrictedQuantile η w) ∈ Icc A (A + d)) :
    volume.real {w | w ∈ B ∧ τ < rvV D (restrictedQuantile η w)} ≤ 256 * (1 / mass) / τ := by
  have hR : 0 ≤ 256 * (1 / mass) / τ :=
    div_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr hMass.le)) hτ.le
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · have hE : {w | w ∈ B ∧ τ < rvV D (restrictedQuantile η w)} = ∅ := by
      ext w
      simp [hBe]
    rw [hE]
    simpa using hR
  have hbddB : BddBelow B := ⟨0, fun w hw => (hBI hw).1.le⟩
  have hbddA : BddAbove B := ⟨m, fun w hw => (hBI hw).2.le⟩
  have hl : ∀ w ∈ B, sInf B ≤ w := fun w hw => csInf_le hbddB hw
  have hr : ∀ w ∈ B, w ≤ sSup B := fun w hw => le_csSup hbddA hw
  have hl0 : 0 ≤ sInf B := le_csInf hBne fun w hw => (hBI hw).1.le
  have hrm : sSup B ≤ m := csSup_le hBne fun w hw => (hBI hw).2.le
  have hsub_ioo : Ioo (sInf B) (sSup B) ⊆ B := by
    intro v hv
    obtain ⟨x, hxB, hxv⟩ := exists_lt_of_csInf_lt hBne hv.1
    obtain ⟨y, hyB, hvy⟩ := exists_lt_of_lt_csSup hBne hv.2
    exact hB.out hxB hyB ⟨hxv.le, hvy.le⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 128 * (1 / mass) / τ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos (by norm_num) (one_div_pos.mpr hMass)) hτ
  have hcm : τ / 4 * (mass * c) = 32 := by
    rw [hc]
    field_simp
    ring
  have hsub : {w | w ∈ B ∧ τ < rvV D (restrictedQuantile η w)} ⊆
      Icc (sInf B) (sInf B + c) ∪ Icc (sSup B - c) (sSup B) := by
    rintro w ⟨hwB, hwV⟩
    have hwl := hl w hwB
    have hwr := hr w hwB
    by_cases h1 : w ≤ sInf B + c
    · exact Or.inl ⟨hwl, h1⟩
    by_cases h2 : sSup B - c ≤ w
    · exact Or.inr ⟨h2, hwr⟩
    exfalso
    push_neg at h1 h2
    have hlw : sInf B < w := by linarith
    have hwr' : w < sSup B := by linarith
    have hLeft : ∀ v ∈ Ioo (sInf B) w,
        expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A (A + d) :=
      fun v hv => hA v (hsub_ioo ⟨hv.1, hv.2.trans hwr'⟩)
    have hRight : ∀ v ∈ Ioo w (sSup B),
        expectedSelfOverlap D (restrictedQuantile η v) ∈ Icc A (A + d) :=
      fun v hv => hA v (hsub_ioo ⟨hlw.trans hv.1, hv.2⟩)
    have hloc := rvLocal D hWindows hEmeas j η hMoment hEtaDom mass hMass hmassEq m hm A (A + d)
      (sInf B) w (sSup B) hl0 hlw hwr' hrm hLeft hRight (hA w hwB)
    have e0 : 2 * ((A + d) - A) ^ 2 ≤ τ / 2 := by
      have h : ((A + d) - A) ^ 2 = d ^ 2 := by ring
      rw [h]
      linarith
    have e1 : 32 / (mass * (w - sInf B)) < τ / 4 := by
      have hp1 : 0 < mass * (w - sInf B) := mul_pos hMass (by linarith)
      rw [div_lt_iff₀ hp1]
      have hcw : c < w - sInf B := by linarith
      have h3 : mass * c < mass * (w - sInf B) := mul_lt_mul_of_pos_left hcw hMass
      have h4 := mul_lt_mul_of_pos_left h3 (show (0:ℝ) < τ / 4 by linarith)
      linarith
    have e2 : 32 / (mass * (sSup B - w)) < τ / 4 := by
      have hp2 : 0 < mass * (sSup B - w) := mul_pos hMass (by linarith)
      rw [div_lt_iff₀ hp2]
      have hcw : c < sSup B - w := by linarith
      have h3 : mass * c < mass * (sSup B - w) := mul_lt_mul_of_pos_left hcw hMass
      have h4 := mul_lt_mul_of_pos_left h3 (show (0:ℝ) < τ / 4 by linarith)
      linarith
    linarith [hloc, e0, e1, e2]
  have hI1 : volume.real (Icc (sInf B) (sInf B + c)) = c := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hI2 : volume.real (Icc (sSup B - c) (sSup B)) = c := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc volume.real {w | w ∈ B ∧ τ < rvV D (restrictedQuantile η w)}
      ≤ volume.real (Icc (sInf B) (sInf B + c) ∪ Icc (sSup B - c) (sSup B)) :=
        measureReal_mono hsub (ne_of_lt ((measure_union_le _ _).trans_lt
          (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)))
    _ ≤ volume.real (Icc (sInf B) (sInf B + c)) + volume.real (Icc (sSup B - c) (sSup B)) :=
        measureReal_union_le _ _
    _ = 256 * (1 / mass) / τ := by
        rw [hI1, hI2, hc]
        ring

private theorem rvBandLe (D : Trial) (j : ℕ) (η : Measure Level)
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j)) (hpos : 0 < η.real univ) :
    bandValue D.s j ≤ 1 := by
  by_contra hv
  push_neg at hv
  have hempty : cdfBand D j = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    simp only [cdfBand, Set.mem_setOf_eq] at hq
    linarith [hq.1]
  have h0 : η ≤ (freeMeasure D).restrict ∅ := by
    rw [← hempty]
    exact hEtaDom
  have hz : η univ = 0 :=
    le_antisymm (by simpa [Measure.restrict_empty] using (Measure.le_iff'.mp h0) univ) zero_le
  simp [measureReal_def, hz] at hpos

private theorem rvBinsBound (D : Trial) (hMoment : MomentTrial D)
    (hWindows : RestrictedWindowsStatement)
    (hEmono : Monotone (expectedSelfOverlap D)) (hEmeas : Measurable (expectedSelfOverlap D))
    (j : ℕ) (η : Measure Level) [IsFiniteMeasure η]
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (mass : ℝ) (hMass : 0 < mass) (hmassEq : mass = clockMass D.N D.β D.ρ * bandValue D.s j)
    (m : ℝ) (hm : η.real univ = m) (hpos : 0 < m)
    (hΔ : 0 ≤ restrictedMeanDiameter D η) (τ : ℝ) (hτ : 0 < τ) :
    (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)} ≤
      256 * (2 * (1 / mass)) / τ + 1024 * (1 / mass) * restrictedMeanDiameter D η *
        τ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = √τ / 2 := ⟨_, rfl⟩
  have hdpos : 0 < d := by
    rw [hd_def]
    exact div_pos (Real.sqrt_pos.mpr hτ) two_pos
  have hd4 : 4 * d ^ 2 ≤ τ := by
    rw [hd_def, div_pow, Real.sq_sqrt hτ.le]
    apply le_of_eq
    ring
  obtain ⟨f, hf_def⟩ : ∃ f : ℝ → ℝ,
      f = fun w => expectedSelfOverlap D (restrictedQuantile η (min w m)) := ⟨_, rfl⟩
  have hfmono : Monotone f := by
    intro w1 w2 h12
    rw [hf_def]
    exact hEmono (rvQ_le η (min_le_min_right m h12) (by rw [hm]; exact min_le_right _ _))
  have hfI : ∀ w ∈ Ioo (0:ℝ) m, f w = expectedSelfOverlap D (restrictedQuantile η w) := by
    intro w hw
    rw [hf_def]
    simp only [min_eq_left hw.2.le]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = essInf (expectedSelfOverlap D) η := ⟨_, rfl⟩
  have hrange : ∀ w ∈ Ioo (0:ℝ) m, a ≤ f w ∧ f w ≤ a + restrictedMeanDiameter D η := by
    intro w hw
    rw [hfI w hw]
    have hw' : w ∈ Ioo (0:ℝ) (η.real univ) := by rw [hm]; exact hw
    obtain ⟨h1, h2⟩ := rvEssRange D hEmono hEmeas η w hw'
    refine ⟨by rw [ha]; exact h1, ?_⟩
    unfold restrictedMeanDiameter
    rw [ha]
    linarith
  have hcover : {w | w ∈ Ioo (0:ℝ) m ∧ τ < rvV D (restrictedQuantile η w)} ⊆
      ⋃ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
        {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧ τ < rvV D (restrictedQuantile η w)} := by
    rintro w ⟨hwI, hwV⟩
    have hlt := monotoneBinIndex_lt_count f a d (restrictedMeanDiameter D η) w hdpos
      ⟨(hrange w hwI).1, (hrange w hwI).2⟩
    simp only [Set.mem_iUnion]
    exact ⟨monotoneBinIndex f a d w, Finset.mem_range.mpr hlt, ⟨⟨hwI, rfl⟩, hwV⟩⟩
  have hbin : ∀ k : ℕ, volume.real {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧
      τ < rvV D (restrictedQuantile η w)} ≤ 256 * (1 / mass) / τ := by
    intro k
    refine rvBinBound D hMoment hWindows hEmeas j η hEtaDom mass hMass hmassEq m hm
      (monotoneFiniteBin (Ioo 0 m) f a d k) (monotoneFiniteBin_subset _ _ _ _ _)
      (monotoneFiniteBin_ordConnected _ ordConnected_Ioo f hfmono a d hdpos k)
      (a + k * d) d τ hdpos hd4 hτ ?_
    intro w hw
    have hwI := monotoneFiniteBin_subset _ _ _ _ _ hw
    have hlev := monotoneFiniteBin_level_range (Ioo 0 m) f a d hdpos
      (fun v hv => (hrange v hv).1) k w hw
    rw [← hfI w hwI]
    exact hlev
  have hPeq : (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)} =
      volume.real ({w | τ < rvV D (restrictedQuantile η w)} ∩ Ioo 0 m) := by
    rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ioo]
  have hsub2 : {w | τ < rvV D (restrictedQuantile η w)} ∩ Ioo 0 m ⊆
      ⋃ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
        {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧ τ < rvV D (restrictedQuantile η w)} := by
    intro w hw
    exact hcover ⟨hw.2, hw.1⟩
  have hUsub : (⋃ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
      {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧ τ < rvV D (restrictedQuantile η w)})
      ⊆ Ioo 0 m := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨k, _, hk⟩ := hw
    exact monotoneFiniteBin_subset _ _ _ _ _ hk.1
  have hcount : ((⌈restrictedMeanDiameter D η / d⌉₊ + 1 : ℕ) : ℝ) ≤
      restrictedMeanDiameter D η / d + 2 :=
    monotoneFiniteBins_count_bound d _ hdpos hΔ
  have hs : 0 < √τ := Real.sqrt_pos.mpr hτ
  have hpow : τ ^ (-(3 / 2 : ℝ)) = (τ * √τ)⁻¹ := by
    rw [Real.rpow_neg hτ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hτ,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have key : (restrictedMeanDiameter D η / d + 2) * (256 * (1 / mass) / τ) ≤
      256 * (2 * (1 / mass)) / τ + 1024 * (1 / mass) * restrictedMeanDiameter D η *
        τ ^ (-(3 / 2 : ℝ)) := by
    have hT : 0 ≤ (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hMass.le) hΔ) (Real.rpow_nonneg hτ.le _)
    have eq : (restrictedMeanDiameter D η / d + 2) * (256 * (1 / mass) / τ) =
        512 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)) +
          256 * (2 * (1 / mass)) / τ := by
      have hm0 : mass ≠ 0 := hMass.ne'
      have hτ' : τ ≠ 0 := hτ.ne'
      have hs0 : √τ ≠ 0 := hs.ne'
      rw [hpow, hd_def]
      field_simp
      ring
    rw [eq]
    nlinarith [hT]
  calc (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)}
      = volume.real ({w | τ < rvV D (restrictedQuantile η w)} ∩ Ioo 0 m) := hPeq
    _ ≤ volume.real (⋃ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
        {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧ τ < rvV D (restrictedQuantile η w)}) :=
        measureReal_mono hsub2 (ne_of_lt ((measure_mono hUsub).trans_lt measure_Ioo_lt_top))
    _ ≤ ∑ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
        volume.real {w | w ∈ monotoneFiniteBin (Ioo 0 m) f a d k ∧
          τ < rvV D (restrictedQuantile η w)} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (⌈restrictedMeanDiameter D η / d⌉₊ + 1),
        256 * (1 / mass) / τ := Finset.sum_le_sum fun k _ => hbin k
    _ = ((⌈restrictedMeanDiameter D η / d⌉₊ + 1 : ℕ) : ℝ) * (256 * (1 / mass) / τ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (restrictedMeanDiameter D η / d + 2) * (256 * (1 / mass) / τ) :=
        mul_le_mul_of_nonneg_right hcount
          (div_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr hMass.le)) hτ.le)
    _ ≤ _ := key

private theorem rvCore (D : Trial) (hMoment : MomentTrial D)
    (hEmono : Monotone (expectedSelfOverlap D)) (hEmeas : Measurable (expectedSelfOverlap D))
    (hWindows : RestrictedWindowsStatement) (j : ℕ) (η : Measure Level)
    (hEtaDom : η ≤ (freeMeasure D).restrict (cdfBand D j))
    (hpos : 0 < η.real univ) (hMass : 0 < clockMass D.N D.β D.ρ * bandValue D.s j) :
    integratedVariance D η ≤
      512 * (min (η.real univ) ((1 + max 0 (Real.log (η.real univ *
          (clockMass D.N D.β D.ρ * bandValue D.s j)))) /
          (clockMass D.N D.β D.ρ * bandValue D.s j)) +
        (restrictedMeanDiameter D η / (clockMass D.N D.β D.ρ * bandValue D.s j)) ^ (2 / 3 : ℝ) *
          (η.real univ) ^ (1 / 3 : ℝ)) := by
  have hN : 0 < D.N := by have := hMoment.1; omega
  haveI : IsFiniteMeasure η := ⟨lt_of_le_of_lt (rvFiniteOf D j η hEtaDom) ENNReal.ofReal_lt_top⟩
  have hΔ : 0 ≤ restrictedMeanDiameter D η := rvDiam_nonneg D η hpos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = η.real univ := ⟨_, rfl⟩
  obtain ⟨mass, hmassdef⟩ : ∃ mass : ℝ, mass = clockMass D.N D.β D.ρ * bandValue D.s j :=
    ⟨_, rfl⟩
  rw [← hm, ← hmassdef]
  rw [← hm] at hpos
  rw [← hmassdef] at hMass
  have hmη : η.real univ = m := hm.symm
  by_cases hV : AEStronglyMeasurable (rvV D) η
  swap
  · have h0 : integratedVariance D η = 0 := integral_undef (fun h => hV h.aestronglyMeasurable)
    rw [h0]
    have h1 : 0 ≤ min m ((1 + max 0 (Real.log (m * mass))) / mass) :=
      le_min hpos.le (div_nonneg (by have := le_max_left 0 (Real.log (m * mass)); linarith) hMass.le)
    have h2 : 0 ≤ (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hΔ hMass.le) _) (Real.rpow_nonneg hpos.le _)
    exact mul_nonneg (by norm_num) (add_nonneg h1 h2)
  have hqm : Measurable (restrictedQuantile η) := rvQuantile_measurable η
  have hηP : η = (volume.restrict (Ioo (0:ℝ) m)).map (restrictedQuantile η) := by
    rw [← hmη]
    exact (rvRankSlice_eq η).symm
  have hV' : AEStronglyMeasurable (rvV D)
      ((volume.restrict (Ioo (0:ℝ) m)).map (restrictedQuantile η)) := by
    rw [← hηP]
    exact hV
  have hint : ∫ x, rvV D x ∂η =
      ∫ w, rvV D (restrictedQuantile η w) ∂(volume.restrict (Ioo (0:ℝ) m)) := by
    conv_lhs => rw [hηP]
    exact integral_map hqm.aemeasurable hV'
  have hVq : AEStronglyMeasurable (fun w => rvV D (restrictedQuantile η w))
      (volume.restrict (Ioo (0:ℝ) m)) :=
    hV'.comp_aemeasurable hqm.aemeasurable
  have hIntVq : Integrable (fun w => rvV D (restrictedQuantile η w))
      (volume.restrict (Ioo (0:ℝ) m)) :=
    Integrable.of_bound hVq 1 (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (rvV_bounds D hN _).1]
      exact (rvV_bounds D hN _).2)
  have hlc := integral_layercake_unit_interval (volume.restrict (Ioo (0:ℝ) m))
    (fun w => rvV D (restrictedQuantile η w)) hIntVq
    (ae_of_all _ fun w => (rvV_bounds D hN _).1) (ae_of_all _ fun w => (rvV_bounds D hN _).2)
  have hsup : ∀ τ ∈ Ioo (0:ℝ) 1,
      (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)} ≤
        min m (256 * (2 * (1 / mass)) / τ) +
          min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ))) := by
    intro τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hbins := rvBinsBound D hMoment hWindows hEmono hEmeas j η hEtaDom mass hMass hmassdef
      m hmη hpos hΔ τ hτ0
    have htop : (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)}
        ≤ m := by
      calc _ ≤ (volume.restrict (Ioo (0:ℝ) m)).real univ := measureReal_mono (subset_univ _)
        _ = m := by
          rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith)]
          ring
    have hR1 : 0 ≤ 256 * (2 * (1 / mass)) / τ :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (one_div_nonneg.mpr hMass.le))) hτ0.le
    have hR2 : 0 ≤ 1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr hMass.le)) hΔ)
        (Real.rpow_nonneg hτ0.le _)
    exact (le_min htop hbins).trans (rv_min_add_le m _ _ hpos.le hR1 hR2)

  have hb : 0 ≤ 1024 * (1 / mass) * restrictedMeanDiameter D η :=
    mul_nonneg (mul_nonneg (by norm_num) (one_div_nonneg.mpr hMass.le)) hΔ
  have hI1 : IntegrableOn (fun τ : ℝ => min m (256 * (2 * (1 / mass)) / τ)) (Ioo 0 1) :=
    integrableOn_truncated_reciprocal m _ 1 hpos.le
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (one_div_nonneg.mpr hMass.le)))
  have hI2 : IntegrableOn
      (fun τ : ℝ => min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ))))
      (Ioo 0 1) :=
    integrableOn_truncated_three_halves_local m _ 1 hpos.le hb
  have hIsum : IntegrableOn (fun τ : ℝ =>
      min m (256 * (2 * (1 / mass)) / τ) +
        min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ))))
      (Ioo 0 1) := hI1.add hI2
  have hintSup := integrable_real_superlevels_unit_interval
    (volume.restrict (Ioo (0:ℝ) m)) (fun w => rvV D (restrictedQuantile η w))
  have hmono : ∫ τ in Ioo (0:ℝ) 1,
      (volume.restrict (Ioo (0:ℝ) m)).real {w | τ < rvV D (restrictedQuantile η w)} ≤
      ∫ τ in Ioo (0:ℝ) 1, (min m (256 * (2 * (1 / mass)) / τ) +
        min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)))) :=
    setIntegral_mono_on hintSup hIsum measurableSet_Ioo (fun τ hτ => hsup τ hτ)
  have hsumInt : ∫ τ in Ioo (0:ℝ) 1, (min m (256 * (2 * (1 / mass)) / τ) +
        min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)))) =
      (∫ τ in Ioo (0:ℝ) 1, min m (256 * (2 * (1 / mass)) / τ)) +
        (∫ τ in Ioo (0:ℝ) 1,
          min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ)))) :=
    integral_add hI1 hI2

  have hT1 : ∫ τ in Ioo (0:ℝ) 1, min m (256 * (2 * (1 / mass)) / τ) ≤
      512 * min m ((1 + max 0 (Real.log (m * mass))) / mass) := by
    have h := truncated_reciprocal_256_bound m (2 * (1 / mass)) hpos
      (mul_pos two_pos (one_div_pos.mpr hMass))
    have hm0 : mass ≠ 0 := hMass.ne'
    have hq : m / (2 * (1 / mass)) = m * mass / 2 := by
      field_simp
    have hmm : 0 < m * mass := mul_pos hpos hMass
    have hlog : Real.log (m / (2 * (1 / mass))) ≤ Real.log (m * mass) := by
      rw [hq]
      exact Real.log_le_log (div_pos hmm two_pos) (by linarith)
    have hkey : (2 * (1 / mass)) * (1 + max (Real.log (m / (2 * (1 / mass)))) 0) ≤
        2 * ((1 + max 0 (Real.log (m * mass))) / mass) := by
      have h1 : max (Real.log (m / (2 * (1 / mass)))) 0 ≤ max 0 (Real.log (m * mass)) := by
        rw [max_comm 0]
        exact max_le_max hlog le_rfl
      have h2 : (2 * (1 / mass)) * (1 + max (Real.log (m / (2 * (1 / mass)))) 0) ≤
          (2 * (1 / mass)) * (1 + max 0 (Real.log (m * mass))) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg two_pos.le (one_div_nonneg.mpr hMass.le))
      have h3 : (2 * (1 / mass)) * (1 + max 0 (Real.log (m * mass))) =
          2 * ((1 + max 0 (Real.log (m * mass))) / mass) := by
        ring
      linarith
    have hY : 0 ≤ (1 + max 0 (Real.log (m * mass))) / mass :=
      div_nonneg (by have := le_max_left 0 (Real.log (m * mass)); linarith) hMass.le
    calc ∫ τ in Ioo (0:ℝ) 1, min m (256 * (2 * (1 / mass)) / τ)
        ≤ 256 * min m ((2 * (1 / mass)) * (1 + max (Real.log (m / (2 * (1 / mass)))) 0)) := h
      _ ≤ 256 * min m (2 * ((1 + max 0 (Real.log (m * mass))) / mass)) :=
          mul_le_mul_of_nonneg_left (min_le_min_left _ hkey) (by norm_num)
      _ ≤ 256 * (2 * min m ((1 + max 0 (Real.log (m * mass))) / mass)) :=
          mul_le_mul_of_nonneg_left (rv_min_two_le m _ hpos.le hY) (by norm_num)
      _ = 512 * min m ((1 + max 0 (Real.log (m * mass))) / mass) := by ring

  have hT2 : ∫ τ in Ioo (0:ℝ) 1,
      min m (1024 * (1 / mass) * restrictedMeanDiameter D η * τ ^ (-(3 / 2 : ℝ))) ≤
      512 * ((restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) := by
    have hIi := (integral_truncated_three_halves m _ hpos hb).1
    have hbnd := truncated_three_halves_512_bound m (1 / mass) (restrictedMeanDiameter D η)
      hpos (one_div_pos.mpr hMass) hΔ
    have hsub := setIntegral_mono_set hIi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        le_min hpos.le (mul_nonneg hb (Real.rpow_nonneg (le_of_lt ht) _)))
      (show Ioo (0:ℝ) 1 ≤ᵐ[volume] Ioi 0 from Filter.Eventually.of_forall fun _ h => h.1)
    have hrw : (1 / mass) * restrictedMeanDiameter D η = restrictedMeanDiameter D η / mass := by
      ring
    rw [hrw] at hbnd
    linarith
  show ∫ x, rvV D x ∂η ≤ _
  rw [hint, hlc]
  linarith [hmono, hsumInt, hT1, hT2]

end SKUpper

namespace SKUpper

theorem restrictedVariance_of_deps :
    SpinMomentsBracketsMeanEvolutionStatement → RestrictedWindowsStatement →
      RestrictedVarianceOfDepsStatement := by
  intro hSpin hWindows
  unfold RestrictedVarianceOfDepsStatement
  intro _ _
  unfold RestrictedVarianceStatement
  intro β hβ
  refine ⟨512 + 1 + 2 * |Real.log β|, by positivity, ?_⟩
  intro D hDβ hMoment
  subst hDβ
  have hN : 0 < D.N := by have := hMoment.1; omega
  have hρ : 0 < D.ρ := hMoment.2.2.1
  obtain ⟨_, hEmono, _, h, hh, hEh, _⟩ := hSpin D hMoment.1 hρ
  have hEmeas : Measurable (expectedSelfOverlap D) := by
    have hfun : expectedSelfOverlap D = fun x : Level => h (x : ℝ) :=
      funext fun x => (hEh x).symm
    rw [hfun]
    exact hh.continuous.measurable.comp measurable_subtype_coe
  refine ⟨by simp [integratedVariance], ?_⟩
  intro j η hEtaDom hpos
  dsimp only
  have hs : 0 < D.s := D.floorRange.1
  have hclock : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos (by exact_mod_cast hN) (mul_pos (pow_pos D.positiveBeta 2) hρ)
  have hbv : 0 < bandValue D.s j := by
    unfold bandValue
    exact mul_pos (pow_pos two_pos j) hs
  have hMass : 0 < clockMass D.N D.β D.ρ * bandValue D.s j := mul_pos hclock hbv
  have hcore := rvCore D hMoment hEmono hEmeas hWindows j η hEtaDom hpos hMass
  have hband := rvBandLe D j η hEtaDom hpos
  have hunit : η.real univ ≤ 1 := by
    have h1 := rvFiniteOf D j η hEtaDom
    have h2 : (η univ).toReal ≤ 1 - D.s :=
      ENNReal.toReal_le_of_le_ofReal (by linarith [D.floorRange.2]) h1
    have h3 : η.real univ ≤ 1 - D.s := h2
    linarith [D.floorRange.1]
  obtain ⟨mass, hmass⟩ : ∃ mass : ℝ, mass = clockMass D.N D.β D.ρ * bandValue D.s j :=
    ⟨_, rfl⟩
  rw [← hmass] at hcore ⊢
  haveI : IsFiniteMeasure η := ⟨lt_of_le_of_lt (rvFiniteOf D j η hEtaDom) ENNReal.ofReal_lt_top⟩
  have hmassPos : 0 < mass := by rw [hmass]; exact hMass
  have hmass_le : mass ≤ D.N * D.β ^ 2 := by
    rw [hmass]
    unfold clockMass fieldSpeed
    have hρ1 : D.ρ ≤ 1 := D.timeRange.2
    have hrv : D.ρ * bandValue D.s j ≤ 1 := by nlinarith [hρ, hbv, hρ1, hband]
    have hNb : (0:ℝ) ≤ D.N * D.β ^ 2 := by positivity
    calc (D.N : ℝ) * (D.β ^ 2 * D.ρ) * bandValue D.s j
        = D.N * D.β ^ 2 * (D.ρ * bandValue D.s j) := by ring
      _ ≤ D.N * D.β ^ 2 * 1 := mul_le_mul_of_nonneg_left hrv hNb
      _ = D.N * D.β ^ 2 := by ring
  have hlogmass : Real.log (η.real univ * mass) ≤ Real.log (D.N * D.β ^ 2) := by
    apply Real.log_le_log (mul_pos hpos hmassPos)
    calc η.real univ * mass ≤ 1 * mass := mul_le_mul_of_nonneg_right hunit hmassPos.le
      _ = mass := one_mul _
      _ ≤ D.N * D.β ^ 2 := hmass_le
  have hlogNβ : Real.log ((D.N : ℝ) * D.β ^ 2) = Real.log D.N + 2 * Real.log D.β := by
    rw [Real.log_mul (by exact_mod_cast hN.ne') (pow_ne_zero 2 D.positiveBeta.ne'),
      Real.log_pow]
    push_cast
    ring
  have hlog_le : Real.log (η.real univ * mass) ≤
      Real.log D.N + 2 * |Real.log D.β| := by
    have := le_abs_self (Real.log D.β)
    linarith [hlogmass, hlogNβ]
  have hNcast : (0:ℝ) ≤ D.N := Nat.cast_nonneg _
  have hlogN2 : Real.log (2 + D.N) ≥ 0 := Real.log_nonneg (by linarith)
  have hmaxN : max 0 (Real.log D.N) ≤ Real.log (2 + D.N) :=
    max_le hlogN2 (Real.log_le_log (by exact_mod_cast hN) (by linarith))
  have hls1 : 1 ≤ logSize D.N := by
    unfold logSize
    linarith
  have hlogsize : 1 + max 0 (Real.log (η.real univ * mass)) ≤
      (1 + 2 * |Real.log D.β|) * logSize D.N := by
    have hlogNle : Real.log D.N ≤ Real.log (2 + D.N) :=
      Real.log_le_log (by exact_mod_cast hN) (by linarith)
    have h2 : max 0 (Real.log (η.real univ * mass)) ≤
        Real.log (2 + D.N) + 2 * |Real.log D.β| := by
      apply max_le
      · have := abs_nonneg (Real.log D.β)
        linarith
      · linarith [hlog_le, hlogNle]
    unfold logSize
    nlinarith [mul_nonneg (abs_nonneg (Real.log D.β)) hlogN2, abs_nonneg (Real.log D.β), h2]
  have hC1 : 1 + 2 * |Real.log D.β| ≤ 512 + 1 + 2 * |Real.log D.β| := by linarith
  have hCrpow : logSize D.N ≤ logSize D.N ^ (512 + 1 + 2 * |Real.log D.β|) := by
    calc logSize D.N = logSize D.N ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ logSize D.N ^ (512 + 1 + 2 * |Real.log D.β|) :=
          Real.rpow_le_rpow_of_exponent_le hls1 (by linarith [abs_nonneg (Real.log D.β)])
  have hX : 1 + max 0 (Real.log (η.real univ * mass)) ≤
      (512 + 1 + 2 * |Real.log D.β|) * logSize D.N ^ (512 + 1 + 2 * |Real.log D.β|) := by
    have hls0 : 0 ≤ logSize D.N := by linarith
    calc 1 + max 0 (Real.log (η.real univ * mass))
        ≤ (1 + 2 * |Real.log D.β|) * logSize D.N := hlogsize
      _ ≤ (512 + 1 + 2 * |Real.log D.β|) * logSize D.N := mul_le_mul_of_nonneg_right hC1 hls0
      _ ≤ (512 + 1 + 2 * |Real.log D.β|) * logSize D.N ^ (512 + 1 + 2 * |Real.log D.β|) :=
          mul_le_mul_of_nonneg_left hCrpow (by linarith [abs_nonneg (Real.log D.β)])
  have hnoise : min (η.real univ) ((1 + max 0 (Real.log (η.real univ * mass))) / mass) ≤
      (512 + 1 + 2 * |Real.log D.β|) * logSize D.N ^ (512 + 1 + 2 * |Real.log D.β|) / mass :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right hX hmassPos.le)
  refine ⟨hnoise, ?_⟩
  have hbr : 0 ≤ min (η.real univ) ((1 + max 0 (Real.log (η.real univ * mass))) / mass) +
      (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * (η.real univ) ^ (1 / 3 : ℝ) := by
    have hlmax := le_max_left 0 (Real.log (η.real univ * mass))
    have h1 : 0 ≤ min (η.real univ) ((1 + max 0 (Real.log (η.real univ * mass))) / mass) :=
      le_min hpos.le (div_nonneg (by linarith) hmassPos.le)
    have h2 : 0 ≤ (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) *
        (η.real univ) ^ (1 / 3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (rvDiam_nonneg D η hpos) hmassPos.le) _)
        (Real.rpow_nonneg hpos.le _)
    exact add_nonneg h1 h2
  calc integratedVariance D η
      ≤ 512 * (min (η.real univ) ((1 + max 0 (Real.log (η.real univ * mass))) / mass) +
          (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * (η.real univ) ^ (1 / 3 : ℝ)) :=
        hcore
    _ ≤ (512 + 1 + 2 * |Real.log D.β|) * (min (η.real univ)
          ((1 + max 0 (Real.log (η.real univ * mass))) / mass) +
          (restrictedMeanDiameter D η / mass) ^ (2 / 3 : ℝ) * (η.real univ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Real.log D.β)]) hbr

end SKUpper
