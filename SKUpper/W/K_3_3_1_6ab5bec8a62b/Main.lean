module
public import SKUpper.Statements.I.MassSlideTraces
public import SKUpper.Statements.I.PenalizedAttainmentContact
public import SKUpper.Statements.I.PenalizedSlope

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem expectedSelfOverlap_zero_of_deps (D : Trial) :
    expectedSelfOverlap D 0 = 0 := by
  unfold expectedSelfOverlap
  exact QuantitativeFollowup.vectorMeanOverlap_zero D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)

theorem expectedSelfOverlap_monotone_of_penalized (D : Trial) (C : ℝ → ℝ)
    (hpen : Penalized D C) : Monotone (expectedSelfOverlap D) := by
  intro q r hqr
  unfold expectedSelfOverlap
  apply QuantitativeFollowup.vectorMeanOverlap_monotone
  · exact D.positiveBeta.ne'
  · unfold oldTime
    exact lt_of_le_of_ne (by linarith [D.timeRange.1]) (by
      intro h
      have := hpen.1
      linarith)
  · exact hqr

theorem expectedSelfOverlap_bounds_of_deps (D : Trial) (z : Level) :
    0 ≤ expectedSelfOverlap D z ∧ expectedSelfOverlap D z ≤ 1 :=
  QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) z

theorem expectedSelfOverlap_continuous_of_deps (D : Trial) :
    Continuous (expectedSelfOverlap D) :=
  QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)

theorem proj_eq_level_of_deps (D : Trial) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x) = expectedSelfOverlap D ⟨x, hx⟩ := by
  congr 1
  exact projIcc_of_mem zero_le_one hx

theorem integral_two_mul_sub_sq_of_deps (a b q : ℝ) :
    ∫ x in a..b, 2 * (x - q) = (b - q) ^ 2 - (a - q) ^ 2 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => (t - q) ^ 2) (2 * (x - q)) x := by
    intro x _
    simpa using (hasDerivAt_pow 2 (x - q)).comp_sub_const x q
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => 2 * (x - q)).intervalIntegrable a b)

theorem slope_real_of_deps (g : ℝ → ℝ) (hg : Monotone g) (q c : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hgc : g q = c)
    (hnn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ g x ∧ g x ≤ 1)
    (hup : c ≤ 2 * q) (hlow : 2 * q - 1 ≤ c)
    (hprim : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ ∫ x in y..q, (g x - c - 2 * (x - q)))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : |g z - c| ≤ 4 * |z - q| := by
  have hA : ∀ a b : ℝ, IntervalIntegrable (fun x => g x - c) volume a b := fun a b =>
    (hg.intervalIntegrable).sub intervalIntegrable_const
  have hB : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => 2 * (x - q)) volume a b := fun a b =>
    (by fun_prop : Continuous fun x : ℝ => 2 * (x - q)).intervalIntegrable a b
  have hP : ∀ a b : ℝ, ∫ x in a..b, (g x - c - 2 * (x - q)) =
      (∫ x in a..b, (g x - c)) - ∫ x in a..b, 2 * (x - q) := fun a b =>
    intervalIntegral.integral_sub (hA a b) (hB a b)
  rcases lt_trichotomy z q with hzq | hzq | hzq
  ·
    have hgz_le : g z ≤ c := by rw [← hgc]; exact hg hzq.le
    have hgz_nn : 0 ≤ g z := (hnn z hz0 hz1).1
    have habs : |z - q| = q - z := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs, abs_of_nonpos (by linarith : g z - c ≤ 0)]
    rcases le_total (q / 2) z with hzh | hzh
    · have hy0 : 0 ≤ 2 * z - q := by linarith
      have hy1 : 2 * z - q ≤ 1 := by linarith
      have hp := hprim (2 * z - q) hy0 hy1
      rw [hP, integral_two_mul_sub_sq_of_deps] at hp
      have hsplit : ∫ x in (2 * z - q)..q, (g x - c) =
          (∫ x in (2 * z - q)..z, (g x - c)) + ∫ x in z..q, (g x - c) :=
        (intervalIntegral.integral_add_adjacent_intervals (hA (2 * z - q) z) (hA z q)).symm
      have hX : ∫ x in (2 * z - q)..z, (g x - c) ≤ ∫ x in (2 * z - q)..z, (g z - c) :=
        intervalIntegral.integral_mono_on (by linarith) (hA (2 * z - q) z)
          intervalIntegrable_const (fun x hx => by linarith [hg hx.2])
      have hZ : ∫ x in z..q, (g x - c) ≤ ∫ x in z..q, (0 : ℝ) :=
        intervalIntegral.integral_mono_on hzq.le (hA z q) intervalIntegrable_const
          (fun x hx => by linarith [hg hx.2])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hX
      rw [intervalIntegral.integral_zero] at hZ
      have key : (q - z) * (g z - c) ≥ -4 * (q - z) ^ 2 := by nlinarith
      by_contra hcon
      push_neg at hcon
      have := mul_lt_mul_of_pos_left hcon (sub_pos.mpr hzq)
      nlinarith
    · linarith
  ·
    rw [hzq, hgc]; simp
  ·
    have hgz_ge : c ≤ g z := by rw [← hgc]; exact hg hzq.le
    have habs : |z - q| = z - q := abs_of_pos (sub_pos.mpr hzq)
    rw [habs, abs_of_nonneg (by linarith : 0 ≤ g z - c)]
    by_cases hy : q + 2 * (z - q) ≤ 1
    · have hy0 : 0 ≤ q + 2 * (z - q) := by linarith
      have hp := hprim (q + 2 * (z - q)) hy0 hy
      have hsymm : ∫ x in (q + 2 * (z - q))..q, (g x - c) =
          -∫ x in q..(q + 2 * (z - q)), (g x - c) :=
        intervalIntegral.integral_symm _ _
      rw [hP, integral_two_mul_sub_sq_of_deps, hsymm] at hp
      have hsplit : ∫ x in q..(q + 2 * (z - q)), (g x - c) =
          (∫ x in q..z, (g x - c)) + ∫ x in z..(q + 2 * (z - q)), (g x - c) :=
        (intervalIntegral.integral_add_adjacent_intervals (hA q z)
          (hA z (q + 2 * (z - q)))).symm
      have hL : 0 ≤ ∫ x in q..z, (g x - c) :=
        intervalIntegral.integral_nonneg hzq.le (fun x hx => by linarith [hg hx.1])
      have hI : ∫ x in z..(q + 2 * (z - q)), (g z - c) ≤
          ∫ x in z..(q + 2 * (z - q)), (g x - c) :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hA z (q + 2 * (z - q))) (fun x hx => by linarith [hg hx.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hI
      have key : g z - c ≤ 4 * (z - q) := by
        by_contra hcon
        push_neg at hcon
        have := mul_lt_mul_of_pos_left hcon (sub_pos.mpr hzq)
        nlinarith
      exact key
    · push_neg at hy
      have hz' := (hnn z (by linarith) hz1).2
      linarith [hlow]

theorem penalized_slope_pointwise_of_deps (D : Trial) (C : ℝ → ℝ) (hpen : Penalized D C)
    (hup : ∀ q ∈ freeSupport D, expectedSelfOverlap D q ≤ 2 * (q : ℝ))
    (hlow : ∀ q ∈ freeSupport D, 2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q)
    (hp : ∀ q ∈ freeSupport D, ∀ y : Level, 0 ≤ ∫ x in (y : ℝ)..(q : ℝ),
      expectedSelfOverlap D (projIcc 0 1 (by norm_num) x) - expectedSelfOverlap D q
        - 2 * (x - (q : ℝ)))
    (q : Level) (hq : q ∈ freeSupport D) (z : Level) :
    |expectedSelfOverlap D z - expectedSelfOverlap D q| ≤ 4 * |(z : ℝ) - (q : ℝ)| := by
  have hgmono : Monotone (fun x : ℝ => expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x)) := by
    intro a b hab
    exact expectedSelfOverlap_monotone_of_penalized D C hpen ((monotone_projIcc zero_le_one) hab)
  have hnn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x) ∧
        expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x) ≤ 1 := by
    intro x h0 h1
    rw [proj_eq_level_of_deps D x ⟨h0, h1⟩]
    exact expectedSelfOverlap_bounds_of_deps D _
  have key := slope_real_of_deps
    (fun x : ℝ => expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one x))
    hgmono (q : ℝ) (expectedSelfOverlap D q) q.2.1 q.2.2
    (proj_eq_level_of_deps D (q : ℝ) q.2) hnn (hup q hq) (hlow q hq)
    (fun y h0 h1 => hp q hq ⟨y, h0, h1⟩) (z : ℝ) z.2.1 z.2.2
  have hz : expectedSelfOverlap D (projIcc (0:ℝ) 1 zero_le_one (z : ℝ)) =
      expectedSelfOverlap D z := proj_eq_level_of_deps D (z : ℝ) z.2
  rw [← hz]
  exact key

theorem exists_contact_near_of_deps (D : Trial) (C : ℝ → ℝ) (hpen : Penalized D C)
    (hc : PenalizedContactOnFreeRanks D C) (q : Level) (hq : q ∈ freeSupport D)
    (U : Set Level) (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ w : ℝ, w ∈ Ioo (0:ℝ) (1 - D.s) ∧ freeQuantile D w ∈ U ∧
      expectedSelfOverlap D (freeQuantile D w) = 2 * (freeQuantile D w : ℝ) - C w ∧
      0 ≤ C w ∧ C w ≤ 1 := by
  have hq' : q ∈ (freeMeasure D).support := hq
  have hpos : 0 < freeMeasure D U :=
    (Measure.mem_support_iff_forall q).mp hq' U (hU.mem_nhds hqU)
  have hQ : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : freeMeasure D = (volume.restrict (Ioc (0:ℝ) (1 - D.s))).map (freeQuantile D) :=
    (QuantitativeFollowup.parisiFreeQuantile_map D.profile.val D.s).symm
  have hIooIoc : (Ioo (0:ℝ) (1 - D.s)) =ᵐ[volume] (Ioc (0:ℝ) (1 - D.s)) :=
    Ioo_ae_eq_Ioc
  rw [hmap, Measure.map_apply hQ hU.measurableSet, ← Measure.restrict_congr_set hIooIoc,
    Measure.restrict_apply' measurableSet_Ioo] at hpos
  have hc' : ∀ᵐ w ∂(volume.restrict (Ioo (0:ℝ) (1 - D.s))),
      2 * (freeQuantile D w : ℝ) = expectedSelfOverlap D (freeQuantile D w) + C w := hc
  have hp : ∀ᵐ w ∂(volume.restrict (freeQuantile D ⁻¹' U ∩ Ioo (0:ℝ) (1 - D.s))),
      2 * (freeQuantile D w : ℝ) = expectedSelfOverlap D (freeQuantile D w) + C w :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hc'
  obtain ⟨w, hwU, hwEq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hp
  have hIC : IsCenter D.s C := hpen.2.1
  unfold IsCenter at hIC
  have hCw := hIC.2.2 w hwU.2
  exact ⟨w, hwU.2, hwU.1, by linarith [hwEq], hCw.1, hCw.2⟩

theorem expectedSelfOverlap_le_two_mul_of_deps (D : Trial) (C : ℝ → ℝ) (hpen : Penalized D C)
    (hc : PenalizedContactOnFreeRanks D C) (q : Level) (hq : q ∈ freeSupport D) :
    expectedSelfOverlap D q ≤ 2 * (q : ℝ) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (expectedSelfOverlap D q - 2 * (q : ℝ)) / 3 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; linarith
  have hcE : Continuous fun x : Level =>
      |expectedSelfOverlap D x - expectedSelfOverlap D q| :=
    ((expectedSelfOverlap_continuous_of_deps D).sub continuous_const).abs
  have hUo : IsOpen ({x : Level | |expectedSelfOverlap D x - expectedSelfOverlap D q| < η} ∩
      {x : Level | (x : ℝ) < (q : ℝ) + η / 2}) :=
    (isOpen_lt hcE continuous_const).inter (isOpen_lt continuous_subtype_val continuous_const)
  have hqU : q ∈ ({x : Level | |expectedSelfOverlap D x - expectedSelfOverlap D q| < η} ∩
      {x : Level | (x : ℝ) < (q : ℝ) + η / 2}) := by
    refine ⟨?_, ?_⟩
    · show |expectedSelfOverlap D q - expectedSelfOverlap D q| < η
      rw [sub_self, abs_zero]; exact hηpos
    · show (q : ℝ) < (q : ℝ) + η / 2
      linarith
  obtain ⟨w, _, hwU, hEw, hC0, _⟩ := exists_contact_near_of_deps D C hpen hc q hq _ hUo hqU
  have h1 : |expectedSelfOverlap D (freeQuantile D w) - expectedSelfOverlap D q| < η := hwU.1
  have h2 : (freeQuantile D w : ℝ) < (q : ℝ) + η / 2 := hwU.2
  have h1' := (abs_lt.mp h1).1
  linarith

theorem two_mul_sub_one_le_expectedSelfOverlap_of_deps (D : Trial) (C : ℝ → ℝ)
    (hpen : Penalized D C) (hc : PenalizedContactOnFreeRanks D C) (q : Level)
    (hq : q ∈ freeSupport D) :
    2 * (q : ℝ) - 1 ≤ expectedSelfOverlap D q := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (2 * (q : ℝ) - 1 - expectedSelfOverlap D q) / 3 :=
    ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; linarith
  have hcE : Continuous fun x : Level =>
      |expectedSelfOverlap D x - expectedSelfOverlap D q| :=
    ((expectedSelfOverlap_continuous_of_deps D).sub continuous_const).abs
  have hUo : IsOpen ({x : Level | |expectedSelfOverlap D x - expectedSelfOverlap D q| < η} ∩
      {x : Level | (q : ℝ) - η / 2 < (x : ℝ)}) :=
    (isOpen_lt hcE continuous_const).inter (isOpen_lt continuous_const continuous_subtype_val)
  have hqU : q ∈ ({x : Level | |expectedSelfOverlap D x - expectedSelfOverlap D q| < η} ∩
      {x : Level | (q : ℝ) - η / 2 < (x : ℝ)}) := by
    refine ⟨?_, ?_⟩
    · show |expectedSelfOverlap D q - expectedSelfOverlap D q| < η
      rw [sub_self, abs_zero]; exact hηpos
    · show (q : ℝ) - η / 2 < (q : ℝ)
      linarith
  obtain ⟨w, _, hwU, hEw, _, hC1⟩ := exists_contact_near_of_deps D C hpen hc q hq _ hUo hqU
  have h1 : |expectedSelfOverlap D (freeQuantile D w) - expectedSelfOverlap D q| < η := hwU.1
  have h2 : (q : ℝ) - η / 2 < (freeQuantile D w : ℝ) := hwU.2
  have h1' := (abs_lt.mp h1).2
  linarith

end SKUpper

public theorem SKUpper.penalizedSlopeSupportSlope_of_deps :
    SKUpper.MassSlideSupportPrimitiveStatement → SKUpper.PenalizedAttainmentContactStatement →
      SKUpper.PenalizedSlopeSupportSlopeStatement := by
  intro hprim hcont
  unfold SKUpper.PenalizedSlopeSupportSlopeStatement
  intro D C hpen
  have hc : PenalizedContactOnFreeRanks D C := hcont.2 D C hpen
  refine ⟨SKUpper.expectedSelfOverlap_zero_of_deps D, ?_⟩
  intro q hq z
  exact SKUpper.penalized_slope_pointwise_of_deps D C hpen
    (fun q' hq' => SKUpper.expectedSelfOverlap_le_two_mul_of_deps D C hpen hc q' hq')
    (fun q' hq' => SKUpper.two_mul_sub_one_le_expectedSelfOverlap_of_deps D C hpen hc q' hq')
    (hprim D C hpen) q hq z
