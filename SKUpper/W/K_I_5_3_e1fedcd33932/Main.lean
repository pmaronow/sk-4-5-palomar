module
public import SKUpper.Statements.I.MassSlideTracesParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
open SKUpper

public theorem SKUpper.W.K_I_5_3_e1fedcd33932.main :
    SKUpper.MassSlidePenaltyCDFStatement := by
  intro D C hC
  let b : ℝ := 1 - D.s
  let Q : ℝ → ℝ := canonicalFreeRank D
  let μ : Measure ℝ := freeRanks D.s
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hs0 : 0 < D.s := D.floorRange.1
  have hsb : 0 < b := by dsimp [b]; linarith [D.floorRange.2]
  have hsle : D.s ≤ 1 := by linarith [D.floorRange.2]
  have hQm : Measurable Q := by
    dsimp [Q, canonicalFreeRank, freeQuantile]
    exact measurable_subtype_coe.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hQrange (w : ℝ) : Q w ∈ Icc (0 : ℝ) 1 := by
    dsimp [Q, canonicalFreeRank, freeQuantile]
    exact QuantitativeFollowup.parisiQuantile_mem D.profile.val (D.s + w)
  have hCmeas : Measurable C := hC.1
  let C' : ℝ → ℝ := (Ioo (0 : ℝ) b).indicator C
  have hC'm : Measurable C' := hCmeas.indicator measurableSet_Ioo
  have hC'range (w : ℝ) : C' w ∈ Icc (0 : ℝ) 1 := by
    by_cases hw : w ∈ Ioo (0 : ℝ) b
    · simpa [C', hw] using hC.2.2 w hw
    · simp [C', hw]
  let X : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hXm : Measurable X := by fun_prop
  have hXrange (x : ℝ) : X x ∈ Icc (0 : ℝ) 1 := by
    dsimp [X]
    constructor
    · exact le_max_left _ _
    · exact (max_le_iff).2 ⟨by norm_num, min_le_left _ _⟩
  let F : ℝ × ℝ → ℝ := fun z =>
    if z.1 < Q z.2 then 2 * (X z.1 - C' z.2) else 0
  have hFm : Measurable F := by
    dsimp [F]
    apply Measurable.ite
    · exact measurableSet_lt measurable_fst (hQm.comp measurable_snd)
    · exact measurable_const.mul ((hXm.comp measurable_fst).sub (hC'm.comp measurable_snd))
    · exact measurable_const
  have hFbound (z : ℝ × ℝ) : ‖F z‖ ≤ 2 := by
    change ‖if z.1 < Q z.2 then 2 * (X z.1 - C' z.2) else 0‖ ≤ 2
    by_cases hz : z.1 < Q z.2
    · rw [if_pos hz, Real.norm_eq_abs]
      have hdiff : |X z.1 - C' z.2| ≤ 1 := abs_le.mpr ⟨by
        linarith [(hXrange z.1).1, (hC'range z.2).2], by
        linarith [(hXrange z.1).2, (hC'range z.2).1]⟩
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    · simp [hz]
  letI : IsFiniteMeasure μ := by
    dsimp [μ]
    unfold freeRanks
    infer_instance
  letI : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hFint : Integrable F (ν.prod μ) :=
    Integrable.of_bound hFm.aestronglyMeasurable 2
      (Filter.Eventually.of_forall hFbound)
  have hmass (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      cdf D x - D.s ∈ Icc (0 : ℝ) b := by
    change 0 ≤ cdf D x - D.s ∧ cdf D x - D.s ≤ b
    constructor
    · have hl := QuantitativePaper.scalarFloor_cdf_lower D.profile.property hx.1.le
      have hl' : D.s ≤ cdf D x := by simpa [cdf] using hl
      linarith
    · have hu := Paper.parisiCDF_le_one D.profile.val x
      change cdf D x - D.s ≤ 1 - D.s
      have hu' : cdf D x ≤ 1 := by simpa [cdf] using hu
      linarith
  have hQle (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1)
      (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) b) :
      Q w ≤ x ↔ w ≤ cdf D x - D.s := by
    have hlevel : D.s + w ∈ Icc (0 : ℝ) 1 := by
      constructor <;> dsimp [b] at hw ⊢ <;> linarith [hw.1, hw.2]
    change QuantitativeFollowup.parisiQuantile D.profile.val (D.s + w) ≤ x ↔
      w ≤ cdf D x - D.s
    rw [QuantitativeFollowup.parisiQuantile_le_iff D.profile.val (D.s + w) x
      ⟨hx.1.le, hx.2⟩]
    rw [QuantitativeFollowup.quantileLevel_eq hlevel]
    change D.s + w ≤ Paper.parisiCDF D.profile.val x ↔
      w ≤ Paper.parisiCDF D.profile.val x - D.s
    constructor <;> intro h <;> linarith
  have hslice (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      (∫ w in (cdf D x - D.s)..b, 2 * (x - C w)) =
        ∫ w, F (x, w) ∂μ := by
    let a := cdf D x - D.s
    have ha := hmass x hx
    have hiff (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) b) :
        x < Q w ↔ a < w := by
      simpa only [not_le] using not_congr (hQle x hx w hw)
    have hset : Ioo a b ⊆ Ioo (0 : ℝ) b := by
      intro w hw
      exact ⟨lt_of_le_of_lt ha.1 hw.1, hw.2⟩
    have hleft :
        (∫ w in a..b, 2 * (x - C w)) =
          ∫ w in Ioo a b, 2 * (x - C w) ∂volume := by
      calc
        (∫ w in a..b, 2 * (x - C w)) =
            ∫ w in Ioc a b, 2 * (x - C w) ∂volume :=
              intervalIntegral.integral_of_le ha.2
        _ = ∫ w in Ioo a b, 2 * (x - C w) ∂volume :=
              integral_Ioc_eq_integral_Ioo
    change (∫ w in a..b, 2 * (x - C w)) = ∫ w, F (x, w) ∂μ
    rw [hleft]
    symm
    calc
      ∫ w, F (x, w) ∂μ =
          ∫ w, indicator (Ioo a b) (fun w => 2 * (x - C w)) w ∂μ := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
            have hxX : X x = x := by
              simp [X, max_eq_right hx.1.le, min_eq_right hx.2]
            have hw' : w ∈ Ioo (0 : ℝ) b := by simpa [b] using hw
            have hwC : C' w = C w := by simp [C', hw']
            have hmem : w ∈ Ioo a b ↔ a < w := by
              simp only [mem_Ioo]
              constructor
              · exact fun h => h.1
              · intro h
                exact ⟨h, hw.2⟩
            dsimp [F, Set.indicator]
            rw [hxX, hwC]
            simp only [hiff w hw, hmem]
      _ = ∫ w in Ioo a b, 2 * (x - C w) ∂μ :=
          integral_indicator measurableSet_Ioo
      _ = ∫ w in Ioo a b, 2 * (x - C w) ∂volume := by
          change ∫ w, 2 * (x - C w) ∂(μ.restrict (Ioo a b)) = _
          rw [show μ = volume.restrict (Ioo (0 : ℝ) b) by rfl,
            Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr hset]
  have houter :
      (∫ x in (0 : ℝ)..1, ∫ w in (cdf D x - D.s)..b, 2 * (x - C w)) =
        ∫ x, ∫ w, F (x, w) ∂μ ∂ν := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hslice x hx
  have hswap :
      (∫ x, ∫ w, F (x, w) ∂μ ∂ν) =
        ∫ w, ∫ x, F (x, w) ∂ν ∂μ := by
    exact integral_integral_swap (f := fun x w => F (x, w)) (by
      change Integrable F (ν.prod μ)
      exact hFint)
  have hsliceQ (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) b) :
      ∫ x, F (x, w) ∂ν = Q w ^ 2 - 2 * C w * Q w := by
    have hq := hQrange w
    have hw' : w ∈ Ioo (0 : ℝ) b := by simpa [b] using hw
    have hwC : C' w = C w := by simp [C', hw']
    change ∫ x in Ioc (0 : ℝ) 1, F (x, w) ∂volume = _
    calc
      ∫ x in Ioc (0 : ℝ) 1, F (x, w) ∂volume =
          ∫ x in Ioc (0 : ℝ) 1,
            indicator (Ioo (0 : ℝ) (Q w)) (fun x => 2 * (x - C w)) x ∂volume := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              have hxX : X x = x := by
                simp [X, max_eq_right hx.1.le, min_eq_right hx.2]
              have hiff : x < Q w ↔ x ∈ Ioo (0 : ℝ) (Q w) := by
                simp [hx.1]
              dsimp [F, Set.indicator]
              rw [hxX, hwC]
              by_cases h : x ∈ Ioo (0 : ℝ) (Q w)
              · have h' : x < Q w := hiff.mpr h
                simp [h, h']
              · have h' : ¬ x < Q w := fun hq => h (hiff.mp hq)
                simp [h, h']
      _ = ∫ x in Ioo (0 : ℝ) (Q w), 2 * (x - C w) ∂volume := by
          rw [setIntegral_indicator measurableSet_Ioo]
          have heq : Ioc (0 : ℝ) 1 ∩ Ioo 0 (Q w) = Ioo 0 (Q w) := by
            ext x
            simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
            constructor
            · rintro ⟨⟨h0, h1⟩, hq0, hqx⟩
              exact ⟨hq0, hqx⟩
            · rintro ⟨h0, hqx⟩
              exact ⟨⟨h0, le_of_lt (lt_of_lt_of_le hqx hq.2)⟩, h0, hqx⟩
          rw [heq]
      _ = ∫ x in (0 : ℝ)..Q w, 2 * (x - C w) := by
          rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hq.1]
      _ = Q w ^ 2 - 2 * C w * Q w := by
          rw [intervalIntegral.integral_const_mul]
          have hsub :
              (∫ x in (0 : ℝ)..Q w, x - C w) =
                (∫ x in (0 : ℝ)..Q w, x) - ∫ x in (0 : ℝ)..Q w, C w :=
            intervalIntegral.integral_sub
              (continuous_id.intervalIntegrable 0 (Q w))
              (continuous_const.intervalIntegrable 0 (Q w))
          rw [hsub]
          simp [integral_id, smul_eq_mul]
          ring
  have htail :
      (∫ w, ∫ x, F (x, w) ∂ν ∂μ) =
        ∫ w, (Q w ^ 2 - 2 * C w * Q w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact hsliceQ w hw
  have hCbound : ∀ᵐ w ∂μ, C w ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact hC.2.2 w hw
  have hQint : Integrable Q μ := by
    apply Integrable.of_bound hQm.aestronglyMeasurable 1
    filter_upwards [ae_of_all μ (fun w => hQrange w)] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hCint : Integrable C μ := by
    apply Integrable.of_bound hCmeas.aestronglyMeasurable 1
    filter_upwards [hCbound] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hC2 : Integrable (fun w => C w ^ 2) μ := by
    apply Integrable.of_bound (hCmeas.pow_const 2).aestronglyMeasurable 1
    filter_upwards [hCbound] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hw.1, hw.2]
  have htailInt : Integrable (fun w => Q w ^ 2 - 2 * C w * Q w) μ := by
    have hm : Measurable (fun w => Q w ^ 2 - 2 * C w * Q w) := by fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable 3
    filter_upwards [ae_of_all μ (fun w => hQrange w), hCbound] with w hq hc
    rw [Real.norm_eq_abs]
    have hq0 : 0 ≤ Q w := hq.1
    have hq1 : Q w ≤ 1 := hq.2
    have hc0 : 0 ≤ C w := hc.1
    have hc1 : C w ≤ 1 := hc.2
    have hsq : 0 ≤ Q w ^ 2 := sq_nonneg _
    have hsq1 : Q w ^ 2 ≤ 1 := by
      calc
        Q w ^ 2 = Q w * Q w := by ring
        _ ≤ 1 * Q w := mul_le_mul_of_nonneg_right hq1 hq0
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hq1 (by norm_num)
        _ = 1 := by norm_num
    have hprod0 : 0 ≤ C w * Q w := mul_nonneg hc0 hq0
    have hprod1 : C w * Q w ≤ 1 := by
      calc
        C w * Q w ≤ 1 * 1 := by
          calc
            C w * Q w ≤ 1 * Q w := mul_le_mul_of_nonneg_right hc1 hq0
            _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hq1 (by norm_num)
        _ = 1 := by norm_num
    apply abs_le.mpr
    constructor <;> nlinarith
  have hfinal :
      ∫ w, (Q w - C w) ^ 2 ∂μ =
        ∫ w, C w ^ 2 ∂μ + ∫ w, (Q w ^ 2 - 2 * C w * Q w) ∂μ := by
    calc
      ∫ w, (Q w - C w) ^ 2 ∂μ =
          ∫ w, (C w ^ 2 + (Q w ^ 2 - 2 * C w * Q w)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with w
            ring
      _ = _ := integral_add hC2 htailInt
  change rankDistanceSq D.s (canonicalFreeRank D) C =
    rankPenaltyFromCDF D.s C (cdf D)
  unfold rankDistanceSq rankPenaltyFromCDF
  dsimp [μ, Q, b] at houter hswap htail hfinal ⊢
  calc
    ∫ w, (canonicalFreeRank D w - C w) ^ 2 ∂freeRanks D.s =
        (∫ w, C w ^ 2 ∂freeRanks D.s) +
          ∫ x in (0 : ℝ)..1, ∫ w in (cdf D x - D.s)..(1 - D.s),
            2 * (x - C w) := by
          rw [hfinal, ← htail, ← hswap, ← houter]
    _ = _ := rfl

end
