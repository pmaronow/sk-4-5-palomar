module
public import SKUpper.Statements.I.MiddleTrialConstruction

@[expose] public section
noncomputable section
open MeasureTheory Set

public theorem SKUpper.W.K_4_4_1_07da86cd398d.main :
    SKUpper.MiddleCenterGeometryStatement := by
  intro O K hβ hwindow hOrd
  have hNpos : 0 < (O.N : ℝ) := by
    exact_mod_cast O.positiveSize
  have hNge : (1 : ℝ) ≤ (O.N : ℝ) := by
    have h : 1 ≤ O.N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt O.positiveSize)
    exact_mod_cast h
  have hwpos : 0 < SKUpper.rampWeight O.N := by
    unfold SKUpper.rampWeight
    exact Real.rpow_pos_of_pos hNpos _
  have hwle : SKUpper.rampWeight O.N ≤ 1 := by
    unfold SKUpper.rampWeight
    apply Real.rpow_le_one_of_one_le_of_nonpos hNge
    norm_num
  have hcoef : 0 ≤ 1 - SKUpper.rampWeight O.N := by linarith
  have hden : 0 < 1 - O.s := by linarith [O.floorRange.2]
  have hqmeas : Measurable (fun w : ℝ => (SKUpper.freeQuantile O w : ℝ)) :=
    continuous_subtype_val.measurable.comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable O.profile.val O.s)
  have hformula (w : ℝ) : SKUpper.middleCenter O w =
      (1 - SKUpper.rampWeight O.N) * (SKUpper.freeQuantile O w : ℝ) +
        SKUpper.rampWeight O.N * (w / (1 - O.s)) := by
    dsimp [SKUpper.middleCenter, SKUpper.rampedCenter]
    ring
  have hslope : SKUpper.RankSlope (SKUpper.middleCenter O)
      (Ioo 0 (1 - O.s)) (SKUpper.rampWeight O.N / (1 - O.s)) := by
    intro u v hu hv huv
    have hq : (SKUpper.freeQuantile O u : ℝ) ≤
        (SKUpper.freeQuantile O v : ℝ) := by
      change QuantitativeFollowup.parisiQuantile O.profile.val (O.s + u) ≤
        QuantitativeFollowup.parisiQuantile O.profile.val (O.s + v)
      exact QuantitativeFollowup.parisiQuantile_monotone O.profile.val (by linarith)
    have hfirst : 0 ≤ (1 - SKUpper.rampWeight O.N) *
        ((SKUpper.freeQuantile O v : ℝ) - (SKUpper.freeQuantile O u : ℝ)) :=
      mul_nonneg hcoef (sub_nonneg.mpr hq)
    have hdiff : SKUpper.middleCenter O v - SKUpper.middleCenter O u -
        SKUpper.rampWeight O.N / (1 - O.s) * (v - u) =
          (1 - SKUpper.rampWeight O.N) *
            ((SKUpper.freeQuantile O v : ℝ) - (SKUpper.freeQuantile O u : ℝ)) := by
      rw [hformula v, hformula u]
      field_simp [ne_of_gt hden]
      ring
    change SKUpper.rampWeight O.N / (1 - O.s) * (v - u) ≤
      SKUpper.middleCenter O v - SKUpper.middleCenter O u
    linarith
  have hcenter : SKUpper.IsCenter O.s (SKUpper.middleCenter O) := by
    refine ⟨?_, ?_, ?_⟩
    · change Measurable (fun w : ℝ =>
        (1 - SKUpper.rampWeight O.N) * (SKUpper.freeQuantile O w : ℝ) +
          SKUpper.rampWeight O.N * w / (1 - O.s))
      exact (measurable_const.mul hqmeas).add
        ((measurable_const.mul measurable_id).div_const (1 - O.s))
    · intro u hu v hv huv
      rcases lt_or_eq_of_le huv with huvlt | heq
      · have hnonneg : 0 ≤ SKUpper.rampWeight O.N / (1 - O.s) * (v - u) :=
          mul_nonneg (div_nonneg hwpos.le hden.le) (sub_nonneg.mpr huvlt.le)
        have h := hslope hu hv huvlt
        linarith
      · subst v
        rfl
    · intro w hw
      have hq : (SKUpper.freeQuantile O w : ℝ) ∈ Icc (0 : ℝ) 1 :=
        (SKUpper.freeQuantile O w).property
      have ht0 : 0 ≤ w / (1 - O.s) := div_nonneg hw.1.le hden.le
      have ht1 : w / (1 - O.s) ≤ 1 := by
        apply (div_le_iff₀ hden).2
        simpa using hw.2.le
      have hlow1 : 0 ≤ (1 - SKUpper.rampWeight O.N) *
          (SKUpper.freeQuantile O w : ℝ) := mul_nonneg hcoef hq.1
      have hlow2 : 0 ≤ SKUpper.rampWeight O.N * (w / (1 - O.s)) :=
        mul_nonneg hwpos.le ht0
      have hupp1 : (1 - SKUpper.rampWeight O.N) *
          (SKUpper.freeQuantile O w : ℝ) ≤ 1 - SKUpper.rampWeight O.N :=
        (mul_le_mul_of_nonneg_left hq.2 hcoef).trans_eq (by ring)
      have hupp2 : SKUpper.rampWeight O.N * (w / (1 - O.s)) ≤
          SKUpper.rampWeight O.N :=
        (mul_le_mul_of_nonneg_left ht1 hwpos.le).trans_eq (by ring)
      rw [hformula w]
      constructor <;> nlinarith
  have hmass : SKUpper.CenterRadius O (SKUpper.middleCenter O)
      (SKUpper.rampWeight O.N) := by
    refine ⟨hwpos.le, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hq : (SKUpper.freeQuantile O w : ℝ) ∈ Icc (0 : ℝ) 1 :=
      (SKUpper.freeQuantile O w).property
    have ht0 : 0 ≤ w / (1 - O.s) := div_nonneg hw.1.le hden.le
    have ht1 : w / (1 - O.s) ≤ 1 := by
      apply (div_le_iff₀ hden).2
      simpa using hw.2.le
    have habs : |(SKUpper.freeQuantile O w : ℝ) - w / (1 - O.s)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hq.1, hq.2, ht0, ht1]
    have hdiff : (SKUpper.freeQuantile O w : ℝ) - SKUpper.middleCenter O w =
        SKUpper.rampWeight O.N *
          ((SKUpper.freeQuantile O w : ℝ) - w / (1 - O.s)) := by
      rw [hformula w]
      field_simp [ne_of_gt hden]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hwpos.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left habs hwpos.le
  exact ⟨hcenter, hmass, hslope⟩
