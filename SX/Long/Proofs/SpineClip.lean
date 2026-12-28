module
public import SX.Long.Statements.SpineThermal
import UShortClip
import ULongCone

namespace SKSharp.Long.Proofs

noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper SKUpper UpperFlank Spine
open scoped Classical ENNReal
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
  (P_prob c_abs clip_abs clip_cont mcq mfix mSq ov_S_sq Th_nonneg)

private theorem clip_sub_le (H x y : ℝ) :
    |SKUpper.clip H x - SKUpper.clip H y| ≤ |x - y| := by
  have h : LipschitzWith 1 (SKUpper.clip H) := by
    change LipschitzWith 1 (fun t : ℝ => max (-H) (min H t))
    exact (LipschitzWith.id.const_min H).const_max (-H)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

private theorem abs_clip_sub_le {H : ℝ} (hH : 0 ≤ H) (x y : ℝ) :
    |SKUpper.clip H x - SKUpper.clip H y| ≤ 2 * H :=
  (abs_sub _ _).trans (by linarith only [clip_abs H x hH, clip_abs H y hH])

private theorem abs_sub_clip_eq {L y : ℝ} (hL : 0 ≤ L) :
    |y - SKUpper.clip L y| = max (|y| - L) 0 := by
  by_cases hy : y ≤ L
  · by_cases hn : -L ≤ y
    · have ha := abs_le.mpr ⟨hn, hy⟩
      rw [SKUpper.clip, min_eq_right hy, max_eq_right hn, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr ha)]
    · have hneg : y ≤ -L := le_of_not_ge hn
      rw [SKUpper.clip, min_eq_right hy, max_eq_left hneg,
        abs_of_nonpos (hneg.trans (neg_nonpos.mpr hL)),
        abs_of_nonpos (sub_nonpos.mpr hneg), max_eq_left (by linarith only [hneg])]
      ring
  · have hpos : L ≤ y := le_of_not_ge hy
    rw [SKUpper.clip, min_eq_left hpos, max_eq_right (by linarith only [hL]),
      abs_of_nonneg (sub_nonneg.mpr hpos), abs_of_nonneg (hL.trans hpos),
      max_eq_left (sub_nonneg.mpr hpos)]

private theorem abs_mul_clip_sub_le {H : ℝ} (hH : 0 ≤ H) (x y : ℝ) :
    |y| * |SKUpper.clip H x - SKUpper.clip H y| ≤ 4 * H * |x - y| := by
  by_cases hy : |y| ≤ 2 * H
  · calc
      _ ≤ (2 * H) * |x - y| :=
        mul_le_mul hy (clip_sub_le H x y) (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith only [mul_nonneg hH (abs_nonneg (x - y))]
  · by_cases hxy : |y| ≤ 2 * |x - y|
    · calc
        _ ≤ (2 * |x - y|) * (2 * H) :=
          mul_le_mul hxy (abs_clip_sub_le hH x y) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · have hd := abs_le.mp (le_rfl : |x - y| ≤ |x - y|)
      have he : SKUpper.clip H x = SKUpper.clip H y := by
        rcases le_total 0 y with hpos | hneg
        · rw [abs_of_nonneg hpos] at hy hxy
          have hx : H ≤ x := by linarith only [hy, hxy, hd.1]
          have hy' : H ≤ y := by linarith only [hy, hH]
          simp only [SKUpper.clip, min_eq_left hx, min_eq_left hy']
        · rw [abs_of_nonpos hneg] at hy hxy
          have hx : x ≤ -H := by linarith only [hy, hxy, hd.2]
          have hy' : y ≤ -H := by linarith only [hy, hH]
          have hclip (t : ℝ) (ht : t ≤ -H) : SKUpper.clip H t = -H :=
            max_eq_left ((min_le_right _ _).trans ht)
          rw [hclip x hx, hclip y hy']
      rw [he, sub_self, abs_zero, mul_zero]
      positivity

private theorem weighted_clip_sub_le {H B : ℝ} (hH : 0 ≤ H) (hHB : H ≤ B)
    (x y w : ℝ) :
    |(SKUpper.clip H x - SKUpper.clip H y) * w| ≤
      9 * (B * |x - y|) + 2 * (H * max (|w| - 2 * |y| - B) 0) := by
  let δ := |SKUpper.clip H x - SKUpper.clip H y|
  let e := max (|w| - 2 * |y| - B) 0
  have he : 0 ≤ e := le_max_right _ _
  have hw : |w| ≤ 2 * |y| + B + e := by
    have h : |w| - 2 * |y| - B ≤ e := le_max_left _ _
    linarith only [h]
  calc
    _ = |w| * δ := by rw [abs_mul, mul_comm]
    _ ≤ (2 * |y| + B + e) * δ := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = 2 * (|y| * δ) + B * δ + e * δ := by ring
    _ ≤ 2 * (4 * H * |x - y|) + B * |x - y| + e * (2 * H) := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (abs_mul_clip_sub_le hH x y) (by norm_num))
          (mul_le_mul_of_nonneg_left (clip_sub_le H x y) (hH.trans hHB)))
        (mul_le_mul_of_nonneg_left (abs_clip_sub_le hH x y) he)
    _ ≤ _ := by
      change _ ≤ 9 * (B * |x - y|) + 2 * (H * e)
      linarith only [mul_le_mul_of_nonneg_right hHB (abs_nonneg (x - y))]

private theorem square_of_mixed_bound {f a b : ℝ} (h : |f| ≤ 9 * a + 3 * b) :
    f ^ 2 ≤ 256 * (a ^ 2 + b ^ 2) := by
  have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
  nlinarith only [hs, sq_nonneg (9 * a - 3 * b), sq_nonneg a, sq_nonneg b]

private theorem mixed_budget (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    256 * (a ^ 2 + b ^ 2) ≤ (32 * (a + (c + b))) ^ 2 := by
  nlinarith only [sq_nonneg a, sq_nonneg b, sq_nonneg c, mul_nonneg ha hb,
    mul_nonneg ha hc, mul_nonneg hb hc]

private def clippedPair (D : Trial) (H : ℝ) (q : Level)
    (s : Configuration D.N × Configuration D.N) : ℝ :=
  SKUpper.clip H (overlap D.N s.1 s.2 - expectedSelfOverlap D q)

private def clipDifference (d : Row) (z : LongList) (ω : ForkSample d.D) : ℝ :=
  clippedPair d.D d.H z.2 ω.2 - SKUpper.clip d.H (centeredSelf d.D z.2 ω.1)

private def coneExcess (d : Row) (z : LongList) (x : Sample d.D) : ℝ :=
  max (|centeredSelf d.D z.1 x| - 2 * |centeredSelf d.D z.2 x| - d.B) 0

private def coneCorrection (d : Row) (z : LongList) (x : Sample d.D) : ℝ :=
  let u := centeredSelf d.D z.2 x
  let w := centeredSelf d.D z.1 x
  SKUpper.clip d.H u * (w - SKUpper.clip (2 * |u| + d.B) w)

private def pathWeight (d : Row) (b : Mode) (z : LongList) (x : Sample d.D) : ℝ :=
  if b then centeredSelf d.D z.1 x else 1

private theorem clipped_self_measurable (D : Trial) (H : ℝ) (q : Level) :
    Measurable (fun x => SKUpper.clip H (centeredSelf D q x)) :=
  (clip_cont H).measurable.comp (mcq D q)

private theorem clip_difference_measurable (d : Row) (z : LongList) :
    Measurable (clipDifference d z) :=
  ((measurable_of_finite (clippedPair d.D d.H z.2)).comp measurable_snd).sub
    ((clipped_self_measurable d.D d.H z.2).comp measurable_fst)

private theorem cone_excess_measurable (d : Row) (z : LongList) :
    Measurable (coneExcess d z) :=
  (((mcq d.D z.1).abs.sub ((mcq d.D z.2).abs.const_mul 2)).sub_const d.B).max measurable_const

private theorem cone_excess_nonneg (d : Row) (z : LongList) (x : Sample d.D) :
    0 ≤ coneExcess d z x := le_max_right _ _

private theorem cone_correction_measurable (d : Row) (z : LongList) :
    Measurable (coneCorrection d z) := by
  have ht : Measurable (fun x : Sample d.D => 2 * |centeredSelf d.D z.2 x| + d.B) :=
    ((mcq d.D z.2).abs.const_mul 2).add_const d.B
  have hw := mcq d.D z.1
  exact (clipped_self_measurable d.D d.H z.2).mul (hw.sub (ht.neg.max (ht.min hw)))

private theorem path_weight_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (pathWeight d b z) := by
  cases b with
  | false => exact measurable_const
  | true => exact mcq d.D z.1

private theorem path_weight_abs_le (d : Row) (b : Mode) (z : LongList) (x : Sample d.D) :
    |pathWeight d b z x| ≤ 1 := by
  cases b with
  | false => simp [pathWeight]
  | true => simpa [pathWeight] using c_abs d.D z.1 x

private theorem shifted_fresh_linear (d : Row) (z : LongList) (ω : ForkSample d.D) :
    Spine.shifted d false z false ω = clipDifference d z ω := by
  simp [Spine.shifted, Spine.test, centeredPairClipAt, clipDifference, clippedPair]

private theorem shifted_fresh_mixed (d : Row) (z : LongList) (ω : ForkSample d.D) :
    Spine.shifted d true z false ω = clipDifference d z ω * centeredSelf d.D z.1 ω.1 +
      coneCorrection d z ω.1 := by
  simp [Spine.shifted, Spine.test, centeredPairClipAt, clipDifference, clippedPair, coneCorrection]
  ring

private theorem shifted_old (d : Row) (b : Mode) (z : LongList) (ω : ForkSample d.D) :
    Spine.shifted d b z true ω =
      (clippedPair d.D d.H z.2 ω.2 - pairClipAt d.D d.H z.2 ω.1) * pathWeight d b z ω.1 := by
  change (clippedPair d.D d.H z.2 ω.2 - clipMeanAt d.D d.H z.2) * pathWeight d b z ω.1 -
      (pairClipAt d.D d.H z.2 ω.1 - clipMeanAt d.D d.H z.2) * pathWeight d b z ω.1 = _
  rw [← sub_mul, sub_sub_sub_cancel_right]

private theorem pair_argument_sub_self (D : Trial) (q : Level) (ω : ForkSample D) :
    (overlap D.N ω.2.1 ω.2.2 - expectedSelfOverlap D q) - centeredSelf D q ω.1 =
      thermalResidual D q ω := by
  unfold centeredSelf thermalResidual
  ring

private theorem clip_difference_sq_le (d : Row) (z : LongList) (ω : ForkSample d.D) :
    clipDifference d z ω ^ 2 ≤ thermalResidual d.D z.2 ω ^ 2 := by
  apply sq_le_sq.mpr
  simpa only [clipDifference, clippedPair, pair_argument_sub_self] using
    clip_sub_le d.H (overlap d.D.N ω.2.1 ω.2.2 - expectedSelfOverlap d.D z.2)
      (centeredSelf d.D z.2 ω.1)

private theorem mixed_difference_bound (d : Row) (hd : Data d) (z : LongList)
    (ω : ForkSample d.D) :
    |clipDifference d z ω * centeredSelf d.D z.1 ω.1| ≤
      9 * (d.B * |thermalResidual d.D z.2 ω|) + 2 * (d.H * coneExcess d z ω.1) := by
  simpa only [clipDifference, clippedPair, coneExcess, pair_argument_sub_self] using
    weighted_clip_sub_le hd.pos.1.le hd.pos.2.1
      (overlap d.D.N ω.2.1 ω.2.2 - expectedSelfOverlap d.D z.2)
      (centeredSelf d.D z.2 ω.1) (centeredSelf d.D z.1 ω.1)

private theorem cone_correction_bound (d : Row) (hd : Data d) (z : LongList)
    (x : Sample d.D) :
    |coneCorrection d z x| ≤ d.H * coneExcess d z x := by
  have hL : 0 ≤ 2 * |centeredSelf d.D z.2 x| + d.B :=
    add_nonneg (by positivity) (hd.pos.1.le.trans hd.pos.2.1)
  unfold coneCorrection coneExcess
  dsimp only
  rw [abs_mul, abs_sub_clip_eq hL, sub_add_eq_sub_sub]
  exact mul_le_mul_of_nonneg_right (clip_abs _ _ hd.pos.1.le) (le_max_right _ _)

private theorem square_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : Integrable (fun x => f x ^ 2) μ := by
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2

private theorem replica_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (replicaLaw D q) :=
  vectorConditionalReplicaLaw_probability _ _ _ _ _ _

private theorem terminal_markov (D : Trial) (q : Level) : IsMarkovKernel (terminalKernel D q) :=
  vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _

private theorem replica_path_marginal (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.fst = physicalLaw D := by
  let _ := P_prob D
  let _ := terminal_markov D q
  change (physicalLaw D ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)).fst = physicalLaw D
  exact Measure.fst_compProd _ _

private theorem thermal_square_integrable (D : Trial) (q : Level) :
    Integrable (fun ω => thermalResidual D q ω ^ 2) (replicaLaw D q) := by
  let _ := replica_probability D q
  have hO : Measurable (fun ω : ForkSample D => overlap D.N ω.2.1 ω.2.2) :=
    (measurable_of_finite (fun s : Configuration D.N × Configuration D.N =>
      overlap D.N s.1 s.2)).comp measurable_snd
  have hT : Measurable (thermalResidual D q) := hO.sub ((mSq D q).comp measurable_fst)
  exact Integrable.of_bound (hT.pow_const 2).aestronglyMeasurable 4 (.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, thermalResidual] using ov_S_sq D q ω.1 ω.2.1 ω.2.2)

private theorem cone_square_integral (d : Row) (z : LongList) (hB : 0 ≤ d.B) :
    Integrable (fun ω : ForkSample d.D => coneExcess d z ω.1 ^ 2) (replicaLaw d.D z.2) ∧
    (∫ ω : ForkSample d.D, coneExcess d z ω.1 ^ 2 ∂replicaLaw d.D z.2) =
      actualConeAt d.D d.B z := by
  let _ := P_prob d.D
  have hi : Integrable (fun x => coneExcess d z x ^ 2) (physicalLaw d.D) := by
    refine square_integrable (cone_excess_measurable d z) 1 fun x => ?_
    rw [abs_of_nonneg (cone_excess_nonneg d z x)]
    exact max_le (by linarith only [c_abs d.D z.1 x, abs_nonneg (centeredSelf d.D z.2 x), hB])
      zero_le_one
  refine ⟨?_, ?_⟩
  · rw [← replica_path_marginal d.D z.2] at hi
    exact hi.comp_measurable measurable_fst
  · change _ = ∫ x, coneExcess d z x ^ 2 ∂physicalLaw d.D
    rw [← replica_path_marginal d.D z.2,
      integral_map measurable_fst.aemeasurable ((cone_excess_measurable d z).pow_const 2).aestronglyMeasurable]

private theorem tau_sq (d : Row) (q : Level) : tau d q ^ 2 = physicalThermalSquare d.D q :=
  Real.sq_sqrt (Th_nonneg d.D q)

private theorem linear_payment (d : Row) (z : LongList) {f : ForkSample d.D → ℝ}
    (hm : Measurable f) (hb : ∀ ω, f ω ^ 2 ≤ thermalResidual d.D z.2 ω ^ 2) :
    Integrable (fun ω => f ω ^ 2) (replicaLaw d.D z.2) ∧
    (∫ ω, f ω ^ 2 ∂replicaLaw d.D z.2) ≤ loss d false z ^ 2 := by
  have hT := thermal_square_integrable d.D z.2
  have hf := hT.mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb ω)
  refine ⟨hf, (integral_mono hf hT hb).trans ?_⟩
  change physicalThermalSquare d.D z.2 ≤ (32 * tau d z.2) ^ 2
  rw [← tau_sq]
  nlinarith only [sq_nonneg (tau d z.2)]

private theorem mixed_payment (d : Row) (hd : Data d) (z : LongList) {f : ForkSample d.D → ℝ}
    (hm : Measurable f) (hb : ∀ ω, f ω ^ 2 ≤
      256 * (d.B ^ 2 * thermalResidual d.D z.2 ω ^ 2 + d.H ^ 2 * coneExcess d z ω.1 ^ 2)) :
    Integrable (fun ω => f ω ^ 2) (replicaLaw d.D z.2) ∧
    (∫ ω, f ω ^ 2 ∂replicaLaw d.D z.2) ≤ loss d true z ^ 2 := by
  have hH := hd.pos.1.le
  have hB := hH.trans hd.pos.2.1
  have hiT := thermal_square_integrable d.D z.2
  obtain ⟨hiC, hC⟩ := cone_square_integral d z hB
  have hi := ((hiT.const_mul (d.B ^ 2)).fun_add (hiC.const_mul (d.H ^ 2))).const_mul (256 : ℝ)
  have hf := hi.mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb ω)
  refine ⟨hf, (integral_mono hf hi hb).trans ?_⟩
  change (∫ ω, 256 * (d.B ^ 2 * thermalResidual d.D z.2 ω ^ 2 +
    d.H ^ 2 * coneExcess d z ω.1 ^ 2) ∂replicaLaw d.D z.2) ≤ _
  rw [integral_const_mul, integral_add (hiT.const_mul _) (hiC.const_mul _), integral_const_mul,
    integral_const_mul, hC]
  change 256 * (d.B ^ 2 * physicalThermalSquare d.D z.2 + d.H ^ 2 * actualConeAt d.D d.B z) ≤
    (32 * (d.B * tau d z.2 + d.H * (tau d z.1 + Real.sqrt (actualConeAt d.D d.B z)))) ^ 2
  conv_lhs =>
    rw [← tau_sq, ← Real.sq_sqrt (actualConeAt_nonneg d.D d.B z), ← mul_pow, ← mul_pow]
  rw [mul_add d.H]
  exact mixed_budget _ _ _ (mul_nonneg hB (Real.sqrt_nonneg _))
    (mul_nonneg hH (Real.sqrt_nonneg _)) (mul_nonneg hH (Real.sqrt_nonneg _))

private theorem reference_payment (d : Row) (hd : Data d) (z : LongList) (b : Mode) :
    let f := fun ω : ForkSample d.D => clipDifference d z ω * pathWeight d b z ω.1
    Integrable (fun ω => f ω ^ 2) (replicaLaw d.D z.2) ∧
    (∫ ω, f ω ^ 2 ∂replicaLaw d.D z.2) ≤ loss d b z ^ 2 := by
  cases b with
  | false =>
    simpa [pathWeight] using
      linear_payment d z (clip_difference_measurable d z) (clip_difference_sq_le d z)
  | true =>
    refine mixed_payment d hd z ((clip_difference_measurable d z).mul
      ((path_weight_measurable d true z).comp measurable_fst)) fun ω => ?_
    have hb := mixed_difference_bound d hd z ω
    have he := mul_nonneg hd.pos.1.le (cone_excess_nonneg d z ω.1)
    have h : |clipDifference d z ω * pathWeight d true z ω.1| ≤
        9 * (d.B * |thermalResidual d.D z.2 ω|) + 3 * (d.H * coneExcess d z ω.1) :=
      hb.trans (by linarith only [he])
    simpa only [mul_pow, sq_abs] using square_of_mixed_bound h

private theorem fresh_payment (d : Row) (hd : Data d) (z : LongList) (b : Mode) :
    Integrable (fun ω => Spine.shifted d b z false ω ^ 2) (replicaLaw d.D z.2) ∧
    (∫ ω, Spine.shifted d b z false ω ^ 2 ∂replicaLaw d.D z.2) ≤ loss d b z ^ 2 := by
  cases b with
  | false =>
    simpa only [shifted_fresh_linear] using
      linear_payment d z (clip_difference_measurable d z) (clip_difference_sq_le d z)
  | true =>
    refine mixed_payment d hd z ?_ fun ω => ?_
    · rw [funext (shifted_fresh_mixed d z)]
      exact ((clip_difference_measurable d z).mul ((mcq d.D z.1).comp measurable_fst)).add
        ((cone_correction_measurable d z).comp measurable_fst)
    · have h : |Spine.shifted d true z false ω| ≤
          9 * (d.B * |thermalResidual d.D z.2 ω|) + 3 * (d.H * coneExcess d z ω.1) := by
        rw [shifted_fresh_mixed]
        refine (abs_add_le _ _).trans ?_
        linarith only [add_le_add (mixed_difference_bound d hd z ω)
          (cone_correction_bound d hd z ω.1)]
      simpa only [mul_pow, sq_abs] using square_of_mixed_bound h

private theorem old_square_integrable (d : Row) (hd : Data d) (z : LongList) (b : Mode) :
    Integrable (fun ω => Spine.shifted d b z true ω ^ 2) (replicaLaw d.D z.2) := by
  let _ := replica_probability d.D z.2
  have hp := mfix (pairClipAt_joint d.D d.ht.1 d.H) z.2
  refine square_integrable (C := 2 * d.H) ?_ fun ω => ?_
  · rw [funext (shifted_old d b z)]
    exact (((measurable_of_finite (clippedPair d.D d.H z.2)).comp measurable_snd).sub
      (hp.comp measurable_fst)).mul ((path_weight_measurable d b z).comp measurable_fst)
  · rw [shifted_old, abs_mul]
    have ha : |clippedPair d.D d.H z.2 ω.2 - pairClipAt d.D d.H z.2 ω.1| ≤ 2 * d.H :=
      (abs_sub _ _).trans (by
        have hc : |clippedPair d.D d.H z.2 ω.2| ≤ d.H := clip_abs _ _ hd.pos.1.le
        linarith only [hc, pairClipAt_abs_le d.D hd.pos.1.le z.2 ω.1])
    calc
      _ ≤ (2 * d.H) * 1 :=
        mul_le_mul ha (path_weight_abs_le d b z ω.1) (abs_nonneg _)
          (mul_nonneg (by norm_num) hd.pos.1.le)
      _ = _ := mul_one _

private theorem replica_clip_mean (D : Trial) (H : ℝ) (q : Level) :
    ∀ᵐ x ∂physicalLaw D,
      (∫ s, clippedPair D H q s ∂(terminalKernel D q ×ₖ terminalKernel D q) x) =
        pairClipAt D H q x := by
  let _ := terminal_markov D q
  filter_upwards [QuantitativeFollowup.vectorConditionalTerminalSpinKernel_eq_endpoint
    (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with x hx
  rw [Kernel.prod_apply, show terminalKernel D q x = _ from hx,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, pairClipAt]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul]
  rfl

private theorem weighted_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Ω → ℝ)
    (hA : Integrable A ν) (hA2 : Integrable (fun x => A x ^ 2) ν) (c w : ℝ) :
    (∫ x, ((A x - (∫ y, A y ∂ν)) * w) ^ 2 ∂ν) ≤ ∫ x, ((A x - c) * w) ^ 2 ∂ν := by
  let m := ∫ y, A y ∂ν
  have second_moment (k : ℝ) :
      (∫ x, (A x - k) ^ 2 ∂ν) = (∫ x, A x ^ 2 ∂ν) - (2 * k) * m + k ^ 2 := by
    have expand (x : Ω) : (A x - k) ^ 2 = A x ^ 2 - (2 * k) * A x + k ^ 2 := by ring
    simp_rw [expand]
    rw [integral_add (hA2.sub' (hA.const_mul (2 * k))) (integrable_const _),
      integral_sub hA2 (hA.const_mul (2 * k)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  change (∫ x, ((A x - m) * w) ^ 2 ∂ν) ≤ _
  simp_rw [mul_pow, integral_mul_const, second_moment]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg w)
  nlinarith only [sq_nonneg (m - c)]

private theorem old_le_reference (d : Row) (z : LongList) (b : Mode)
    (hOld : Integrable (fun ω => Spine.shifted d b z true ω ^ 2) (replicaLaw d.D z.2))
    (hRef : Integrable (fun ω : ForkSample d.D => (clipDifference d z ω * pathWeight d b z ω.1) ^ 2)
      (replicaLaw d.D z.2)) :
    (∫ ω, Spine.shifted d b z true ω ^ 2 ∂replicaLaw d.D z.2) ≤
      ∫ ω : ForkSample d.D, (clipDifference d z ω * pathWeight d b z ω.1) ^ 2
        ∂replicaLaw d.D z.2 := by
  let _ := P_prob d.D
  let _ := terminal_markov d.D z.2
  let K := terminalKernel d.D z.2 ×ₖ terminalKernel d.D z.2
  change Integrable _ (physicalLaw d.D ⊗ₘ K) at hOld hRef
  change (∫ ω, Spine.shifted d b z true ω ^ 2 ∂(physicalLaw d.D ⊗ₘ K)) ≤
    ∫ ω : ForkSample d.D, (clipDifference d z ω * pathWeight d b z ω.1) ^ 2
      ∂(physicalLaw d.D ⊗ₘ K)
  rw [Measure.integral_compProd hOld, Measure.integral_compProd hRef]
  refine integral_mono_ae hOld.integral_compProd hRef.integral_compProd ?_
  filter_upwards [replica_clip_mean d.D d.H z.2] with x hx
  simp only [shifted_old, clipDifference]
  rw [← hx]
  exact weighted_variance_le (K x) (clippedPair d.D d.H z.2)
    Integrable.of_finite Integrable.of_finite _ _

public theorem SpineClip : SKSharp.Long.Spine.ClipStatement := by
  intro d hd b z _ a
  cases a with
  | false => exact fresh_payment d hd z b
  | true =>
    obtain ⟨hRef, hBound⟩ := reference_payment d hd z b
    have hOld := old_square_integrable d hd z b
    exact ⟨hOld, (old_le_reference d z b hOld hRef).trans hBound⟩

end
end SKSharp.Long.Proofs
