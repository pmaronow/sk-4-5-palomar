module
public import SKUpper.Route.Marked.ThirdNativeMixedRankPrice
public import SKUpper.Route.Marked.ThirdNativeOddCut
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import all SKUpper.Assemblies.III.TaylorThirdNativeCellsV2
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice
open private thirdWeightedMoment_integrable from SKUpper.Assemblies.III.TaylorThirdNativeCellsV2

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

private theorem actual_width_base (D : Trial) (trial : TrialClass) (w : ℝ) :
    comparisonWidth D trial w w = w * logSize D.N ^ w * comparisonWidth D trial 1 0 := by
  simp only [comparisonWidth, Real.rpow_zero, mul_one, one_mul]

private theorem actual_width_inverse_le (D : Trial) (trial : TrialClass)
    {w : ℝ} (hw : 1 ≤ w) : (D.N : ℝ)⁻¹ ≤ comparisonWidth D trial w w := by
  have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
    unfold scalarExcess Paper.parisiPDEValue
    exact sub_nonneg.mpr (csInf_le (Paper.bddBelow_parisiPDESet _ D.positiveBeta.ne' _)
      ⟨D.profile.val, rfl⟩)
  have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
    le_min zero_le_one (Real.rpow_nonneg hexcess _)
  have hclock : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hdefect : 0 ≤ baseDefect D.N D.β D.ρ ^ (1 / 5 : ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg hclock _) _
  have hbase : (D.N : ℝ)⁻¹ ≤ comparisonWidth D trial 1 0 := by
    have hs := D.floorRange.1.le
    cases trial <;> simp only [comparisonWidth, uninflatedWidth, Real.rpow_zero, mul_one, one_mul]
    all_goals linarith
  rw [actual_width_base]
  exact hbase.trans (le_mul_of_one_le_left ((inv_nonneg.mpr (Nat.cast_nonneg _)).trans hbase)
    (one_le_mul_of_one_le_of_one_le hw (Real.one_le_rpow (logSize_ge_one _) (by linarith))))

private def cutConstant (β : ℝ) : ℝ :=
  (8 * Real.exp (β ^ 2)) ^ 2 * (2 * β ^ 2 + 2 * β ^ 4)

private theorem cutConstant_pos {β : ℝ} (hβ : 1 < β) : 0 < cutConstant β := by
  have : 0 < β := by linarith
  unfold cutConstant
  positivity

private theorem cutCost_le_constant {D : Trial} {β : ℝ} (hβ : D.β = β)
    (hN : 2 ≤ D.N) : cutCost D 8 ≤ cutConstant β := by
  have hspeed := scalarColumnSpeed_mem_Icc D hN
  have hs := hspeed.2
  rw [hβ] at hs
  have hn : 0 ≤ scalarSpeed D := (by positivity : 0 ≤ D.β ^ 2 / 2).trans hspeed.1
  have hsq : (scalarSpeed D) ^ 2 ≤ β ^ 4 := by
    have hh := (sq_le_sq₀ hn (sq_nonneg β)).2 hs
    nlinarith
  unfold cutCost cutConstant
  norm_num only [Nat.cast_ofNat]
  apply mul_le_mul
  · exact (sq_le_sq₀ (by positivity) (by positivity)).2
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by norm_num))
  · linarith only [hs, hsq]
  · positivity
  · positivity

private theorem measured_clock (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (dom : sourceTestDomain D K trial) : Measurable (varianceMap D) := by
  cases trial with
  | ordinary =>
    rw [Marked.trialVarianceTransportV4 D K .ordinary dom.2.2]
    exact measurable_id
  | hard =>
    obtain ⟨e, he⟩ := (Marked.trialVarianceTransportV4 D K .hard dom.2.2).1.2.2.2.1
    rw [← funext he]
    exact e.continuous.measurable
  | middle =>
    obtain ⟨e, he⟩ := (Marked.trialVarianceTransportV4 D K .middle dom.2.2).1.2.2.2.1
    rw [← funext he]
    exact e.continuous.measurable

private theorem clock_coordinate_le (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (dom : sourceTestDomain D K trial) {Δ C : ℝ} (hcmp : RootWidthComparison D Δ C)
    (z : Level) : (varianceMap D z : ℝ) ≤ C * (cdf D z + Δ) := by
  cases trial with
  | ordinary =>
    rw [Marked.trialVarianceTransportV4 D K .ordinary dom.2.2]
    exact (hcmp.1 z z.property).2
  | hard =>
    rw [← ((Marked.trialVarianceTransportV4 D K .hard dom.2.2).2.1 z).1]
    exact (hcmp.2.1 (varianceMap D z) (varianceMap D z).property).2
  | middle =>
    rw [← ((Marked.trialVarianceTransportV4 D K .middle dom.2.2).2.1 z).1]
    exact (hcmp.2.1 (varianceMap D z) (varianceMap D z).property).2

theorem uniform_cut_budget (root : CommonRootWidthStatement) (β w : ℝ)
    (hβ : 1 < β) (hw : 1 ≤ w) :
    ∃ R b : ℝ, 0 < R ∧ 0 ≤ b ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → ∀ z : Level,
          cutCost D 8 * (varianceMap D z : ℝ) ≤
            R * logSize D.N ^ b * (cdf D z + comparisonWidth D trial w w) := by
  obtain ⟨b, C, c, k, B, hb, hC, hc, hk, hB, N, widths⟩ := root β hβ
  let R := cutConstant β * C * b
  have hCb : 0 < cutConstant β * C := mul_pos (cutConstant_pos hβ) (zero_lt_one.trans_le hC)
  exact ⟨R, b, mul_pos hCb (zero_lt_one.trans_le hb), zero_le_one.trans hb, by
    intro D K trial hD dom z
    let L := logSize D.N
    let Δ := comparisonWidth D trial w w
    let Δ₀ := comparisonWidth D trial b b
    let W := comparisonWidth D trial 1 0
    let S := b * L ^ b
    have hL : 1 ≤ L := logSize_ge_one _
    have hs : 1 ≤ S :=
      one_le_mul_of_one_le_of_one_le hb (Real.one_le_rpow hL (zero_le_one.trans hb))
    have he : Δ₀ = S * W := actual_width_base D trial b
    have hW : 0 ≤ W := by
      by_contra! h
      have hWidthPos : 0 < Δ₀ :=
        (inv_pos.mpr (Nat.cast_pos.mpr D.positiveSize)).trans_le (widths D K hD trial dom.2.2).1
      rw [he] at hWidthPos
      exact (mul_neg_of_pos_of_neg (zero_lt_one.trans_le hs) h).not_gt hWidthPos
    have hWD : W ≤ Δ := by
      change W ≤ comparisonWidth D trial w w
      rw [actual_width_base]
      exact le_mul_of_one_le_left hW
        (one_le_mul_of_one_le_of_one_le hw (Real.one_le_rpow hL (zero_le_one.trans hw)))
    have hWidth : Δ₀ ≤ S * Δ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hWD (zero_le_one.trans hs)
    have hCDF : 0 ≤ cdf D z := Paper.parisiCDF_nonneg D.profile.val z
    have hShape : cdf D z + Δ₀ ≤ S * (cdf D z + Δ) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hCDF hs) hWidth
    have hvar := clock_coordinate_le D K trial dom (widths D K hD trial dom.2.2).2.1 z
    calc
      _ ≤ cutConstant β * (varianceMap D z : ℝ) :=
        mul_le_mul_of_nonneg_right (cutCost_le_constant hD dom.2.1) (varianceMap D z).property.1
      _ ≤ cutConstant β * (C * (cdf D z + Δ₀)) :=
        mul_le_mul_of_nonneg_left hvar (cutConstant_pos hβ).le
      _ ≤ (cutConstant β * C) * (S * (cdf D z + Δ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hShape hCb.le
      _ = _ := by
        dsimp only [R, S, L, Δ]
        ring⟩

structure UniformBudgetOn (D : Trial) (Δ v A : ℝ) : Prop where
  time_pos : 0 < D.ρ
  width_lower : (D.N : ℝ)⁻¹ ≤ Δ
  band_pos : 0 < v
  cut : ∀ z : Level, cutCost D 8 * (varianceMap D z : ℝ) ≤
    A * logSize D.N ^ A * (cdf D z + Δ)
  upperTail : (∫ z in {z : Level | v ≤ cdf D z}, cube D z ∂freeMeasure D) ≤
    taylorThirdIndependentScaleV2 D Δ v A
  weightedLow : Integrable (fun z : Level => (cdf D z + Δ) * cube D z) (freeMeasure D) ∧
    (∫ z : Level, (cdf D z + Δ) * cube D z ∂freeMeasure D) ≤ taylorThirdIndependentScaleV2 D Δ v A
  cutWeightedLow :
    Integrable (fun z : Level => (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) (freeMeasure D) ∧
    (∫ z, (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z ∂freeMeasure D) ≤
      taylorThirdIndependentScaleV2 D Δ v A
  firstFraction : (∫ z, cube D z ^ (1/3 : ℝ) ∂freeMeasure D) ≤
    (taylorThirdIndependentScaleV2 D Δ v A) ^ (1/3 : ℝ)
  secondFraction : (∫ z, cube D z ^ (2/3 : ℝ) ∂freeMeasure D) ≤
    (taylorThirdIndependentScaleV2 D Δ v A) ^ (2/3 : ℝ)
  twoCreations : (∫ r, cube D (freeQuantile D (r 0)) ^ (2/3 : ℝ) *
      cube D (freeQuantile D (r 1)) ^ (1/3 : ℝ) ∂taylorCreationRankLawV2 D 2) ≤
    taylorThirdIndependentScaleV2 D Δ v A
  threeCreations : (∫ r, ∏ i : Fin 3, cube D (freeQuantile D (r i)) ^ (1/3 : ℝ)
      ∂taylorCreationRankLawV2 D 3) ≤ taylorThirdIndependentScaleV2 D Δ v A

private theorem mono_log_price {L A c d : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hcA : c ≤ A) (hd : d ≤ A) : c * L ^ d ≤ A * L ^ A :=
  mul_le_mul hcA (Real.rpow_le_rpow_of_exponent_le hL hd) (by positivity) (hc.trans hcA)

private theorem integrated_cut_price (D : Trial) (hρ : 0 < D.ρ) {Δ T : ℝ}
    (hΔ : 0 ≤ Δ) (hMap : Measurable (varianceMap D))
    (hCut : ∀ z : Level, cutCost D 8 * (varianceMap D z : ℝ) ≤ T * (cdf D z + Δ))
    (hCut₀ : 0 ≤ cutCost D 8) :
    Integrable (fun z : Level => (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) (freeMeasure D) ∧
    (∫ z, (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z ∂freeMeasure D) ≤
      T * ∫ z, (cdf D z + Δ) * cube D z ∂freeMeasure D := by
  let g (z : Level) := (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z
  let W (z : Level) := (cdf D z + Δ) * cube D z
  have hi : Integrable W (freeMeasure D) := thirdWeightedMoment_integrable D hρ Δ hΔ
  have hg : Measurable g :=
    (measurable_const.mul (measurable_subtype_coe.comp hMap)).mul (cube_continuous D hρ).measurable
  have hg₀ (z : Level) : 0 ≤ g z :=
    mul_nonneg (mul_nonneg hCut₀ (varianceMap D z).property.1) (cube_nonneg D z)
  have hbound (z : Level) : g z ≤ T * W z := calc
    _ ≤ (T * (cdf D z + Δ)) * cube D z := mul_le_mul_of_nonneg_right (hCut z) (cube_nonneg D z)
    _ = _ := by unfold W; ring
  have hgI := (hi.const_mul T).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hg₀ z)]; exact hbound z)
  refine ⟨hgI, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hgI (hi.const_mul T) hbound

theorem uniform_budget (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (β w a : ℝ)
    (hβ : 1 < β) (hw : 1 ≤ w) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → TaylorFourthCriterion D trial w a → ∀ j : ℕ,
          UniformBudgetOn D (comparisonWidth D trial w w) (bandValue D.s j) A := by
  obtain ⟨R,b,hR,hb,cutBound⟩ := uniform_cut_budget root β w hβ hw
  obtain ⟨C,_,hC,_,momentBounds⟩ := taylor_moment_bounds root cubes fourths β w a hβ hw ha
  let F := ((a+a+2) / Real.log 2 + 2) * (6*(1+a))
  let W := 4 * C * (1+a)
  let E := C * F ^ (3/2 : ℝ)
  let A := 1 + C + R + W + R*W + E + (b+C+a+(a+1)*(3/2 : ℝ))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF : 0 < F := by dsimp [F]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hRW : 0 ≤ R * W := mul_nonneg hR.le hW.le
  have hdeg : 0 ≤ (a+1)*(3/2 : ℝ) := by positivity
  have hA : 0 < A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hb, ha, hdeg]
  refine ⟨A, hA, ?_⟩
  intro D K trial hD dom criterion j
  let L := logSize D.N
  let M := clockMass D.N D.β D.ρ
  let Δ := comparisonWidth D trial w w
  let v := bandValue D.s j
  let B := C * L ^ C / M
  let P := B * (F * L ^ (a+1)) ^ (3/2 : ℝ)
  let S := taylorThirdIndependentScaleV2 D Δ v A
  have hModel := momentTrial_of_sourceDomain Marked.trialPenalizedSlopeV4 dom
  have hρ := hModel.2.2.1
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hL : 1 ≤ L := logSize_ge_one _
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hΔN : (D.N : ℝ)⁻¹ ≤ Δ := actual_width_inverse_le D trial hw
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans hΔN
  have hv : 0 < v := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
  have hFactor : 1 ≤ 1 + Δ / v := le_add_of_nonneg_right (div_nonneg hΔ hv.le)
  have hSize : Δ ^ 2 / D.s ≤ a * L ^ a := criterion
  have hPrice (c d : ℝ) (hc : 0 ≤ c) (hcA : c ≤ A) (hd : d ≤ A) :
      c * L ^ d / M ≤ S := by
    apply div_le_div_of_nonneg_right _ hM.le
    refine (mono_log_price hL hc hcA hd).trans (le_mul_of_one_le_right ?_ hFactor)
    exact mul_nonneg hA.le (Real.rpow_nonneg hL₀.le _)
  have hCA : C ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hb, ha, hdeg]
  have hRA : R ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hb, ha, hdeg]
  have hbA : b ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, ha, hdeg]
  have hCA' : C + a ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hb, hdeg]
  have hRWA : R * W ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hE, hb, ha, hdeg]
  have hRdeg : b + (C + a) ≤ A := by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hdeg]
  have hcut (z : Level) : cutCost D 8 * (varianceMap D z : ℝ) ≤
      R * L ^ b * (cdf D z + Δ) := cutBound D K trial hD dom z
  have cut (z : Level) : cutCost D 8 * (varianceMap D z : ℝ) ≤
      A * L ^ A * (cdf D z + Δ) :=
    (hcut z).trans (mul_le_mul_of_nonneg_right (mono_log_price hL hR.le hRA hbA)
      (add_nonneg (Paper.parisiCDF_nonneg D.profile.val z) hΔ))
  obtain ⟨hband₀, htail₀, _⟩ := momentBounds D K trial hD dom hModel criterion .overlap
  have hband (k : ℕ) : (∫ z in cdfBand D k, cube D z ∂freeMeasure D) ≤
      B * (1 + Δ / bandValue D.s k) :=
    (hband₀ k).trans_eq (by dsimp only [B, L, M, Δ]; ring)
  have htail (t : ℝ) (ht : 0 < t) :
      (∫ z in {z : Level | t ≤ cdf D z}, cube D z ∂freeMeasure D) ≤ B * (1 + Δ / t) :=
    (htail₀ t ht).trans_eq (by dsimp only [B, L, M, Δ]; ring)
  have upper : (∫ z in {z : Level | v ≤ cdf D z}, cube D z ∂freeMeasure D) ≤ S := calc
    _ ≤ B * (1 + Δ/v) := htail v hv
    _ = (C * L ^ C) * (1 + Δ/v) / M := by dsimp only [B]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mono_log_price hL hC.le hCA hCA)
        (zero_le_one.trans hFactor)) hM.le
  let low := ∫ z, (cdf D z + Δ) * cube D z ∂freeMeasure D
  have hLowI := thirdWeightedMoment_integrable D hρ Δ hΔ
  have hLow : low ≤ W * L ^ (C + a) / M := calc
    _ ≤ 4 * B * (1 + Δ ^ 2 / D.s) :=
      taylor_weighted_cube_of_tail (cube_continuous D hρ).measurable
        (integrable_overlapMoment D hρ 3) (cube_nonneg D) hB hΔ htail
    _ ≤ 4 * B * ((1+a)*L^a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hLe := Real.one_le_rpow hL ha.le
      calc
        _ ≤ 1 + a * L ^ a := add_le_add le_rfl hSize
        _ ≤ _ := by linarith only [hLe]
    _ = _ := by rw [Real.rpow_add hL₀]; dsimp only [B, W]; ring
  have low_paid : low ≤ S :=
    hLow.trans (hPrice W (C+a) hW.le (by
      dsimp only [A]; linarith only [hC, hR, hRW, hE, hb, ha, hdeg]) hCA')
  have hCut₀ : 0 ≤ cutCost D 8 := by
    have hspeed : 0 ≤ scalarSpeed D :=
      (by positivity : 0 ≤ D.β ^ 2 / 2).trans (scalarColumnSpeed_mem_Icc D dom.2.1).1
    unfold cutCost
    positivity
  have hT : 0 ≤ R * L ^ b := by positivity
  obtain ⟨hCutI,hCutLow⟩ :=
    integrated_cut_price D hρ hΔ (measured_clock D K trial dom) hcut hCut₀
  have cut_low_paid :
      (∫ z, (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z ∂freeMeasure D) ≤ S := calc
    _ ≤ (R * L ^ b) * low := hCutLow
    _ ≤ (R * L ^ b) * (W * L ^ (C+a) / M) := mul_le_mul_of_nonneg_left hLow hT
    _ = (R*W) * L ^ (b+(C+a)) / M := by rw [Real.rpow_add hL₀ b (C+a)]; ring
    _ ≤ _ := hPrice (R*W) (b+(C+a)) hRW hRWA hRdeg
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hPB : P ≤ S := calc
    _ = E * L ^ (C + (a+1)*(3/2 : ℝ)) / M := by
      dsimp only [P, E, B]
      rw [Real.mul_rpow hF.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le,
        Real.rpow_add hL₀]
      ring
    _ ≤ _ := hPrice E (C + (a+1)*(3/2 : ℝ)) hE.le
      (by dsimp only [A]; linarith only [hC, hR, hW, hRW, hb, ha, hdeg])
      (by dsimp only [A]; linarith only [hC, hR, hW, hRW, hE, hb, ha])
  obtain ⟨hFirst,hSecond⟩ := fractional_creation_moments D hρ hΔN hB ha hSize hband
  obtain ⟨hTwo,hThree⟩ := independent_creation_products D hρ hΔN hB ha hSize hband
  refine ⟨hρ, hΔN, hv, cut, upper, ⟨hLowI, low_paid⟩, ⟨hCutI, cut_low_paid⟩,
    hFirst.trans (Real.rpow_le_rpow hP hPB (by norm_num)),
    hSecond.trans (Real.rpow_le_rpow hP hPB (by norm_num)), ?_, ?_⟩
  · exact hTwo.trans hPB
  · exact hThree.trans hPB

end SKUpper.Route.MarkedHeat.ThirdNative
