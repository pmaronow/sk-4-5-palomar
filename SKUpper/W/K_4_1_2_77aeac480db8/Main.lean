module
public import SKUpper.Statements.I.HardTrialConstructionParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace SKUpper

private lemma square_add_budget (R ε x y : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hy : |y| ≤ ε) :
    (x + y) ^ 2 ≤ (1 + ε / R) * x ^ 2 + (1 + R / ε) * ε ^ 2 := by
  have htriangle : |x + y| ≤ |x| + ε := by
    calc
      |x + y| ≤ |x| + |y| := abs_add_le _ _
      _ ≤ |x| + ε := add_le_add_right hy |x|
  have hsq : (x + y) ^ 2 ≤ (|x| + ε) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (x + y)) (by positivity)).2 htriangle
    simpa only [sq_abs] using h
  have hYoung : 2 * ε * |x| ≤ (ε * x ^ 2 + R ^ 2 * ε) / R := by
    apply (le_div_iff₀ hR).2
    nlinarith [mul_nonneg hε.le (sq_nonneg (|x| - R)), sq_abs x]
  have hYoung' : 2 * ε * |x| ≤ (ε / R) * x ^ 2 + R * ε := by
    calc
      2 * ε * |x| ≤ (ε * x ^ 2 + R ^ 2 * ε) / R := hYoung
      _ = (ε / R) * x ^ 2 + R * ε := by field_simp [ne_of_gt hR]
  have hratio : (R / ε) * ε ^ 2 = R * ε := by
    field_simp [ne_of_gt hε]
  nlinarith [hsq, hYoung', hratio, sq_abs x]

theorem W.K_4_1_2_77aeac480db8.main :
    HardTrialCenterGeometryStatement → HardTrialConstantParentMomentStatement := by
  intro hGeometry D K μ hβ hWindow hAgainst hBudget
  let O : Trial := atProfile D μ
  have hStanding : Standing K D.N := hWindow.1
  have hOrdinary : Ordinary O := hAgainst.2.1
  have hGeo := hGeometry O K hβ hWindow hOrdinary
  have hIsCenter : IsCenter O.s (hardCenter O) := hGeo.1
  have hMeasCenter : Measurable (hardCenter O) := hIsCenter.1
  have hPoint := hGeo.2.2.2.1
  have hNge : (1 : ℝ) ≤ (D.N : ℝ) := by
    have : 2 ≤ (D.N : ℝ) := by exact_mod_cast hStanding.1
    linarith
  have hεpos : 0 < rampWeight D.N := by
    unfold rampWeight
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _
  have hεle : rampWeight D.N ≤ 1 := by
    unfold rampWeight
    apply Real.rpow_le_one_of_one_le_of_nonpos hNge
    norm_num
  have hwidth : 0 < endpointWidth D.N := by
    unfold endpointWidth
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr D.positiveSize) _
  have hρpos : 0 < D.ρ := by
    have hstart : 0 < hardStart D.N := by
      unfold hardStart
      dsimp [endpointWidth]
      positivity
    exact lt_of_lt_of_le hstart hWindow.2.2.1
  have hRpos : 0 < hardRadius D.N D.ρ := by
    unfold hardRadius bandScale hardStart
    dsimp [endpointWidth, rampWeight]
    positivity
  let R : ℝ := hardRadius D.N D.ρ
  let ε : ℝ := rampWeight D.N
  let A : ℝ := 1 + ε / R
  let B : ℝ := (1 + R / ε) * ε ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFloor : 0 < 1 - D.s := by linarith [D.floorRange.2]
  have hMass : (freeRanks D.s).real univ = 1 - D.s := by
    change (volume.restrict (Ioo (0 : ℝ) (1 - D.s)) univ).toReal = 1 - D.s
    rw [Measure.restrict_apply_univ, ← Measure.real,
      Real.volume_real_Ioo_of_le (by linarith [D.floorRange.2] : 0 ≤ 1 - D.s), sub_zero]
  have hMassLe : (freeRanks D.s).real univ ≤ 1 := by
    rw [hMass]
    linarith [D.floorRange.1]
  let : IsFiniteMeasure (freeRanks D.s) := by
    unfold freeRanks
    infer_instance
  have hDMeas : Measurable (canonicalFreeRank D) :=
    measurable_subtype_coe.comp (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have hErrMeas : Measurable (fun w => (canonicalFreeRank D w - hardCenter O w) ^ 2) :=
    (hDMeas.sub hMeasCenter).pow_const _
  have hErrBound : ∀ᵐ w ∂freeRanks D.s,
      (canonicalFreeRank D w - hardCenter O w) ^ 2 ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    have hc := hIsCenter.2.2 w hw
    have hq0 := (freeQuantile D w).property.1
    have hq1 := (freeQuantile D w).property.2
    change 0 ≤ canonicalFreeRank D w at hq0
    change canonicalFreeRank D w ≤ 1 at hq1
    rcases hc with ⟨hc0, hc1⟩
    have habs : |canonicalFreeRank D w - hardCenter O w| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · linarith
      · linarith
    have hsquare :=
      (sq_le_sq₀ (abs_nonneg (canonicalFreeRank D w - hardCenter O w))
        (by norm_num : 0 ≤ (1 : ℝ))).mpr habs
    simpa [sq_abs] using hsquare
  have hErrInt : Integrable
      (fun w => (canonicalFreeRank D w - hardCenter O w) ^ 2) (freeRanks D.s) := by
    exact (integrable_const (1 : ℝ)).mono' hErrMeas.aestronglyMeasurable
      (hErrBound.mono fun w hw =>
        (Real.norm_of_nonneg (sq_nonneg (canonicalFreeRank D w - hardCenter O w))).trans_le hw)
  have hDist :
      (∫ w, (canonicalFreeRank D w - hardCenter O w) ^ 2 ∂freeRanks D.s) ≤ R ^ 2 := by
    have hsum := hBudget.2.1
    have h := le_trans (le_add_of_nonneg_left hBudget.1) hsum
    change rankDistanceSq D.s (canonicalFreeRank D) (hardCenter O) ≤ R ^ 2 at h
    simpa [rankDistanceSq, R] using h
  have hLower0 (i : ℕ) (hp : constantParent O i) : 0 ≤ (blockBounds O i).1 := by
    change 0 ≤ essInf (fun w : ℝ => (freeQuantile O w : ℝ))
      (volume.restrict (blockInterior O.N O.s i))
    have hμne : volume.restrict (blockInterior O.N O.s i) ≠ 0 := by
      intro hz
      have hzero : volume (blockInterior O.N O.s i) = 0 := by
        have h := congrArg (fun m : Measure ℝ => m univ) hz
        simpa [Measure.restrict_apply_univ] using h
      have hpos : 0 < volume (blockInterior O.N O.s i) := by
        change 0 < volume (Ioo (blockLeft O.N i) (blockRight O i))
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.1)
      exact (ne_of_gt hpos) hzero
    haveI : NeZero (volume.restrict (blockInterior O.N O.s i)) := ⟨hμne⟩
    have hbdd : Filter.IsCoboundedUnder (· ≥ ·)
        (ae (volume.restrict (blockInterior O.N O.s i)))
        (fun w : ℝ => (freeQuantile O w : ℝ)) := by
      exact Filter.isCoboundedUnder_ge_of_le
        (ae (volume.restrict (blockInterior O.N O.s i)))
        (fun w => (freeQuantile O w).property.2)
    exact le_essInf_of_ae_le 0
      (ae_of_all _ (fun w => (freeQuantile O w).property.1)) hbdd
  have hLower1 (i : ℕ) (hp : constantParent O i) : (blockBounds O i).1 ≤ 1 := by
    let w : ℝ := (blockLeft O.N i + blockRight O i) / 2
    have hw : w ∈ blockInterior O.N O.s i := by
      change blockLeft O.N i < w ∧ w < blockRight O i
      dsimp [w]
      constructor <;> linarith [hp.1]
    have hg := hPoint i w hw
    have hq : canonicalFreeRank O w ≤ 1 := (freeQuantile O w).property.2
    exact le_trans hg.1 hq
  have hLower (i : ℕ) (hp : constantParent O i) :
      (blockBounds O i).1 ∈ Icc 0 1 := ⟨hLower0 i hp, hLower1 i hp⟩
  have hRatio (i : ℕ) (w : ℝ) (hw : w ∈ blockInterior O.N O.s i) :
      w / (1 - O.s) ∈ Icc 0 1 := by
    have hleft : 0 ≤ blockLeft O.N i := by
      dsimp [blockLeft]
      positivity
    have hleftw : 0 < w := lt_of_le_of_lt hleft hw.1
    have hright : w < 1 - O.s := by
      exact lt_of_lt_of_le hw.2 (min_le_left _ _)
    constructor
    · exact div_nonneg hleftw.le hFloor.le
    · rw [div_le_one₀ (by linarith [O.floorRange.2])]
      exact hright.le
  have hParentOffset (i : ℕ) (hp : constantParent O i) (w : ℝ)
      (hw : w ∈ blockInterior O.N O.s i) :
      |hardCenter O w - (blockBounds O i).1| ≤ ε := by
    have hb := (hPoint i w hw).2.2.1 hp
    have hbase : hardBase O w = (blockBounds O i).1 := hb
    have hcenter : hardCenter O w =
        (1 - ε) * (blockBounds O i).1 + ε * (w / (1 - O.s)) := by
      change (1 - rampWeight D.N) * hardBase O w +
          rampWeight D.N * w / (1 - D.s) =
        (1 - rampWeight D.N) * (blockBounds O i).1 +
          rampWeight D.N * (w / (1 - D.s))
      rw [hbase]
      ring
    have hdiff : |w / (1 - O.s) - (blockBounds O i).1| ≤ 1 := by
      have hr := hRatio i w hw
      have hl := hLower i hp
      apply abs_le.mpr
      constructor <;> linarith [hr.1, hr.2, hl.1, hl.2]
    rw [hcenter]
    have hfactor :
        (1 - ε) * (blockBounds O i).1 + ε * (w / (1 - O.s)) -
          (blockBounds O i).1 = ε * (w / (1 - O.s) - (blockBounds O i).1) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (le_of_lt hεpos)]
    calc
      ε * |w / (1 - O.s) - (blockBounds O i).1| ≤ ε * 1 :=
        mul_le_mul_of_nonneg_left hdiff (le_of_lt hεpos)
      _ = ε := mul_one _
  intro indices weight hWeights hWeightsSum
  let f : ℕ → ℝ → ℝ := fun i w =>
    (canonicalFreeRank D w - (blockBounds O i).1) ^ 2 * weight i w
  have hWeightLe (i : ℕ) (hi : i ∈ indices) :
      ∀ᵐ w ∂freeRanks D.s, weight i w ≤ 1 := by
    filter_upwards [hWeightsSum] with w hw
    have hs : weight i w ≤ ∑ j ∈ indices, weight j w :=
      Finset.single_le_sum (fun j hj => ((hWeights j hj).2.2 w).1) hi
    exact le_trans hs hw
  have hFInt (i : ℕ) (hi : i ∈ indices) : Integrable (f i) (freeRanks D.s) := by
    have hmeas : Measurable (f i) := by
      dsimp [f]
      exact ((hDMeas.sub measurable_const).pow_const _).mul (hWeights i hi).1
    have hbound : ∀ᵐ w ∂freeRanks D.s, ‖f i w‖ ≤ 1 := by
      change ∀ᵐ w ∂freeRanks D.s,
        ‖(canonicalFreeRank D w - (blockBounds O i).1) ^ 2 * weight i w‖ ≤ 1
      filter_upwards [hWeightLe i hi] with w hw
      have hsq : (canonicalFreeRank D w - (blockBounds O i).1) ^ 2 ≤ 1 := by
        have hq0 := (freeQuantile D w).property.1
        have hq1 := (freeQuantile D w).property.2
        change 0 ≤ canonicalFreeRank D w at hq0
        change canonicalFreeRank D w ≤ 1 at hq1
        have hl := hLower i (hWeights i hi).2.1
        have hd : |canonicalFreeRank D w - (blockBounds O i).1| ≤ 1 := by
          apply abs_le.mpr
          constructor <;> linarith [hq0, hq1, hl.1, hl.2]
        have hsquare :=
          (sq_le_sq₀ (abs_nonneg (canonicalFreeRank D w - (blockBounds O i).1))
            (by norm_num : 0 ≤ (1 : ℝ))).mpr hd
        simpa [sq_abs] using hsquare
      have hnonneg := ((hWeights i hi).2.2 w).1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg)]
      calc
        (canonicalFreeRank D w - (blockBounds O i).1) ^ 2 * weight i w ≤
            1 * weight i w := mul_le_mul_of_nonneg_right hsq hnonneg
        _ ≤ 1 := by simpa using hw
    exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable hbound
  have hFsumInt : Integrable (fun w => ∑ i ∈ indices, f i w) (freeRanks D.s) :=
    integrable_finsetSum indices (fun i hi => hFInt i hi)
  have hRhsInt : Integrable (fun w => A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B)
      (freeRanks D.s) := (hErrInt.const_mul A).add (integrable_const B)
  have hPointwise : ∀ᵐ w ∂freeRanks D.s,
      (∑ i ∈ indices, f i w) ≤ A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B := by
    filter_upwards [hWeightsSum] with w hsum
    have hqnonneg : 0 ≤ ∑ i ∈ indices, weight i w :=
      Finset.sum_nonneg fun i hi => ((hWeights i hi).2.2 w).1
    have hcoef : 0 ≤ A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B := by
      positivity
    calc
      (∑ i ∈ indices, f i w) ≤
          ∑ i ∈ indices,
            (A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B) * weight i w := by
        apply Finset.sum_le_sum
        intro i hi
        have hnonneg := ((hWeights i hi).2.2 w).1
        by_cases hz : weight i w = 0
        · simp [f, hz]
        · have hw : w ∈ blockInterior O.N O.s i := by
            by_contra hnot
            have hzero := ((hWeights i hi).2.2 w).2 hnot
            exact hz hzero
          have hoff := hParentOffset i (hWeights i hi).2.1 w hw
          have hdecomp : canonicalFreeRank D w - (blockBounds O i).1 =
              (canonicalFreeRank D w - hardCenter O w) +
                (hardCenter O w - (blockBounds O i).1) := by ring
          have hsqbound :
              (canonicalFreeRank D w - (blockBounds O i).1) ^ 2 ≤
                A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B := by
            rw [hdecomp]
            simpa [A, B, R, ε] using
              square_add_budget (hardRadius D.N D.ρ) (rampWeight D.N)
                (canonicalFreeRank D w - hardCenter O w)
                (hardCenter O w - (blockBounds O i).1) hRpos hεpos hoff
          dsimp [f]
          exact mul_le_mul_of_nonneg_right hsqbound hnonneg
      _ = (A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B) *
            (∑ i ∈ indices, weight i w) := by rw [Finset.mul_sum]
      _ ≤ A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B := by
        calc
          _ ≤ (A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B) * 1 :=
            mul_le_mul_of_nonneg_left hsum hcoef
          _ = _ := mul_one _
  have hsumIntegral := integral_finsetSum indices (fun i hi => hFInt i hi)
  have hAeq : A * R ^ 2 = R ^ 2 + ε * R := by
    dsimp [A]
    calc
      (1 + ε / R) * R ^ 2 = R ^ 2 + (ε / R) * R ^ 2 := by ring
      _ = R ^ 2 + ((ε / R) * R) * R := by congr 1; ring
      _ = R ^ 2 + ε * R := by rw [div_mul_cancel₀ ε hRpos.ne']
  have hBeq : B = ε ^ 2 + R * ε := by
    dsimp [B]
    calc
      (1 + R / ε) * ε ^ 2 = ε ^ 2 + (R / ε) * ε ^ 2 := by ring
      _ = ε ^ 2 + ((R / ε) * ε) * ε := by congr 1; ring
      _ = ε ^ 2 + R * ε := by rw [div_mul_cancel₀ R hεpos.ne']
  have hMoment :
      (∑ i ∈ indices, ∫ w, f i w ∂freeRanks D.s) ≤ (R + ε) ^ 2 := by
    calc
      (∑ i ∈ indices, ∫ w, f i w ∂freeRanks D.s) =
          ∫ w, ∑ i ∈ indices, f i w ∂freeRanks D.s := hsumIntegral.symm
      _ ≤ ∫ w, A * (canonicalFreeRank D w - hardCenter O w) ^ 2 + B ∂freeRanks D.s :=
        integral_mono_ae hFsumInt hRhsInt hPointwise
      _ = A * (∫ w, (canonicalFreeRank D w - hardCenter O w) ^ 2 ∂freeRanks D.s) +
          (1 - D.s) * B := by
        rw [integral_add (hErrInt.const_mul A) (integrable_const B), integral_const_mul,
          integral_const, smul_eq_mul, hMass]
      _ ≤ A * R ^ 2 + B := by
        have hfirst := mul_le_mul_of_nonneg_left hDist hA
        have hsecond := mul_le_mul_of_nonneg_right hMassLe hB
        nlinarith
      _ = (R + ε) ^ 2 := by rw [hAeq, hBeq]; ring
  simpa [f, R, ε] using hMoment

end SKUpper
