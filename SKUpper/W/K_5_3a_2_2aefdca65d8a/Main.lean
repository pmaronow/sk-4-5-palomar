module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Native.Moments
public import SKUpper.Native.PhysicalDictionary
public import SKUpper.Statements.II.WeightedPlantedVarianceParts
public import QuantitativePaper.VectorScoreVarianceSignedL2
public import FourPapersCommon.BoundedVarianceConvergence

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace SKUpper

set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 128

public theorem weightedPlantedVarianceContinuumWeightedEnergy_of_deps :
    SpinMomentsBracketsStatement → SupportTraceStatement → PlantedLimitNativeStatement →
      ScoreUnitsStatement → WeightedPlantedVarianceContinuumWeightedEnergyStatement := by
  intro hSpin hSupport hNative hUnits D hD f hf hLp
  have hDorig := hD
  rcases hD with ⟨hN, hβgt, hρ, _⟩
  let μ : Paper.ParisiMeasure := D.profile.val
  let ν : Measure Level := freeMeasure D
  let t : ℝ := oldTime D
  let ht : t ≤ 1 := oldTimeBound D
  let J : Measure (Sample D) := physicalLaw D
  let scoreKernel : Level → Sample D → ℝ := fun q z => spinScore D q z
  let nativeScore : (Level → ℝ) → Sample D → ℝ := fun g z =>
    QuantitativePaper.vectorMeasureWeightedOverlapScore (n := D.N) μ D.s D.β t ht g z
  let energyWeight : Level → ℝ := fun q => meanHessianSquare D q / cdf D q

  have hNpos : 0 < D.N := by omega
  have hNreal : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast hNpos
  have hβ : D.β ≠ 0 := ne_of_gt D.positiveBeta
  have htlt : t < 1 := by dsimp [t, oldTime]; linarith
  have ha : D.s ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨D.floorRange.1, D.floorRange.2.trans (by norm_num)⟩
  have hμfloor : μ ∈ QuantitativePaper.scalarFloor D.s := D.profile.property
  have hνprob : IsFiniteMeasure ν := by
    dsimp [ν, freeMeasure]
    infer_instance
  have hJprob : IsProbabilityMeasure J := by
    dsimp [J, physicalLaw, t, ht, μ]
    exact QuantitativePaper.vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsProbabilityMeasure J := hJprob
  have hsIcc : D.s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩

  have hmeanHcont : Continuous (meanHessianSquare D) :=
    (hSpin.2.2.1 D hN hρ).1
  have hmeanCont : Continuous (fun q : Level => expectedSelfOverlap D q) := by
    rcases (hSpin.2.2.1 D hN hρ) with ⟨_, _, _, hex⟩
    rcases hex with ⟨g, hg, hgeq, _⟩
    have heq : (fun q : Level => expectedSelfOverlap D q) = (fun q : Level => g q) := by
      funext q
      exact (hgeq q).symm
    rw [heq]
    exact hg.continuous.comp continuous_subtype_val
  have hcdfMeas : Measurable (fun q : Level => cdf D q) := by
    dsimp [cdf, μ]
    exact (Paper.parisiCDF_monotone μ).measurable.comp measurable_subtype_coe
  have hweightMeas : Measurable energyWeight := by
    exact hmeanHcont.measurable.div hcdfMeas
  have hmassPos : 0 < clockMass D.N D.β D.ρ := by
    rw [clockMass, fieldSpeed]
    positivity
  have hfloorCDF : ∀ q : Level, D.s ≤ cdf D q := by
    intro q
    exact QuantitativePaper.parisiCDF_floor_at_overlap μ D.s hμfloor q
  have hscoreBound (q : Level) (z : Sample D) : |scoreKernel q z| ≤ 3 / 2 := by
    dsimp [scoreKernel, spinScore]
    exact QuantitativePaper.vectorMeasureOverlapScore_bound μ D.β t ht q z

  have hHessianEnergyEq (q : Level) :
      meanHessianSquare D q =
        (∫ x : QuantitativePaper.VectorDisorderBrownianSample D.N,
          QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x ∂
            QuantitativePaper.vectorMeasureDisorderTilt μ D.β t D.s) / (D.N : ℝ)^2 := by
    have hFmeas : Measurable (fun x : QuantitativePaper.VectorDisorderBrownianSample D.N =>
        QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x) :=
      QuantitativePaper.measurable_vectorMeasureHessianEnergy μ D.β t ht q
    have hmap := QuantitativePaper.integral_vectorMeasureSpinPathLaw_sample
      (n := D.N) μ D.β t D.s ht
      (fun x => QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x) hFmeas
    have hpoint (z : Sample D) :
        (spinHessian D q z.1 * spinHessian D q z.1).trace =
          QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q z.1 := by
      simpa [spinHessian, QuantitativePaper.vectorMeasureHessianEnergy] using
        hNative.2 μ D.β t ht q z.1
    unfold meanHessianSquare
    congr 1
    calc
      (∫ z : Sample D, (spinHessian D q z.1 * spinHessian D q z.1).trace ∂J) =
          ∫ z : Sample D,
            QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q z.1 ∂J := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hpoint
      _ = ∫ x : QuantitativePaper.VectorDisorderBrownianSample D.N,
            QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x ∂
              QuantitativePaper.vectorMeasureDisorderTilt μ D.β t D.s := by
                simpa [J, physicalLaw, t, μ] using hmap

  have hmeanHSnonneg (q : Level) : 0 ≤ meanHessianSquare D q := by
    rw [hHessianEnergyEq q]
    apply div_nonneg
    · exact integral_nonneg fun x =>
        (QuantitativePaper.vectorMeasureHessianEnergy_nonneg_le μ D.β t ht q x).1
    · positivity
  have hweightBound : ∀ᵐ q ∂ν,
      0 ≤ energyWeight q ∧ energyWeight q ≤ 4 / (clockMass D.N D.β D.ρ * D.s) := by
    filter_upwards [ν.support_mem_ae] with q hq
    rcases hSupport D hDorig q hq with ⟨_, _, _, hHS, _, _⟩
    have hden : 0 < cdf D q := (D.floorRange.1.trans_le (hfloorCDF q))
    constructor
    · exact div_nonneg (hmeanHSnonneg q) hden.le
    · have hratio := div_le_div₀ (by positivity)
        hHS (D.floorRange.1) (hfloorCDF q)
      have heq : (4 / clockMass D.N D.β D.ρ) / D.s =
          4 / (clockMass D.N D.β D.ρ * D.s) := by
        field_simp [ne_of_gt hmassPos, ne_of_gt D.floorRange.1]
      change meanHessianSquare D q / cdf D q ≤ _
      exact hratio.trans_eq heq

  have hweightInt : Integrable energyWeight ν := by
    apply (integrable_const (4 / (clockMass D.N D.β D.ρ * D.s))).mono'
      hweightMeas.aestronglyMeasurable
    filter_upwards [hweightBound] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact hq.2

  have henergyRhsEq (g : Level → ℝ) :
      QuantitativePaper.vectorMeasureScoreEnergyBudget (n := D.N) μ D.s D.β t ht g /
          (D.N : ℝ)^2 =
        ∫ q, g q ^ 2 * energyWeight q ∂ν := by
    have hn2 : (D.N : ℝ)^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hNreal)
    have hdenq (q : Level) : cdf D q ≠ 0 := ne_of_gt (D.floorRange.1.trans_le (hfloorCDF q))
    calc
      QuantitativePaper.vectorMeasureScoreEnergyBudget (n := D.N) μ D.s D.β t ht g /
          (D.N : ℝ)^2 =
        ∫ q, ((D.N : ℝ)^2)⁻¹ *
          (g q ^ 2 *
            ((∫ x : QuantitativePaper.VectorDisorderBrownianSample D.N,
              QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x ∂
                QuantitativePaper.vectorMeasureDisorderTilt μ D.β t D.s) / cdf D q)) ∂ν := by
          unfold QuantitativePaper.vectorMeasureScoreEnergyBudget
          rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
          simp [ν, freeMeasure, μ, cdf]
      _ = ∫ q, g q ^ 2 * energyWeight q ∂ν := by
          have hpoint (q : Level) :
              ((D.N : ℝ)^2)⁻¹ *
                (g q ^ 2 *
                  ((∫ x : QuantitativePaper.VectorDisorderBrownianSample D.N,
                    QuantitativePaper.vectorMeasureHessianEnergy μ D.β t ht q x ∂
                      QuantitativePaper.vectorMeasureDisorderTilt μ D.β t D.s) / cdf D q)) =
                g q ^ 2 * energyWeight q := by
            dsimp [energyWeight, cdf, μ]
            rw [hHessianEnergyEq q]
            field_simp [hn2, hdenq q]
            ring
          simpa [ν, freeMeasure, μ] using
            (integral_congr_ae (Filter.Eventually.of_forall hpoint))

  have hNativeVariance : ∀ g : Level → ℝ, Measurable g → MemLp g 2 ν →
      variance (nativeScore g) J ≤ ∫ q, g q ^ 2 * energyWeight q ∂ν := by
    intro g hg hLg
    let trunc : ℕ → Level → ℝ := fun k q => if |g q| ≤ (k : ℝ) then g q else 0
    have htrMeas (k : ℕ) : Measurable (trunc k) := by
      apply Measurable.ite
      · exact measurableSet_le hg.abs measurable_const
      · exact hg
      · exact measurable_const
    have htrBound (k : ℕ) (q : Level) : |trunc k q| ≤ (k : ℝ) := by
      dsimp [trunc]
      split_ifs with hk
      · exact hk
      · simp
    have htrDom (k : ℕ) (q : Level) : |trunc k q| ≤ |g q| := by
      dsimp [trunc]
      split_ifs <;> simp
    have htrLim (q : Level) : Tendsto (fun k : ℕ => trunc k q) atTop (𝓝 (g q)) := by
      have he : ∀ᶠ k : ℕ in atTop, |g q| ≤ (k : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (|g q|)
      apply tendsto_const_nhds.congr'
      exact he.mono fun k hk => by simp [trunc, hk]

    have hTruncEstimate (k : ℕ) :
        variance (nativeScore (trunc k)) J ≤
          ∫ q, trunc k q ^ 2 * energyWeight q ∂ν := by
      obtain ⟨gk, hgkcont, hgkbound, hgklim⟩ :=
        FourPapersCommon.exists_continuous_bounded_ae_approximation ν (trunc k)
          (htrMeas k) (k : ℝ) (Nat.cast_nonneg k) (htrBound k)
      have hvarlim := QuantitativeFollowup.tendsto_variance_weighted_score_of_bounded_kernel_ae
        (n := D.N) μ D.s D.β t ht hsIcc gk (trunc k)
        (fun j => (hgkcont j).measurable) (htrMeas k) (k : ℝ) (Nat.cast_nonneg k)
        hgkbound (htrBound k) hgklim
      have henergylim : Tendsto
          (fun j => ∫ q, gk j q ^ 2 * energyWeight q ∂ν) atTop
          (𝓝 (∫ q, trunc k q ^ 2 * energyWeight q ∂ν)) := by
        apply tendsto_integral_of_dominated_convergence (fun q => (k : ℝ)^2 * energyWeight q)
        · intro j
          exact (((hgkcont j).measurable.pow_const 2).mul hweightMeas).aestronglyMeasurable
        · have hdomInt := hweightInt.const_mul ((k : ℝ)^2)
          exact hdomInt
        · intro j
          filter_upwards [hweightBound] with q hq
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq.1)]
          have hsq : (gk j q)^2 ≤ (k : ℝ)^2 := by
            have hb := abs_le.mp (hgkbound j q)
            nlinarith [sq_nonneg (gk j q - (k : ℝ)),
              sq_nonneg (gk j q + (k : ℝ))]
          exact mul_le_mul hsq (le_of_eq rfl) hq.1 (sq_nonneg _)
        · filter_upwards [hgklim] with q hq
          exact (hq.pow 2).mul tendsto_const_nhds
      have hnativej (j : ℕ) :
          variance (nativeScore (gk j)) J ≤
            ∫ q, gk j q ^ 2 * energyWeight q ∂ν := by
        have hnative := hNative.1 hNpos μ D.s D.β t hβ htlt ha hμfloor
          (gk j) (hgkcont j) (k : ℝ) (Nat.cast_nonneg k) (hgkbound j)
        change variance (nativeScore (gk j)) J ≤ _
        have heq := henergyRhsEq (gk j)
        simpa [nativeScore, J, physicalLaw, t, ht, μ] using
          (hnative.trans_eq heq)
      exact le_of_tendsto_of_tendsto hvarlim henergylim
        (Filter.Eventually.of_forall hnativej)

    have htrSqDom (k : ℕ) : ∀ᵐ q ∂ν,
        ‖trunc k q ^ 2 * energyWeight q‖ ≤ |g q|^2 * (4 / (clockMass D.N D.β D.ρ * D.s)) := by
      filter_upwards [hweightBound] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hq.1]
      have hsq : (trunc k q)^2 ≤ |g q|^2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (htrDom k q) 2
      calc
        (trunc k q)^2 * energyWeight q ≤ |g q|^2 * energyWeight q :=
          mul_le_mul_of_nonneg_right hsq hq.1
        _ ≤ |g q|^2 * (4 / (clockMass D.N D.β D.ρ * D.s)) :=
          mul_le_mul_of_nonneg_left hq.2 (sq_nonneg _)
    have hlimVar : Tendsto (fun k : ℕ => variance (nativeScore (trunc k)) J) atTop
        (𝓝 (variance (nativeScore g) J)) := by
      let B : ℝ := (3 / 2) * ∫ q, |g q| ∂ν
      have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
      have hSmeas (k : ℕ) : Measurable (nativeScore (trunc k)) := by
        dsimp [nativeScore]
        exact QuantitativePaper.measurable_vectorMeasureWeightedOverlapScore
          μ D.s D.β t ht (trunc k) (htrMeas k)
      have hSmeasLimit : Measurable (nativeScore g) := by
        dsimp [nativeScore]
        exact QuantitativePaper.measurable_vectorMeasureWeightedOverlapScore μ D.s D.β t ht g hg
      have htrInt (k : ℕ) : Integrable (trunc k) ν := by
        apply (hLg.integrable one_le_two).norm.mono' (htrMeas k).aestronglyMeasurable
        exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using htrDom k q
      have hmono (k : ℕ) : ∫ q, |trunc k q| ∂ν ≤ ∫ q, |g q| ∂ν :=
        integral_mono (htrInt k).abs (hLg.integrable one_le_two).abs (htrDom k)
      have hSbound (k : ℕ) (z : Sample D) : ‖nativeScore (trunc k) z‖ ≤ B := by
        dsimp [nativeScore]
        exact (QuantitativePaper.vectorMeasureWeightedOverlapScore_integrable_kernel_bound
          μ D.s D.β t ht (trunc k) (htrInt k) z).trans
          (mul_le_mul_of_nonneg_left (hmono k) (by norm_num))
      have hSboundLimit (z : Sample D) : ‖nativeScore g z‖ ≤ B := by
        dsimp [nativeScore, B]
        exact QuantitativePaper.vectorMeasureWeightedOverlapScore_integrable_kernel_bound
          μ D.s D.β t ht g (hLg.integrable one_le_two) z
      have hpoint (z : Sample D) : Tendsto (fun k : ℕ => nativeScore (trunc k) z)
          atTop (𝓝 (nativeScore g z)) := by
        dsimp [nativeScore]
        unfold QuantitativePaper.vectorMeasureWeightedOverlapScore
        apply tendsto_integral_of_dominated_convergence (fun q => (3 / 2) * |g q|)
        · intro k
          exact ((htrMeas k).mul
            (QuantitativePaper.continuous_vectorMeasureOverlapScore_path μ D.β t ht z).measurable).aestronglyMeasurable
        · exact (hLg.integrable one_le_two).norm.const_mul (3 / 2)
        · intro k
          exact Filter.Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_mul]
            calc
              |trunc k q| * |QuantitativePaper.vectorMeasureOverlapScore μ D.β t ht q z| ≤
                  |g q| * (3 / 2) := mul_le_mul (htrDom k q) (hscoreBound q z)
                    (abs_nonneg _) (abs_nonneg _)
              _ = (3 / 2) * |g q| := by ring
        · exact Filter.Eventually.of_forall fun q => (htrLim q).mul tendsto_const_nhds
      exact FourPapersCommon.tendsto_variance_of_uniform_bound J
        (fun k => nativeScore (trunc k)) (nativeScore g)
        hSmeas hSmeasLimit B hBnonneg hSbound hSboundLimit
        (Filter.Eventually.of_forall hpoint)
    have hlimEnergy : Tendsto
        (fun k : ℕ => ∫ q, trunc k q ^ 2 * energyWeight q ∂ν) atTop
        (𝓝 (∫ q, g q ^ 2 * energyWeight q ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence
        (fun q => |g q|^2 * (4 / (clockMass D.N D.β D.ρ * D.s)))
      · intro k
        exact ((htrMeas k).pow_const 2 |>.mul hweightMeas).aestronglyMeasurable
      · have hdomInt := hLg.integrable_sq.const_mul (4 / (clockMass D.N D.β D.ρ * D.s))
        convert hdomInt using 1
        ext q
        simp [pow_two, mul_comm]
      · intro k
        exact htrSqDom k
      · exact Filter.Eventually.of_forall fun q => (htrLim q).pow 2 |>.mul tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlimVar hlimEnergy
      (Filter.Eventually.of_forall hTruncEstimate)

  have hfi : Integrable f ν := hLp.integrable one_le_two
  have hmeanBoundAE : ∀ᵐ q ∂ν, |expectedSelfOverlap D q| ≤ 4 := by
    filter_upwards [ν.support_mem_ae] with q hq
    rcases hSupport D hDorig q hq with ⟨_, hnonneg, hupper, _, _, _⟩
    rw [abs_le]
    constructor
    · linarith
    · calc
        expectedSelfOverlap D q ≤ 4 * (q : ℝ) := hupper
        _ ≤ 4 := by nlinarith [q.property.2]
  have hmeanProdInt : Integrable (fun q => f q * expectedSelfOverlap D q) ν := by
    apply (hfi.norm.const_mul 4).mono'
      (hf.mul hmeanCont.measurable).aestronglyMeasurable
    filter_upwards [hmeanBoundAE] with q hq
    change ‖f q * expectedSelfOverlap D q‖ ≤ 4 * ‖f q‖
    rw [norm_mul, Real.norm_eq_abs (expectedSelfOverlap D q), mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg (f q))

  let C : ℝ := ∫ q, f q * expectedSelfOverlap D q ∂ν
  have hScoreKernelMeas (z : Sample D) :
      Measurable (fun q : Level => scoreKernel q z) := by
    exact (QuantitativePaper.continuous_vectorMeasureOverlapScore_path μ D.β t ht z).measurable
  have hScoreQInt (z : Sample D) :
      Integrable (fun q => f q * scoreKernel q z) ν := by
    apply (hfi.norm.const_mul (3 / 2)).mono'
      (hf.mul (hScoreKernelMeas z)).aestronglyMeasurable
    filter_upwards with q
    change ‖f q * scoreKernel q z‖ ≤ (3 / 2) * ‖f q‖
    rw [norm_mul, Real.norm_eq_abs (scoreKernel q z), mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hscoreBound q z) (norm_nonneg (f q))
  have hSmeas : Measurable (nativeScore f) := by
    dsimp [nativeScore]
    exact QuantitativePaper.measurable_vectorMeasureWeightedOverlapScore μ D.s D.β t ht f hf
  have hScoreIntegralBound (z : Sample D) : ‖nativeScore f z‖ ≤
      (3 / 2) * ∫ q, |f q| ∂ν :=
    QuantitativePaper.vectorMeasureWeightedOverlapScore_integrable_kernel_bound μ D.s D.β t ht f hfi z
  have hSmlp : MemLp (nativeScore f) 2 J :=
    MemLp.of_bound hSmeas.aestronglyMeasurable _ (.of_forall hScoreIntegralBound)

  have hExpr (z : Sample D) : weightedPlantedScore D f z = 2 * nativeScore f z - C := by
    unfold weightedPlantedScore
    have hfun : (fun q : Level => f q * (2 * spinScore D q z - expectedSelfOverlap D q)) =
        fun q => 2 * (f q * scoreKernel q z) - f q * expectedSelfOverlap D q := by
      funext q
      dsimp [scoreKernel]
      ring
    rw [hfun, integral_sub ((hScoreQInt z).const_mul 2) hmeanProdInt]
    simp only [integral_const_mul]
    rfl

  have hWPmeas : Measurable (weightedPlantedScore D f) := by
    rw [show weightedPlantedScore D f = _ from funext hExpr]
    exact (hSmeas.const_mul 2).sub measurable_const
  have hWPbound : ∀ z : Sample D,
      ‖weightedPlantedScore D f z‖ ≤ 2 * ((3 / 2) * ∫ q, |f q| ∂ν) + |C| := by
    intro z
    rw [hExpr z, Real.norm_eq_abs]
    calc
      |2 * nativeScore f z - C| ≤ |2 * nativeScore f z| + |C| := abs_sub _ _
      _ ≤ 2 * ((3 / 2) * ∫ q, |f q| ∂ν) + |C| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hs := mul_le_mul_of_nonneg_left (hScoreIntegralBound z) (by norm_num : (0 : ℝ) ≤ 2)
        rw [Real.norm_eq_abs] at hs
        linarith
  have hWPmlp : MemLp (weightedPlantedScore D f) 2 J :=
    MemLp.of_bound hWPmeas.aestronglyMeasurable _ (.of_forall hWPbound)

  have hScoreProd : Integrable
      (fun x : Level × Sample D => f x.1 * scoreKernel x.1 x.2) (ν.prod J) := by
    exact QuantitativeFollowup.integrable_vectorMeasure_kernel_score_product
      (n := D.N) μ D.s D.β t D.s ht f hf hfi
  have hNativeMean :
      (∫ z, nativeScore f z ∂J) = ∫ q, f q * (expectedSelfOverlap D q / 2) ∂ν := by
    change (∫ z, ∫ q, f q * scoreKernel q z ∂ν ∂J) = _
    rw [← integral_integral_swap (μ := ν) (ν := J)
      (f := fun q z => f q * scoreKernel q z) hScoreProd]
    refine integral_congr_ae (.of_forall fun q => ?_)
    change (∫ z, f q * scoreKernel q z ∂J) = f q * (expectedSelfOverlap D q / 2)
    rw [integral_const_mul]
    change f q * (∫ z, spinScore D q z ∂physicalLaw D) = _
    rw [(hUnits D hρ q).1]
  have hHalfC : (∫ q, f q * (expectedSelfOverlap D q / 2) ∂ν) = C / 2 := by
    calc
      _ = (1 / 2 : ℝ) * C := by
        rw [show (fun q : Level => f q * (expectedSelfOverlap D q / 2)) =
          fun q => (1 / 2 : ℝ) * (f q * expectedSelfOverlap D q) by
            funext q; ring, integral_const_mul]
      _ = C / 2 := by ring
  have hMeanZero : (∫ z, weightedPlantedScore D f z ∂J) = 0 := by
    calc
      _ = ∫ z, (2 * nativeScore f z - C) ∂J := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => hExpr z
      _ = 2 * (∫ z, nativeScore f z ∂J) - C := by
        rw [integral_sub ((hSmlp.integrable one_le_two).const_mul 2) (integrable_const C),
          integral_const_mul]
        simp [J]
      _ = 0 := by rw [hNativeMean, hHalfC]; ring

  have hVarianceCompare :
      variance (weightedPlantedScore D f) J = 4 * variance (nativeScore f) J := by
    rw [show weightedPlantedScore D f = fun z => 2 * nativeScore f z - C by
      funext z; exact hExpr z]
    rw [variance_sub_const (hSmeas.const_mul 2).aestronglyMeasurable, variance_const_mul]
    norm_num

  have hVarEnergy := hNativeVariance f hf hLp
  have hFirst : variance (weightedPlantedScore D f) J ≤
      4 * (∫ q, (f q)^2 * (meanHessianSquare D q / cdf D q) ∂ν) := by
    rw [hVarianceCompare]
    exact mul_le_mul_of_nonneg_left hVarEnergy (by norm_num)
  have hSecond : variance (weightedPlantedScore D f) J ≤
      (16 / clockMass D.N D.β D.ρ) * ∫ q, (f q)^2 / cdf D q ∂ν := by
    rw [hVarianceCompare]
    have hpoint (q : Level) (hq : q ∈ freeSupport D) :
        (f q)^2 * energyWeight q ≤
          (4 / clockMass D.N D.β D.ρ) * ((f q)^2 / cdf D q) := by
      rcases hSupport D hDorig q hq with ⟨_, _, _, hHS, _, _⟩
      have hcdf : 0 < cdf D q := D.floorRange.1.trans_le (hfloorCDF q)
      have hHSratio : energyWeight q ≤ (4 / clockMass D.N D.β D.ρ) / cdf D q := by
        dsimp [energyWeight]
        exact div_le_div_of_nonneg_right hHS hcdf.le
      calc
        (f q)^2 * energyWeight q ≤ (f q)^2 *
            ((4 / clockMass D.N D.β D.ρ) / cdf D q) :=
              mul_le_mul_of_nonneg_left hHSratio (sq_nonneg (f q))
        _ = (4 / clockMass D.N D.β D.ρ) * ((f q)^2 / cdf D q) := by ring
    have hi₁ : Integrable (fun q => (f q)^2 * energyWeight q) ν := by
      apply (hLp.integrable_sq.const_mul (4 / (clockMass D.N D.β D.ρ * D.s))).mono'
        (((hf.pow_const 2).mul hweightMeas).aestronglyMeasurable)
      filter_upwards [hweightBound] with q ⟨h0, hle⟩
      change ‖(f q)^2 * energyWeight q‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hle (sq_nonneg (f q))
    have hi₂ : Integrable (fun q : Level => (f q)^2 / cdf D q) ν := by
      apply (hLp.integrable_sq.div_const D.s).mono'
        (((hf.pow_const 2).div hcdfMeas).aestronglyMeasurable)
      filter_upwards with q
      have hq : 0 < cdf D q := D.floorRange.1.trans_le (hfloorCDF q)
      change ‖(f q)^2 / cdf D q‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hq.le)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) D.floorRange.1 (hfloorCDF q)
    have hsupp : ∀ᵐ q ∂ν, q ∈ freeSupport D := ν.support_mem_ae
    have hIntegral := integral_mono_ae hi₁ (hi₂.const_mul (4 / clockMass D.N D.β D.ρ))
      (hsupp.mono hpoint)
    have hscale : 4 * (4 / clockMass D.N D.β D.ρ) = 16 / clockMass D.N D.β D.ρ := by ring
    calc
      4 * variance (nativeScore f) J ≤ 4 *
          (∫ q, (f q)^2 * energyWeight q ∂ν) :=
            mul_le_mul_of_nonneg_left hVarEnergy (by norm_num)
      _ ≤ 4 * ((4 / clockMass D.N D.β D.ρ) *
          ∫ q, (f q)^2 / cdf D q ∂ν) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [← integral_const_mul]
            exact hIntegral
      _ = (16 / clockMass D.N D.β D.ρ) *
          ∫ q, (f q)^2 / cdf D q ∂ν := by rw [← mul_assoc, hscale]

  exact ⟨hWPmlp, hMeanZero, hFirst, hSecond⟩

end SKUpper
