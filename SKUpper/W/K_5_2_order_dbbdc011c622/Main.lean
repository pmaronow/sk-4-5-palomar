module
public import SKUpper.Native.Interpolation
public import SKUpper.Native.RowDictionary
public import SKUpper.Native.PhysicalDictionary
public import SKUpper.Statements.II.SpinMomentsBrackets

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper
open scoped Topology BigOperators MatrixOrder
namespace SKUpper

private def rationalLevel (r : ℚ) : Level :=
  Set.projIcc 0 1 zero_le_one (r : ℝ)

private theorem rationalLevel_dense : DenseRange rationalLevel := by
  exact (Set.projIcc_surjective (a := (0 : ℝ)) (b := 1) zero_le_one).denseRange.comp
    Rat.denseRange_cast continuous_projIcc

private theorem rationalLevel_mono : Monotone rationalLevel := by
  intro a b hab
  exact Set.monotone_projIcc zero_le_one (by exact_mod_cast hab)

private theorem trace_square_le_of_psd_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hBA : (B - A).PosSemidef) :
    Matrix.trace (A * A) ≤ Matrix.trace (B * B) := by
  have h₁ := QuantitativePaper.matrix_trace_mul_nonneg A (B - A) hA hBA
  have h₂ := QuantitativePaper.matrix_trace_mul_nonneg (B - A) B hBA hB
  rw [Matrix.mul_sub, Matrix.trace_sub] at h₁
  rw [Matrix.sub_mul, Matrix.trace_sub] at h₂
  linarith

private theorem spinHessian_path_continuous (hcont : HessianFieldTimeStatement)
    (D : Trial) (z : Sample D) :
    Continuous (fun q : Level => spinHessian D q z.1) := by
  have h := hcont D
  let path : Level → Paper.Overlap × VectorParameter D.N := fun q =>
    (q, (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q : ℝ).toNNReal z.1))
  have hp : Continuous path := by
    apply continuous_id.prodMk
    exact continuous_const.prodMk <| (continuous_vectorMeasureState D.profile.val D.β
      (oldTime D) (oldTimeBound D) z.1).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)
  have hh : Continuous (fun q : Level =>
      vectorMeasureHessian D.profile.val D.β (oldTime D) q z.1.1
        (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
          (q : ℝ).toNNReal z.1)) := by
    change Continuous (fun q : Level =>
      vectorMeasureHessian D.profile.val D.β (oldTime D) (path q).1
        (path q).2.1 (path q).2.2)
    exact h.comp hp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (EuclideanSpace.proj i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Field D.N) (EuclideanSpace.single j 1)).continuous.comp hh)

private theorem covariance_trace_square_le {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (sample : VectorDisorderBrownianSample n)
    (hC : (vectorMeasureSpinCovariance μ β t a ht q sample).PosSemidef) :
    Matrix.trace (vectorMeasureSpinCovariance μ β t a ht q sample *
      vectorMeasureSpinCovariance μ β t a ht q sample) ≤ (n : ℝ)^2 := by
  have hsq := FourPapersCommon.positive_matrix_trace_square_le
    (vectorMeasureSpinCovariance μ β t a ht q sample) hC
  have htr : Matrix.trace (vectorMeasureSpinCovariance μ β t a ht q sample) ≤ (n : ℝ) := by
    rw [vectorMeasureSpinCovariance_trace]
    nlinarith [sq_nonneg ‖vectorMeasureSpinMean μ β t ht q sample‖]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have htr0 := hC.trace_nonneg
  nlinarith

public theorem W.K_5_2_order_dbbdc011c622.main :
    ContactNativeStatement → HessianFieldTimeStatement → SpinCovarianceProcessStatement →
      SpinCovarianceFixedLevelStatement → SpinMomentsBracketsMatrixOrderStatement := by
  intro hcontact hessianCont covarianceProcess covarianceFixed D hN hρ
  have ht : oldTime D ∈ Ico (0 : ℝ) 1 := by
    constructor
    · unfold oldTime
      linarith [D.timeRange.2]
    · unfold oldTime
      linarith [hρ]
  have hcontactD := hcontact D.positiveSize D.β D.positiveBeta D.s D.floorRange
    (oldTime D) ht D.profile.val D.profile.property
  have hmeanCont : ∀ z : Sample D, Continuous (fun q : Level => spinMean D q z.1) := by
    intro z
    have hm := continuous_vectorMeasureSpinMean_path D.profile.val D.β
      (oldTime D) (oldTimeBound D) z.1
    simpa only [spinMean] using hm
  have hHcont : ∀ z : Sample D, Continuous (fun q : Level => spinHessian D q z.1) := by
    intro z
    exact spinHessian_path_continuous hessianCont D z
  have hzero : ∀ z : Sample D, spinMean D 0 z.1 = 0 := by
    intro z
    exact hcontactD.initial_zero z.1
  have hdenseOrder : ∀ᵐ z ∂physicalLaw D, ∀ r : ℚ,
      (spinCovariance D (rationalLevel r) z.1).PosSemidef ∧
      (spinHessian D (rationalLevel r) z.1 - cdf D (rationalLevel r) •
        spinCovariance D (rationalLevel r) z.1).PosSemidef ∧
      (spinCovariance D (rationalLevel r) z.1 - spinHessian D (rationalLevel r) z.1).PosSemidef ∧
      Matrix.trace (spinCovariance D (rationalLevel r) z.1 *
        spinCovariance D (rationalLevel r) z.1) ≤ (D.N : ℝ)^2 := by
    apply ae_all_iff.mpr
    intro r
    filter_upwards [hcontactD.covariance_order (rationalLevel r),
      covarianceFixed D hρ (rationalLevel r)] with z ho he
    have hnativeSq := covariance_trace_square_le D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) (rationalLevel r) z.1 ho.1
    rw [he]
    exact ⟨ho.1, ho.2.1, ho.2.2, hnativeSq⟩
  have hmatrixOrder : ∀ᵐ z ∂physicalLaw D, ∀ q : Level,
      (spinCovariance D q z.1).PosSemidef ∧
      (spinHessian D q z.1 - cdf D q • spinCovariance D q z.1).PosSemidef ∧
      (spinCovariance D q z.1 - spinHessian D q z.1).PosSemidef ∧
      Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1) ≤ (D.N : ℝ)^2 := by
    filter_upwards [hdenseOrder] with z hz
    have hC : Continuous (fun q : Level => spinCovariance D q z.1) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact (covarianceProcess D hρ i j).2 z
    have hH := hHcont z
    have hCposClosed : IsClosed {q : Level | (spinCovariance D q z.1).PosSemidef} :=
      Matrix.posSemidef_is_closed.preimage hC
    have hCminusH : Continuous (fun q : Level =>
        spinCovariance D q z.1 - spinHessian D q z.1) := hC.sub hH
    have hCminusHClosed : IsClosed {q : Level |
        (spinCovariance D q z.1 - spinHessian D q z.1).PosSemidef} :=
      Matrix.posSemidef_is_closed.preimage hCminusH
    have hCsqCont : Continuous (fun q : Level => Matrix.trace
        (spinCovariance D q z.1 * spinCovariance D q z.1)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      apply continuous_finsetSum
      intro i hi
      apply continuous_finsetSum
      intro j hj
      exact (hC.matrix_elem i j).mul (hC.matrix_elem j i)
    have hCsqClosed : IsClosed {q : Level | Matrix.trace
        (spinCovariance D q z.1 * spinCovariance D q z.1) ≤ (D.N : ℝ)^2} :=
      isClosed_le hCsqCont continuous_const
    have hfirst (q : Level) : (spinCovariance D q z.1).PosSemidef :=
      rationalLevel_dense.induction_on q hCposClosed (fun r => (hz r).1)
    have hthird (q : Level) :
        (spinCovariance D q z.1 - spinHessian D q z.1).PosSemidef :=
      rationalLevel_dense.induction_on q hCminusHClosed (fun r => (hz r).2.2.1)
    have hCsq (q : Level) : Matrix.trace
        (spinCovariance D q z.1 * spinCovariance D q z.1) ≤ (D.N : ℝ)^2 :=
      rationalLevel_dense.induction_on q hCsqClosed (fun r => (hz r).2.2.2)
    have hmiddle (q : Level) :
        (spinHessian D q z.1 - cdf D q • spinCovariance D q z.1).PosSemidef := by
      by_cases hq : q = 1
      · subst q
        have hq1 : rationalLevel 1 = (1 : Level) := by
          apply Subtype.ext
          simp [rationalLevel]
        exact hq1 ▸ (hz 1).2.1
      · have hq1 : q < (1 : Level) := lt_of_le_of_ne q.property.2 hq
        obtain ⟨u, huanti, humem, hlim⟩ :=
          rationalLevel_dense.exists_seq_strictAnti_tendsto_of_lt rationalLevel_mono hq1
        let v : ℕ → Level := fun n => rationalLevel (u n)
        have hvlim : Tendsto v atTop (𝓝 q) := by
          simpa only [v, Function.comp_def] using hlim
        have hvright : ∀ n, q ≤ v n := fun n => (humem n).1.le
        have hvwithin : Tendsto v atTop (𝓝[Set.Ici q] q) := by
          apply tendsto_nhdsWithin_iff.mpr
          exact ⟨hvlim, Filter.Eventually.of_forall hvright⟩
        have hcdfReal := FourPapersCommon.parisiCDF_right_continuous D.profile.val (q : ℝ)
        have hcoe : ContinuousWithinAt (fun x : Level => (x : ℝ)) (Set.Ici q) q :=
          continuous_subtype_val.continuousWithinAt
        have hmaps : Set.MapsTo (fun x : Level => (x : ℝ)) (Set.Ici q) (Set.Ici (q : ℝ)) :=
          fun x hx => hx
        have hcdf : ContinuousWithinAt (fun x : Level => cdf D x) (Set.Ici q) q := by
          exact hcdfReal.comp hcoe hmaps
        have hMcont : ContinuousWithinAt (fun x : Level =>
            spinHessian D x z.1 - cdf D x • spinCovariance D x z.1)
            (Set.Ici q) q :=
          hH.continuousWithinAt.sub
            (hcdf.smul hC.continuousWithinAt)
        have hMlim : Tendsto (fun n =>
            spinHessian D (v n) z.1 - cdf D (v n) • spinCovariance D (v n) z.1)
            atTop (𝓝 (spinHessian D q z.1 - cdf D q • spinCovariance D q z.1)) :=
          hMcont.tendsto.comp hvwithin
        have hMmem : ∀ᶠ n in atTop,
            (spinHessian D (v n) z.1 - cdf D (v n) • spinCovariance D (v n) z.1).PosSemidef := by
          filter_upwards with n
          exact (hz (u n)).2.1
        exact Matrix.posSemidef_is_closed.mem_of_tendsto hMlim hMmem
    exact fun q => ⟨hfirst q, hmiddle q, hthird q, hCsq q⟩
  have htrace : ∀ᵐ z ∂physicalLaw D, ∀ q : Level,
      fieldSpeed D.β D.ρ / (D.N : ℝ) *
        (spinHessian D q z.1 * spinHessian D q z.1).trace ≤
          clockMass D.N D.β D.ρ := by
    filter_upwards [hmatrixOrder] with z hz q
    have hHpsd : (spinHessian D q z.1).PosSemidef := by
      simpa only [spinHessian] using vectorMeasureHessianMatrix_posSemidef
        D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
    have hsq := trace_square_le_of_psd_sub (spinHessian D q z.1)
      (spinCovariance D q z.1) hHpsd (hz q).1 (hz q).2.2.1
    have hCsq : (spinHessian D q z.1 * spinHessian D q z.1).trace ≤ (D.N : ℝ)^2 :=
      hsq.trans (hz q).2.2.2
    have hNpos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast D.positiveSize
    have hN0 : (D.N : ℝ) ≠ 0 := hNpos.ne'
    have hscale : 0 < fieldSpeed D.β D.ρ / (D.N : ℝ) := by
      unfold fieldSpeed
      exact div_pos (mul_pos (pow_pos D.positiveBeta 2) hρ) hNpos
    have hmass : fieldSpeed D.β D.ρ / (D.N : ℝ) * (D.N : ℝ)^2 =
        clockMass D.N D.β D.ρ := by
      unfold clockMass
      rw [div_mul_eq_mul_div, div_eq_iff hN0]
      ring
    rw [← hmass]
    exact mul_le_mul_of_nonneg_left hCsq hscale.le
  have hfinal : ∀ᵐ z ∂physicalLaw D, ∀ q : Level,
      (spinCovariance D q z.1).PosSemidef ∧
      (spinHessian D q z.1 - cdf D q • spinCovariance D q z.1).PosSemidef ∧
      (spinCovariance D q z.1 - spinHessian D q z.1).PosSemidef ∧
      fieldSpeed D.β D.ρ / (D.N : ℝ) *
        (spinHessian D q z.1 * spinHessian D q z.1).trace ≤ clockMass D.N D.β D.ρ := by
    filter_upwards [hmatrixOrder, htrace] with z ho ht q
    exact ⟨(ho q).1, (ho q).2.1, (ho q).2.2.1, ht q⟩
  exact ⟨hmeanCont, hHcont, hzero, hfinal⟩

end SKUpper
