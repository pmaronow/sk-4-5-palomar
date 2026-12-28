module
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
import FourPapersCommon.WeakTimeLipschitz
import QuantitativeFollowup.ParisiContinuousTime
import QuantitativeFollowup.ScalarFutureDiagonal

noncomputable section

open Filter MeasureTheory Paper Set SKUpper
open scoped ContDiff

private theorem column_speed_pos (D : Trial) (hN : 2 ≤ D.N) : 0 < scalarSpeed D := by
  have hn : (2 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hβ := sq_pos_of_pos D.positiveBeta
  unfold scalarSpeed fieldSpeed incidentVariance oldTime
  rcases eq_or_lt_of_le D.timeRange.1 with hρ | hρ
  · rw [← hρ, mul_zero, zero_add, sub_zero]
    exact div_pos (mul_pos (mul_pos hβ zero_lt_one) (by linarith)) (by linarith)
  · exact add_pos_of_pos_of_nonneg (mul_pos hβ hρ)
      (div_nonneg (mul_nonneg (mul_nonneg hβ.le (sub_nonneg.mpr D.timeRange.2))
        (by linarith)) (by linarith))

private theorem transition_self (D : Trial) (hd : 0 < scalarSpeed D) (a : Level)
    (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) : scalarColumnTransition D a a f x = f x := by
  unfold scalarColumnTransition
  simp only [projIcc_val, dite_eq_left (le_refl (a : ℝ))]
  exact QuantitativeFollowup.scalarTransitionExpectation_self _
    (Real.sqrt_pos.2 hd).ne' _ a f hf x

private theorem transition_zero (D : Trial) (a b x : ℝ) :
    scalarColumnTransition D a b (fun _ => 0) x = 0 := by
  unfold scalarColumnTransition
  dsimp only
  split_ifs
  · simp [QuantitativeFollowup.scalarTransitionExpectation]
  · rfl

private theorem gradient_jet (β : ℝ) (μ : ParisiMeasure) (j : ℕ) (w x : ℝ) :
    iteratedDeriv j (fun y => parisiGradient β μ (w, y)) x =
      parisiSpatialField β μ (j + 1) (w, x) :=
  (bcfSpatialDerivative_apply _ (contDiff_bcfTranslate_parisiGradient β μ) j
    (projIcc (0 : ℝ) 1 (by norm_num) w, x)).symm

private theorem square_jet (β : ℝ) (μ : ParisiMeasure) (j : ℕ) (w x : ℝ) :
    iteratedDeriv j (fun y => parisiGradient β μ (w, y) ^ 2) x =
      parisiSquareSpatialField β μ j (w, x) := by
  simpa only [parisiSquareSpatialField, parisiGradient, parisiSlabExtend,
    BoundedContinuousFunction.mul_apply, pow_two] using
    (bcfSpatialDerivative_apply _ (contDiff_bcfTranslate_parisiGradientSquare β μ) j
      (projIcc (0 : ℝ) 1 (by norm_num) w, x)).symm

private theorem time_test_of_jets {u du : ℝ → ℝ → ℝ} (J : ℕ → ℝ × ℝ → ℝ)
    (hsmooth : ∀ w, ContDiff ℝ ∞ (u w))
    (hj : ∀ j w x, iteratedDeriv j (u w) x = J j (w, x))
    (hJC : ∀ j, Continuous (J j)) (hJB : ∀ j, ∃ B : ℝ, ∀ p, ‖J j p‖ ≤ B)
    (hm : Measurable (Function.uncurry du))
    (hc : ∀ w ∈ Icc (0 : ℝ) 1, Continuous (du w))
    (hB : ∃ B : ℝ, ∀ p, ‖Function.uncurry du p‖ ≤ B)
    (hac : ∀ x, AbsolutelyContinuousOnInterval (fun w => u w x) 0 1)
    (hd : ∀ x, ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t => u t x) (du w x) w) :
    ScalarColumnTimeTest u du 0 1 := by
  obtain ⟨M, hM⟩ := hB
  refine ⟨?_, hm, hc, ⟨M, (norm_nonneg _).trans (hM (0, 0)), fun w _ x => hM (w, x)⟩, ?_⟩
  · intro j
    obtain ⟨B, hb⟩ := hJB j
    refine ⟨B, (norm_nonneg _).trans (hb (0, 0)), fun w _ => ⟨(hsmooth w).of_le (by simp), ?_⟩,
      (hJC j).continuousOn.congr ?_⟩
    · intro x
      rw [hj]
      exact hb (w, x)
    · exact fun p _ => hj j p.1 p.2
  · intro a b ha hab hb x
    have hm' := hm.comp (measurable_id.prodMk (measurable_const (a := x)))
    refine ⟨(intervalIntegrable_const (c := M)).mono_fun' hm'.aestronglyMeasurable
      (.of_forall fun w => hM (w, x)), ?_⟩
    have hs : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le hab, uIcc_of_le zero_le_one] using Icc_subset_Icc ha hb
    calc
      u b x - u a x = ∫ w in a..b, deriv (fun t => u t x) w :=
        ((hac x).mono hs).integral_deriv_eq_sub.symm
      _ = ∫ w in a..b, du w x := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (hd x)] with w hw he
        exact (he ⟨ha.trans_lt hw.1, hw.2.trans_le hb⟩).deriv

private theorem parisi_time_tests (β : ℝ) (hβ : β ≠ 0) (μ : ParisiMeasure) :
    ScalarColumnTimeTest (fun w x => parisiGradient β μ (w, x))
      (fun w x => parisiTimeField β μ 1 (w, x)) 0 1 ∧
    ScalarColumnTimeTest (fun w x => parisiGradient β μ (w, x) ^ 2)
      (fun w x => 2 * parisiGradient β μ (w, x) * parisiTimeField β μ 1 (w, x)) 0 1 := by
  have hm := measurable_parisiTimeField β μ 1
  obtain ⟨M, hM⟩ := parisiTimeField_bounded β μ 1
  have hc (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
      Continuous (fun x => parisiTimeField β μ 1 (w, x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_parisiTimeField_spatial β μ 1 w x hw).continuousAt
  have hac (x : ℝ) : AbsolutelyContinuousOnInterval (fun w => parisiGradient β μ (w, x)) 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M.toNNReal)
    rw [uIcc_of_le zero_le_one, ← parisiSpatialField_one]
    exact FourPapersCommon.lipschitzOnWith_weakTime_section _ _
      (continuous_parisiSpatialField β μ 1) (isParisiWeakTimeDerivative_spatialField β hβ μ 1)
      hm M hM x
  have hd (x : ℝ) : ∀ᵐ w ∂(volume : Measure ℝ), w ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun t => parisiGradient β μ (t, x)) (parisiTimeField β μ 1 (w, x)) w := by
    filter_upwards [(parisiCDF_monotone μ).countable_not_continuousAt.ae_notMem volume]
      with w hw ht
    rw [← parisiSpatialField_one]
    exact QuantitativeFollowup.hasDerivAt_parisiSpatialField_time_of_cdf β hβ μ 1 w x ht
      (by simpa only [mem_ofPred_eq, not_not] using hw)
  constructor
  · exact time_test_of_jets (fun j => parisiSpatialField β μ (j + 1))
      (contDiff_parisiGradient_spatial β μ) (gradient_jet β μ)
      (fun j => continuous_parisiSpatialField β μ (j + 1)) (parisiSpatialField_bounded β μ)
      hm hc ⟨M, hM⟩ hac hd
  · refine time_test_of_jets (parisiSquareSpatialField β μ)
      (fun w => (contDiff_parisiGradient_spatial β μ w).pow 2) (square_jet β μ)
      (continuous_parisiSquareSpatialField β μ) (parisiSquareSpatialField_bounded β μ)
      ((continuous_parisiGradient β μ).measurable.const_mul 2 |>.mul hm)
      (fun w hw => ?_) ⟨2 * M, ?_⟩ (fun x => ?_) (fun x => ?_)
    · exact (((continuous_parisiGradient β μ).comp
        (continuous_const.prodMk continuous_id)).const_mul 2).mul (hc w hw)
    · intro p
      change ‖2 * parisiGradient β μ p * parisiTimeField β μ 1 p‖ ≤ 2 * M
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using
          mul_le_mul (norm_parisiGradient_le_one β μ p) (hM p) (norm_nonneg _) zero_le_one)
        (by norm_num)
    · simpa only [pow_two] using (hac x).fun_mul (hac x)
    · filter_upwards [hd x] with w hw ht
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hw ht).fun_pow 2

private theorem gradient_source (D : Trial) (hd : 0 ≤ scalarSpeed D) (w x : ℝ) :
    parisiTimeField (Real.sqrt (scalarSpeed D)) (imageProfile D) 1 (w, x) =
      -scalarColumnGenerator D w (scalarColumnGradient D w) x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let u := fun y => parisiGradient β μ (w, y)
  have h₂ : deriv (deriv u) x = parisiSpatialField β μ 3 (w, x) := by
    simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one, Nat.reduceAdd, u] using
      gradient_jet β μ (1 + 1) w x
  have h₃ : parisiSquareSpatialField β μ 1 (w, x) = 2 * u x * deriv u x := by
    rw [← square_jet, iteratedDeriv_one]
    have h := ((contDiff_parisiGradient_spatial β μ w).differentiable (by simp) x)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, u] using (h.hasDerivAt.fun_pow 2).deriv
  change parisiTimeField β μ 1 (w, x) = -scalarColumnGenerator D w u x
  rw [parisiTimeField, show β ^ 2 = scalarSpeed D from Real.sq_sqrt hd, ← h₂, h₃]
  unfold scalarColumnGenerator scalarColumnDrift
  change -(scalarSpeed D / 2) * (deriv (deriv u) x + parisiCDF μ w * (2 * u x * deriv u x)) =
    -(scalarSpeed D / 2 * deriv (deriv u) x + scalarSpeed D * parisiCDF μ w * u x * deriv u x)
  ring

private theorem generator_square (D : Trial) (w x : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    scalarColumnGenerator D w (fun y => f y ^ 2) x =
      2 * f x * scalarColumnGenerator D w f x + scalarSpeed D * (deriv f x) ^ 2 := by
  have h := hf.differentiable (by simp)
  have h' : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using hf.differentiable_iteratedDeriv 1 (by simp)
  have hfirst : deriv (fun y => f y ^ 2) = fun y => 2 * f y * deriv f y := by
    funext y
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using ((h y).hasDerivAt.fun_pow 2).deriv
  have hsecond : deriv (fun y => 2 * f y * deriv f y) x =
      2 * deriv f x * deriv f x + 2 * f x * deriv (deriv f) x :=
    (((h x).hasDerivAt.const_mul 2).mul (h' x).hasDerivAt).deriv
  rw [scalarColumnGenerator, hfirst, hsecond, scalarColumnGenerator]
  ring

private theorem time_test_subinterval {u du : ℝ → ℝ → ℝ} {a b : ℝ}
    (h : ScalarColumnTimeTest u du 0 1) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ScalarColumnTimeTest u du a b := by
  obtain ⟨hspace, hm, hc, ⟨B, hB, hbnd⟩, hftc⟩ := h
  have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine ⟨?_, hm, fun w hw => hc w (hs hw), ⟨B, hB, fun w hw => hbnd w (hs hw)⟩, ?_⟩
  · intro j
    obtain ⟨M, hM, hbnd', hj⟩ := hspace j
    exact ⟨M, hM, fun w hw => hbnd' w (hs hw), hj.mono (prod_mono hs Subset.rfl)⟩
  · exact fun s t hs hst ht => hftc s t (ha.trans hs) hst (ht.trans hb)

public theorem SKUpper.W.K_III_5_6c_40284eac4ef8.main :
    SKUpper.PhysicalColumnScalarForwardStatement → SKUpper.PhysicalColumnScalarGradientSquareStatement := by
  intro hF D hD
  dsimp only
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  have hd := column_speed_pos D hD
  have hβ : β ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hsmooth (w : ℝ) : ContDiff ℝ ∞ (scalarColumnGradient D w) :=
    contDiff_parisiGradient_spatial β μ w
  have hUeq : (fun w x => parisiTimeField β μ 1 (w, x)) =
      fun w x => -scalarColumnGenerator D w (scalarColumnGradient D w) x :=
    funext fun w => funext fun x => gradient_source D hd.le w x
  have hQeq : (fun w x => 2 * scalarColumnGradient D w x * parisiTimeField β μ 1 (w, x)) =
      fun w x => scalarSpeed D * (deriv (scalarColumnGradient D w) x) ^ 2 -
        scalarColumnGenerator D w (fun y => scalarColumnGradient D w y ^ 2) x := by
    funext w x
    rw [gradient_source D hd.le, generator_square D w x (hsmooth w)]
    ring
  obtain ⟨hU, hQ⟩ := parisi_time_tests β hβ μ
  change ScalarColumnTimeTest (scalarColumnGradient D)
    (fun w x => parisiTimeField β μ 1 (w, x)) 0 1 at hU
  change ScalarColumnTimeTest (fun w x => scalarColumnGradient D w x ^ 2)
    (fun w x => 2 * scalarColumnGradient D w x * parisiTimeField β μ 1 (w, x)) 0 1 at hQ
  rw [hUeq] at hU
  rw [hQeq] at hQ
  constructor
  · intro a b x ha hab hb
    have hu := hU.2.2.2.2 a b ha hab hb x
    have hq := hQ.2.2.2.2 a b ha hab hb x
    have hG := hu.1.neg
    change IntervalIntegrable (fun w => -(-scalarColumnGenerator D w (scalarColumnGradient D w) x))
      volume a b at hG
    exact ⟨by simpa only [neg_neg] using hG, hq.1,
      by simpa only [intervalIntegral.integral_neg] using hu.2, hq.2⟩
  · intro a b x ha hab hb
    have F₁ := hF D hD _ _ a a b x ha le_rfl hab hb (time_test_subinterval hU ha hb)
    have F₂ := hF D hD _ _ a a b x ha le_rfl hab hb (time_test_subinterval hQ ha hb)
    have hself (f : ℝ → ℝ) (hf : Measurable f) : scalarColumnTransition D a a f x = f x :=
      transition_self D hd ⟨a, ha, hab.trans hb⟩ f hf x
    have hu := hself _ (hsmooth a).continuous.measurable
    have hq : scalarColumnTransition D a a (fun y => scalarColumnGradient D a y ^ 2) x =
        scalarColumnGradient D a x ^ 2 := hself _ ((hsmooth a).continuous.pow 2).measurable
    simp only [neg_add_cancel, transition_zero, intervalIntegral.integral_zero, hu] at F₁
    simp only [sub_add_cancel, hq] at F₂
    exact ⟨F₂.1, sub_eq_zero.mp F₁.2, F₂.2⟩
