module
public import SKUpper.Statements.I.AffineVarianceConcavityParts
public import FourPapersCommon.GaussianLebesgueDensity
public import FourPapersCommon.GaussianL1Rotation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set QuantitativeFollowup Filter
open scoped BigOperators ENNReal Topology

namespace SKUpper

open GaussianVarianceGrid

noncomputable def affineVarianceContrastCLM {N J K : ℕ}
    (G : GaussianVarianceGrid N J K) (θ : ℝ) (i : Fin (K + 2))
    (σ τ : QuantitativePaper.Configuration N) : PairDrivers J →L[ℝ] ℝ :=
  ∑ k : Fin J, ((G.energyCoefficient θ k * (G.character k).eval σ) •
      (EuclideanSpace.proj (Sum.inl k)) -
    (G.energyCoefficient θ k * (G.character k).eval τ) •
      (if (G.block k).val < i.val then EuclideanSpace.proj (Sum.inl k)
       else EuclideanSpace.proj (Sum.inr k)))

theorem affineVarianceContrastCLM_apply {N J K : ℕ}
    (G : GaussianVarianceGrid N J K) (θ : ℝ) (i : Fin (K + 2))
    (σ τ : QuantitativePaper.Configuration N) (z : PairDrivers J) :
    G.contrast θ i σ τ z = affineVarianceContrastCLM G θ i σ τ z := by
  simp [GaussianVarianceGrid.contrast, GaussianVarianceGrid.energyDerivative,
    GaussianVarianceGrid.firstPath, GaussianVarianceGrid.secondPath,
    affineVarianceContrastCLM, Finset.sum_sub_distrib, mul_comm, mul_left_comm, mul_assoc]
  congr 1
  funext k
  by_cases hk : (G.block k).val < i.val <;>
    simp [hk, EuclideanSpace.coe_proj, mul_comm, mul_left_comm, mul_assoc]

private def sineCutoff (R x : ℝ) : ℝ := R * Real.sin (x / R)

private theorem sineCutoff_contDiff (R : ℝ) : ContDiff ℝ 3 (sineCutoff R) := by
  unfold sineCutoff
  fun_prop

private theorem norm_sineCutoff_jet (R : ℝ) (hR : 1 ≤ R) (x : ℝ)
    (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (sineCutoff R) x‖ ≤ 6 * R := by
  let s : ℝ → ℝ := fun y => y / R
  have hs : ContDiff ℝ 3 s := by
    change ContDiff ℝ 3 (fun y : ℝ => y / R)
    fun_prop
  have hs_eq : s = fun y : ℝ => y / R := rfl
  have hsderiv (y : ℝ) : fderiv ℝ s y = (R⁻¹) • (ContinuousLinearMap.id ℝ ℝ) := by
    have hh : HasFDerivAt s ((R⁻¹) • (ContinuousLinearMap.id ℝ ℝ)) y := by
      convert (hasFDerivAt_id y).const_mul (R⁻¹) using 1 <;>
        simp [s, div_eq_mul_inv, mul_comm]
    exact hh.fderiv
  have hsderivFun : fderiv ℝ s = fun _ : ℝ => (R⁻¹) • (ContinuousLinearMap.id ℝ ℝ) :=
    funext hsderiv
  have hscale (j : ℕ) (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) :
      ‖iteratedFDeriv ℝ j s x‖ ≤ (1 : ℝ) ^ j := by
    by_cases hj : j = 1
    · subst j
      rw [norm_iteratedFDeriv_one, hsderiv]
      have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr (by linarith)
      have hRi_le : R⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 (by linarith)
      calc
        ‖R⁻¹ • (ContinuousLinearMap.id ℝ ℝ)‖ = R⁻¹ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRi]
          simp
        _ ≤ 1 ^ 1 := by simpa using hRi_le
    · have hzero : ‖iteratedFDeriv ℝ j s x‖ = 0 := by
        calc
          _ = ‖iteratedFDeriv ℝ (j - 1) (fderiv ℝ s) x‖ := by
            calc
              _ = ‖iteratedFDeriv ℝ ((j - 1) + 1) s x‖ := by
                exact (congrArg (fun m : ℕ => ‖iteratedFDeriv ℝ m s x‖)
                  (Nat.sub_add_cancel hj₁)).symm
              _ = _ := (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := s)
                (n := j - 1) (x := x)).symm
          _ = 0 := by
            rw [hsderivFun]
            simp [iteratedFDeriv_const_of_ne (by omega : j - 1 ≠ 0)]
      simpa [hzero]
  have hsin (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j Real.sin (s x)‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    simpa only [Real.norm_eq_abs] using Real.abs_iteratedDeriv_sin_le_one j (s x)
  have hcomp : ‖iteratedFDeriv ℝ n (Real.sin ∘ s) x‖ ≤ (n.factorial : ℝ) := by
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (g := Real.sin) (f := s)
      Real.contDiff_sin hs (by exact_mod_cast hn) x (C := 1) (D := 1)
      (by intro j hj; exact hsin j (le_trans hj hn))
      (by intro j hj₁ hjn; exact hscale j hj₁ (le_trans hjn hn))
    simpa using hh
  let g : ℝ → ℝ := Real.sin ∘ s
  have hsmul := iteratedFDeriv_const_smul_apply
    (𝕜 := ℝ) (f := g) (a := R) (x := x)
    ((Real.contDiff_sin.comp hs).contDiffAt.of_le (by exact_mod_cast hn))
  have hnorm : ‖iteratedFDeriv ℝ n (sineCutoff R) x‖ = R * ‖iteratedFDeriv ℝ n (Real.sin ∘ s) x‖ := by
    have heq : sineCutoff R = R • g := by
      funext y
      simp [sineCutoff, g, s, smul_eq_mul]
    rw [heq, hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
  rw [hnorm]
  calc
    R * ‖iteratedFDeriv ℝ n (Real.sin ∘ s) x‖ ≤ R * (n.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hcomp (by linarith)
    _ ≤ R * 6 := by
      gcongr
      interval_cases n <;> norm_num at hn ⊢
    _ = 6 * R := by ring

private theorem one_le_natCast_add_one (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

private theorem abs_sineCutoff_le (R a : ℝ) (hR : 0 < R) :
    |sineCutoff R a| ≤ |a| := by
  unfold sineCutoff
  have h1 : |Real.sin (a / R)| ≤ |a / R| := Real.abs_sin_le_abs
  calc |R * Real.sin (a / R)| = R * |Real.sin (a / R)| := by
        rw [abs_mul, abs_of_pos hR]
    _ ≤ R * |a / R| := mul_le_mul_of_nonneg_left h1 hR.le
    _ = |a| := by
        rw [abs_div, abs_of_pos hR]
        field_simp

private theorem posterior_variance_le_gradient_sq_of_linear
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (V f : EuclideanSpace ℝ ι → ℝ) (L : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hf : f = fun x => L x)
    [IsProbabilityMeasure (posteriorDensityMeasure V)]
    (hV : ContDiff ℝ 4 V)
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z)
    (hjets : ∃ A B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ 3 V x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 4 V x‖ ≤ B)
    (hmem : MemLp f 2 (posteriorDensityMeasure V)) :
    variance f (posteriorDensityMeasure V) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂posteriorDensityMeasure V := by
  classical
  let P := posteriorDensityMeasure V
  let D := 1 + ‖L‖
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [norm_nonneg L]
  have hfderiv : fderiv ℝ f = fun _ : EuclideanSpace ℝ ι => L := by
    funext x
    rw [hf]
    simp
  have hfCD : ContDiff ℝ 3 f := by
    rw [hf]
    exact L.contDiff
  have hlinearJet (x : EuclideanSpace ℝ ι) (m : ℕ)
      (hm₁ : 1 ≤ m) (hm₃ : m ≤ 3) :
      ‖iteratedFDeriv ℝ m f x‖ ≤ D ^ m := by
    by_cases hm : m = 1
    · subst m
      rw [norm_iteratedFDeriv_one, hfderiv]
      dsimp [D]
      linarith [norm_nonneg L]
    · have hm₂ : 2 ≤ m := by omega
      have hzero : ‖iteratedFDeriv ℝ m f x‖ = 0 := by
        calc
          _ = ‖iteratedFDeriv ℝ (m - 1) (fderiv ℝ f) x‖ := by
            calc
              _ = ‖iteratedFDeriv ℝ ((m - 1) + 1) f x‖ := by
                exact (congrArg (fun q : ℕ => ‖iteratedFDeriv ℝ q f x‖)
                  (Nat.sub_add_cancel hm₁)).symm
              _ = _ := (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := f)
                (n := m - 1) (x := x)).symm
          _ = 0 := by
            rw [hfderiv]
            simp [iteratedFDeriv_const_of_ne (by omega : m - 1 ≠ 0)]
      rw [hzero]
      positivity
  obtain ⟨A, B, hjetVB⟩ := hjets
  have hA (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 3 V x‖ ≤ A := (hjetVB x).1
  have hB (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 4 V x‖ ≤ B := (hjetVB x).2
  have htestV (R : ℝ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ ι) :
      ContDiff ℝ 3 (fun y => sineCutoff R (f y)) :=
    (sineCutoff_contDiff R).comp hfCD
  have htestBound (R : ℝ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ ι) :
      |sineCutoff R (f x)| ≤ R := by
    rw [sineCutoff, abs_mul]
    have hR0 : 0 ≤ R := by linarith
    calc
      |R| * |Real.sin (f x / R)| ≤ R * 1 :=
        mul_le_mul (le_of_eq (abs_of_nonneg hR0)) (Real.abs_sin_le_one _) (abs_nonneg _) hR0
      _ = R := by ring
  have htestJet (R : ℝ) (hR : 1 ≤ R) (x : EuclideanSpace ℝ ι)
      (m : ℕ) (hm : m ≤ 3) :
      ‖iteratedFDeriv ℝ m (fun y => sineCutoff R (f y)) x‖ ≤
        (m.factorial : ℝ) * (6 * R) * D ^ m := by
    have hh := norm_iteratedFDeriv_comp_le (𝕜 := ℝ)
      (g := sineCutoff R) (f := f) (sineCutoff_contDiff R)
      hfCD
      (by exact_mod_cast hm) x (C := 6 * R) (D := D)
      (by intro j hj; exact norm_sineCutoff_jet R hR (f x) j (le_trans hj hm))
      (by intro j hj₁ hjm; exact hlinearJet x j hj₁ (le_trans hjm hm))
    exact hh
  have htestMeas (R : ℝ) (hR : 1 ≤ R) :
      Measurable (fun x => sineCutoff R (f x)) :=
    (htestV R hR 0).continuous.measurable
  have htestLimit (x : EuclideanSpace ℝ ι) :
      Tendsto (fun n : ℕ => sineCutoff ((n : ℝ) + 1) (f x)) atTop (𝓝 (f x)) := by
    have hRtop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have harg : Tendsto (fun n : ℕ => f x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hRtop
    by_cases hx : f x = 0
    · simp [sineCutoff, hx]
    · have harg' : Tendsto (fun n : ℕ => f x / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨harg, Filter.Eventually.of_forall fun n => ?_⟩
        apply div_ne_zero hx
        positivity
      have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      have hlim0 := (hsin.tendsto_slope.comp harg').const_mul (f x)
      rw [mul_one] at hlim0
      have heq (n : ℕ) :
          sineCutoff ((n : ℝ) + 1) (f x) =
            f x * slope Real.sin 0 (f x / ((n : ℝ) + 1)) := by
        have hRn : (n : ℝ) + 1 ≠ 0 := by positivity
        have hargn : f x / ((n : ℝ) + 1) ≠ 0 := div_ne_zero hx hRn
        simp [sineCutoff, slope_def_field, hargn, hRn]
        field_simp
      exact hlim0.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)
  have hsq : Integrable (fun x => f x ^ 2) P := hmem.integrable_sq
  have hint : Integrable f P := hmem.integrable one_le_two
  have hmeanLim : Tendsto
      (fun n : ℕ => ∫ x, sineCutoff ((n : ℝ) + 1) (f x) ∂P)
      atTop (𝓝 (∫ x, f x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
    · intro n
      exact (htestMeas ((n : ℝ) + 1) (one_le_natCast_add_one n)).aestronglyMeasurable
    · exact hint.norm
    · intro n
      filter_upwards [] with x
      simpa only [Real.norm_eq_abs] using abs_sineCutoff_le ((n : ℝ) + 1) (f x) (by positivity)
    · exact Filter.Eventually.of_forall htestLimit
  have hsecondLim : Tendsto
      (fun n : ℕ => ∫ x, (sineCutoff ((n : ℝ) + 1) (f x)) ^ 2 ∂P)
      atTop (𝓝 (∫ x, f x ^ 2 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
    · intro n
      exact ((htestMeas ((n : ℝ) + 1) (one_le_natCast_add_one n)).pow_const 2).aestronglyMeasurable
    · exact hsq
    · intro n
      filter_upwards [] with x
      have hcut := abs_sineCutoff_le ((n : ℝ) + 1) (f x) (by positivity)
      simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) hcut 2
    · filter_upwards [] with x
      exact (htestLimit x).pow 2
  have hvarLim : Tendsto
      (fun n : ℕ => variance (fun x => sineCutoff ((n : ℝ) + 1) (f x)) P)
      atTop (𝓝 (variance f P)) := by
    have hmemCut (n : ℕ) : MemLp
        (fun x => sineCutoff ((n : ℝ) + 1) (f x)) 2 P := by
      apply MemLp.of_bound ((htestMeas ((n : ℝ) + 1) (one_le_natCast_add_one n)).aestronglyMeasurable)
        ((n : ℝ) + 1)
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact htestBound ((n : ℝ) + 1) (one_le_natCast_add_one n) x
    rw [variance_eq_sub hmem]
    refine Tendsto.congr (fun n => ?_) (hsecondLim.sub (hmeanLim.pow 2))
    simp only [variance_eq_sub (hmemCut n), Pi.pow_apply]
  have hupper (R : ℝ) (hR : 1 ≤ R) :
      variance (fun x => sineCutoff R (f x)) P ≤
        ∫ x, ‖gradient f x‖ ^ 2 ∂P := by
    let t : EuclideanSpace ℝ ι → ℝ := fun x => sineCutoff R (f x)
    let D0 : ℝ := (Nat.factorial 1 : ℝ) * (6 * R) * D ^ 1
    let D1 : ℝ := (Nat.factorial 2 : ℝ) * (6 * R) * D ^ 2
    let D2 : ℝ := (Nat.factorial 3 : ℝ) * (6 * R) * D ^ 3
    have htcd : ContDiff ℝ 3 t := htestV R hR 0
    have hbt (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 1 t x‖ ≤ D0 := by
      simpa [t, D0] using htestJet R hR x 1 (by norm_num)
    have hbt1 (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 t x‖ ≤ D1 := by
      simpa [t, D1] using htestJet R hR x 2 (by norm_num)
    have hbt2 (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 3 t x‖ ≤ D2 := by
      simpa [t, D2] using htestJet R hR x 3 (by norm_num)
    have hD0 : 0 ≤ D0 := by dsimp [D0, D]; positivity
    have hD1 : 0 ≤ D1 := by dsimp [D1, D]; positivity
    have hD2 : 0 ≤ D2 := by dsimp [D2, D]; positivity
    have hfb : ∀ x, |t x| ≤ R := fun x => by simpa [t] using htestBound R hR x
    have hco' : ∀ x z, 1 * ‖z‖ ^ 2 ≤ directionalHessian V x z := by
      intro x z
      simpa only [one_mul] using hco x z
    have hbl := posterior_brascamp_lieb_canonical_of_jet_bounds_finite
      V t hV htcd 1 A B D0 D1 D2 R (by norm_num) hco' hfb hA hB hbt hbt1 hbt2
    let Aop := hessianOperator V
    let bvec := gradient t
    let vvec := inverseFamily Aop bvec
    have hAop : ContDiff ℝ 2 Aop := contDiff_hessianOperator V hV
    have hbvec : ContDiff ℝ 2 bvec := contDiff_gradient_two t htcd
    have hcoA (x : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
        1 * ‖z‖ ^ 2 ≤ inner ℝ z (Aop x z) := by
      rw [one_mul, real_inner_comm, inner_hessianOperator]
      exact hco x z
    have hunit (x : EuclideanSpace ℝ ι) : IsUnit (Aop x) :=
      isUnit_of_coercive (Aop x) 1 (by norm_num) (hcoA x)
    have hvvec : ContDiff ℝ 2 vvec := contDiff_inverseFamily Aop bvec hAop hbvec hunit
    have hbnorm (x : EuclideanSpace ℝ ι) : ‖bvec x‖ ≤ D0 :=
      gradient_norm_bound t D0 hbt x
    have hInv (x : EuclideanSpace ℝ ι) : ‖Ring.inverse (Aop x)‖ ≤ 1 := by
      simpa only [inv_one] using norm_ringInverse_le_of_coercive (Aop x) 1
        (by norm_num) (hcoA x)
    have hvnorm (x : EuclideanSpace ℝ ι) : ‖vvec x‖ ≤ ‖bvec x‖ := by
      calc
        _ ≤ ‖Ring.inverse (Aop x)‖ * ‖bvec x‖ :=
          (Ring.inverse (Aop x)).le_opNorm (bvec x)
        _ ≤ 1 * ‖bvec x‖ := mul_le_mul_of_nonneg_right (hInv x) (norm_nonneg _)
        _ = _ := by ring
    have hintInv : Integrable (fun x => inner ℝ (bvec x) (vvec x)) P := by
      apply Integrable.mono' (integrable_const (D0 * D0))
        ((hbvec.continuous.inner hvvec.continuous).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hbnorm x) ((hvnorm x).trans (hbnorm x)) (norm_nonneg _) hD0)
    have hintGrad : Integrable (fun x => ‖gradient t x‖ ^ 2) P := by
      apply Integrable.mono' (integrable_const (D0 * D0))
        ((hbvec.continuous.norm.pow 2)).aestronglyMeasurable
      apply Filter.Eventually.of_forall
      intro x
      have hg := gradient_norm_bound t D0 hbt x
      show ‖‖gradient t x‖ ^ 2‖ ≤ D0 * D0
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul hg hg (norm_nonneg _) hD0
    have hpoint (x : EuclideanSpace ℝ ι) :
        inner ℝ (bvec x) (vvec x) ≤ ‖gradient t x‖ ^ 2 := by
      have hgrad : ‖bvec x‖ = ‖fderiv ℝ t x‖ := by
        simp [bvec, gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map]
      calc
        inner ℝ (bvec x) (vvec x) ≤ |inner ℝ (bvec x) (vvec x)| := le_abs_self _
        _ ≤ ‖bvec x‖ * ‖vvec x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖bvec x‖ ^ 2 := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hvnorm x) (norm_nonneg _)
        _ = ‖gradient t x‖ ^ 2 := by rw [hgrad]
    have hmono := integral_mono hintInv hintGrad hpoint
    have hderiv (x : EuclideanSpace ℝ ι) :
        fderiv ℝ t x = Real.cos (f x / R) • L := by
      have hfhas (y : EuclideanSpace ℝ ι) : HasFDerivAt f L y := by
        rw [hf]
        exact L.hasFDerivAt
      have hdiv (y : EuclideanSpace ℝ ι) :
          HasFDerivAt (fun w => f w / R) (R⁻¹ • L) y := by
        simpa [div_eq_mul_inv, smul_eq_mul, mul_comm] using (hfhas y).const_mul (R⁻¹)
      have hsin : HasFDerivAt (fun w => Real.sin (f w / R))
          (Real.cos (f x / R) • (R⁻¹ • L)) x := (hdiv x).sin
      have hmul := hsin.const_mul R
      have hcoef : R • (Real.cos (f x / R) • (R⁻¹ • L)) =
          Real.cos (f x / R) • L := by
        ext z
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        field_simp
      have hfinal : HasFDerivAt t (Real.cos (f x / R) • L) x := by
        simpa only [t, sineCutoff, hcoef] using hmul
      simpa [t] using hfinal.fderiv
    have hgradNorm (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
        ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
      simp [gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map]
    have hgradCompare (x : EuclideanSpace ℝ ι) :
        ‖gradient t x‖ ≤ ‖gradient f x‖ := by
      rw [hgradNorm t x, hderiv x, norm_smul, Real.norm_eq_abs, hgradNorm f x, hfderiv]
      have hc := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (f x / R)) (norm_nonneg L)
      rw [one_mul] at hc
      exact hc
    have hgf_const (x : EuclideanSpace ℝ ι) : ‖gradient f x‖ ^ 2 = ‖L‖ ^ 2 := by
      rw [hgradNorm f x, hfderiv]
    have hleGrad : ∫ x, ‖gradient t x‖ ^ 2 ∂P ≤
        ∫ x, ‖gradient f x‖ ^ 2 ∂P := by
      refine integral_mono hintGrad ?_
        (fun x => pow_le_pow_left₀ (norm_nonneg _) (hgradCompare x) 2)
      exact (integrable_const (‖L‖ ^ 2)).congr
        (Filter.Eventually.of_forall fun x => (hgf_const x).symm)
    exact hbl.trans (hmono.trans hleGrad)
  have hupperSeq (n : ℕ) :
      variance (fun x => sineCutoff ((n : ℝ) + 1) (f x)) P ≤
        ∫ x, ‖gradient f x‖ ^ 2 ∂P := hupper ((n : ℝ) + 1) (one_le_natCast_add_one n)
  exact le_of_tendsto_of_tendsto' hvarLim (tendsto_const_nhds) hupperSeq

private theorem linear_posterior_variance_le {ι : Type*} [Fintype ι]
    (V f : EuclideanSpace ℝ ι → ℝ) (L : EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hf : f = fun x => L x)
    [IsProbabilityMeasure (posteriorDensityMeasure V)]
    (hV : ContDiff ℝ 4 V)
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z)
    (hjets : ∃ A B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ 3 V x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 4 V x‖ ≤ B)
    (hmem : MemLp f 2 (posteriorDensityMeasure V)) :
    variance f (posteriorDensityMeasure V) ≤
      ∫ x, ‖gradient f x‖ ^ 2 ∂posteriorDensityMeasure V := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hz : ∀ z : EuclideanSpace ℝ ι, z = 0 := fun z => by
      ext j
      exact isEmptyElim j
    have hf0 : f = 0 := funext fun x => by simp [hf, hz x]
    rw [hf0]
    simp only [variance_zero]
    exact integral_nonneg fun x => by positivity
  · exact posterior_variance_le_gradient_sq_of_linear V f L hf hV hco hjets hmem

private theorem standard_gaussian_density {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (fun x => ENNReal.ofReal
        (Real.exp (-FourPapersCommon.standardGaussianPotential x))) := by
  rw [← FourPapersCommon.SYK_standardGaussian_eq_stdGaussian]
  exact FourPapersCommon.standardGaussianEuclidean_eq_expDensity

private theorem gauss_weight_change {ι : Type*} [Fintype ι]
    (ℓ g : EuclideanSpace ℝ ι → ℝ) :
    ∫ z, g z * Real.exp (ℓ z) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      Real.exp (-((Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        ∫ z, g z * Real.exp (-(‖z‖ ^ 2 / 2 - ℓ z)) := by
  have hcont : Continuous
      (fun x : EuclideanSpace ℝ ι => -FourPapersCommon.standardGaussianPotential x) := by
    unfold FourPapersCommon.standardGaussianPotential
    fun_prop
  have hm : Measurable (fun x : EuclideanSpace ℝ ι =>
      ENNReal.ofReal (Real.exp (-FourPapersCommon.standardGaussianPotential x))) :=
    (Real.continuous_exp.comp hcont).measurable.ennreal_ofReal
  rw [standard_gaussian_density,
    integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  unfold FourPapersCommon.standardGaussianPotential
  have e : Real.exp (-(‖z‖ ^ 2 / 2 + (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        Real.exp (ℓ z) =
      Real.exp (-((Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        Real.exp (-(‖z‖ ^ 2 / 2 - ℓ z)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-(‖z‖ ^ 2 / 2 + (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        (g z * Real.exp (ℓ z))
      = g z * (Real.exp (-(‖z‖ ^ 2 / 2 + (Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        Real.exp (ℓ z)) := by ring
    _ = g z * (Real.exp (-((Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        Real.exp (-(‖z‖ ^ 2 / 2 - ℓ z))) := by rw [e]
    _ = Real.exp (-((Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
        (g z * Real.exp (-(‖z‖ ^ 2 / 2 - ℓ z))) := by ring

private theorem weighted_eq_posterior_const {ι : Type*} [Fintype ι]
    (V Φ ℓ : EuclideanSpace ℝ ι → ℝ) (hV : Continuous V)
    (hVΦ : ∀ z, V z = Φ z + Real.log (∫ y, Real.exp (-Φ y)))
    (hI : 0 < ∫ y, Real.exp (-Φ y))
    (hℓ : ∀ z, Φ z = ‖z‖ ^ 2 / 2 - ℓ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanSpace ℝ ι → ℝ,
      ∫ z, g z * Real.exp (ℓ z) ∂(stdGaussian (EuclideanSpace ℝ ι)) =
        C * ∫ z, g z ∂(posteriorDensityMeasure V) := by
  refine ⟨Real.exp (-((Fintype.card ι : ℝ) * Real.log (Real.sqrt (2 * Real.pi)))) *
      ∫ y, Real.exp (-Φ y), mul_nonneg (Real.exp_pos _).le hI.le, fun g => ?_⟩
  rw [gauss_weight_change]
  have hI' : (∫ y, Real.exp (-Φ y)) ≠ 0 := hI.ne'
  have hexp : ∀ z, Real.exp (-(‖z‖ ^ 2 / 2 - ℓ z)) =
      (∫ y, Real.exp (-Φ y)) * Real.exp (-V z) := by
    intro z
    rw [← hℓ z, hVΦ z,
      show -(Φ z + Real.log (∫ y, Real.exp (-Φ y))) =
        -Φ z + -Real.log (∫ y, Real.exp (-Φ y)) by ring,
      Real.exp_add, Real.exp_neg (Real.log (∫ y, Real.exp (-Φ y))), Real.exp_log hI]
    field_simp
  have hmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (-V x))) :=
    (Real.continuous_exp.comp hV.neg).measurable.ennreal_ofReal
  have hpost : ∫ z, g z ∂(posteriorDensityMeasure V) = ∫ z, Real.exp (-V z) * g z := by
    rw [posteriorDensityMeasure,
      integral_withDensity_eq_integral_toReal_smul hmeas (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    funext z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  rw [hpost]
  simp_rw [hexp]
  have hpt : ∀ z, g z * ((∫ y, Real.exp (-Φ y)) * Real.exp (-V z)) =
      (∫ y, Real.exp (-Φ y)) * (Real.exp (-V z) * g z) := fun z => by ring
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

private theorem integral_exp_neg_pos_of_probability {ι : Type*} [Fintype ι]
    (V Φ : EuclideanSpace ℝ ι → ℝ) (hV : Continuous V)
    (hVΦ : ∀ z, V z = Φ z + Real.log (∫ y, Real.exp (-Φ y)))
    [IsProbabilityMeasure (posteriorDensityMeasure V)] :
    0 < ∫ y, Real.exp (-Φ y) := by
  have hnn : 0 ≤ ∫ y, Real.exp (-Φ y) := integral_nonneg fun y => (Real.exp_pos _).le
  refine lt_of_le_of_ne hnn fun h => ?_
  have hVe : (fun z => Real.exp (-V z)) = fun z => Real.exp (-Φ z) := by
    funext z
    rw [hVΦ z, ← h, Real.log_zero, add_zero]
  have h1 : ∫⁻ z, ENNReal.ofReal (Real.exp (-V z)) = 1 := by
    have := measure_univ (μ := posteriorDensityMeasure V)
    rwa [posteriorDensityMeasure, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at this
  have hfin : Integrable (fun z => Real.exp (-V z)) := by
    refine ⟨(Real.continuous_exp.comp hV.neg).aestronglyMeasurable, ?_⟩
    have hl1 : (∫⁻ z, ENNReal.ofReal (Real.exp (-V z))) < ∞ := by
      rw [h1]
      exact ENNReal.one_lt_top
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => (Real.exp_pos _).le)).2 hl1
  have hzero : ∫ z, Real.exp (-V z) = 0 := by
    rw [hVe]
    exact h.symm
  have hae := (integral_eq_zero_iff_of_nonneg (fun z => (Real.exp_pos _).le) hfin).1 hzero
  have hl : ∫⁻ z, ENNReal.ofReal (Real.exp (-V z)) = ∫⁻ _, (0 : ENNReal) :=
    lintegral_congr_ae (hae.mono fun z hz => by simp [hz])
  rw [h1] at hl
  simp at hl

private theorem pair_term_le {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)
    (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    [IsProbabilityMeasure (posteriorDensityMeasure (G.pinPotential θ i σ τ))]
    (hV : ContDiff ℝ 4 (G.pinPotential θ i σ τ))
    (hco : ∀ x d : PairDrivers J, ‖d‖ ^ 2 ≤ directionalHessian (G.pinPotential θ i σ τ) x d)
    (hjets : ∃ A B : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ 3 (G.pinPotential θ i σ τ) x‖ ≤ A ∧
        ‖iteratedFDeriv ℝ 4 (G.pinPotential θ i σ τ) x‖ ≤ B)
    (hmem : MemLp (G.contrast θ i σ τ) 2 (posteriorDensityMeasure (G.pinPotential θ i σ τ)))
    (hmean : ∫ z, G.contrast θ i σ τ z ∂(posteriorDensityMeasure (G.pinPotential θ i σ τ)) = 0) :
    ∫ z, (G.contrast θ i σ τ z) ^ 2 * Real.exp (G.pairLogWeight θ i σ τ z)
        ∂(stdGaussian (PairDrivers J)) ≤
      ∫ z, G.contrastGradientSq θ i σ τ z * Real.exp (G.pairLogWeight θ i σ τ z)
        ∂(stdGaussian (PairDrivers J)) := by
  set V := G.pinPotential θ i σ τ with hVdef
  set Φ := G.pinEnergy θ i σ τ with hΦdef
  have hVΦ : ∀ z, V z = Φ z + Real.log (∫ y, Real.exp (-Φ y)) := fun z => rfl
  have hℓ : ∀ z, Φ z = ‖z‖ ^ 2 / 2 - G.pairLogWeight θ i σ τ z := fun z => rfl
  have hI : 0 < ∫ y, Real.exp (-Φ y) :=
    integral_exp_neg_pos_of_probability V Φ hV.continuous hVΦ
  obtain ⟨C, hC, hcm⟩ := weighted_eq_posterior_const V Φ (G.pairLogWeight θ i σ τ)
    hV.continuous hVΦ hI hℓ
  have hf : G.contrast θ i σ τ = fun x => affineVarianceContrastCLM G θ i σ τ x :=
    funext fun z => affineVarianceContrastCLM_apply G θ i σ τ z
  have hvar := linear_posterior_variance_le V (G.contrast θ i σ τ)
    (affineVarianceContrastCLM G θ i σ τ) hf hV hco hjets hmem
  have hsq : ∫ z, (G.contrast θ i σ τ z) ^ 2 ∂(posteriorDensityMeasure V) =
      variance (G.contrast θ i σ τ) (posteriorDensityMeasure V) := by
    rw [variance_eq_sub hmem, hmean]
    simp
  have hineq : C * ∫ z, (G.contrast θ i σ τ z) ^ 2 ∂(posteriorDensityMeasure V) ≤
      C * ∫ z, G.contrastGradientSq θ i σ τ z ∂(posteriorDensityMeasure V) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hvar hC
  have h1 := hcm (fun z => (G.contrast θ i σ τ z) ^ 2)
  have h2 := hcm (fun z => G.contrastGradientSq θ i σ τ z)
  exact h1.le.trans (hineq.trans h2.symm.le)

end SKUpper

public theorem SKUpper.W.K_I_2_6_19f186821fd4.main :
    SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement →
      SKUpper.AffineVarianceConcavityPosteriorCutoffStatement := by
  intro hN _hN N J K G θ hθ i
  classical
  unfold SKUpper.GaussianVarianceGrid.pairExpectation
  apply Finset.sum_le_sum
  intro σ _
  apply Finset.sum_le_sum
  intro τ _
  obtain ⟨hP, hV, hco, hjets, hmem, hmean⟩ := hN G θ hθ i σ τ
  have := hP
  exact SKUpper.pair_term_le G θ i σ τ hV hco hjets hmem hmean
