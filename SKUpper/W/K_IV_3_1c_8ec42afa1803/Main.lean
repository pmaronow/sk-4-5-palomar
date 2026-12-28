module
public import SKUpper.Statements.IV.ActualCurvatureParts
public import SKUpper.Statements.IV.ActualCurvatureSupport
public import QuantitativeFollowup.ScalarDynkinGrid
public import HexagonPaper.CurrentScalarBasics

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Paper FRSB QuantitativeFollowup MvPolynomial
open scoped NNReal Topology BigOperators

namespace SKUpper.W.K_IV_3_1c_8ec42afa1803

private def hessianCubeTest : MomentPolynomial := MvPolynomial.X 1 ^ 3

private def hessianCubePolyBound (K : ℝ) (f : MomentPolynomial) : ℝ :=
  ∑ m ∈ f.support, ‖f.coeff m‖ * ∏ j ∈ m.support, K ^ (m j)

private theorem hessianCubePolyBound_nonneg (K : ℝ) (hK : 0 ≤ K)
    (f : MomentPolynomial) : 0 ≤ hessianCubePolyBound K f := by
  unfold hessianCubePolyBound
  apply Finset.sum_nonneg
  intro m hm
  apply mul_nonneg (norm_nonneg _)
  apply Finset.prod_nonneg
  intro j hj
  exact pow_nonneg hK _

private theorem norm_polynomialJetField_le_hessianCubePolyBound
    (β : ℝ) (μ : Paper.ParisiMeasure) (K : ℝ) (_hK : 0 ≤ K)
    (f : MomentPolynomial) (s x : ℝ)
    (hjet : ∀ j, j ≤ 3 → ‖parisiSpatialJet β μ (j+1) s x‖ ≤ K)
    (hvars : f.vars ⊆ {0,1,2,3}) :
    ‖polynomialJetField β μ f s x‖ ≤ hessianCubePolyBound K f := by
  unfold polynomialJetField hessianCubePolyBound
  rw [eval_eq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [norm_mul, norm_prod]
  simp_rw [norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
  intro j hj
  have hjmem := hvars (support_subset_vars_of_mem_support hm hj)
  have hj3 : j ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
    omega
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact hjet j hj3

private theorem mem_vars_X {n x : ℕ} (h : x ∈ (MvPolynomial.X n : MomentPolynomial).vars) :
    x = n := by
  rw [vars_X, Finset.mem_singleton] at h
  exact h

private theorem vars_polySpatialDerivative_subset (f : MomentPolynomial)
    (S : Finset ℕ) (hf : f.vars ⊆ S) :
    (polynomialSpatialDerivative f).vars ⊆ S ∪ S.image (fun j => j+1) := by
  classical
  rw [polynomialSpatialDerivative_eq]
  intro x hx
  have hx' := vars_sum_subset f.vars (fun i => pderiv i f * MvPolynomial.X (i+1)) hx
  rcases Finset.mem_biUnion.mp hx' with ⟨i, hi, hxterm⟩
  have hterm := vars_mul (pderiv i f) (MvPolynomial.X (i+1)) hxterm
  rcases Finset.mem_union.mp hterm with hder | hvar
  · exact Finset.mem_union_left _ (hf (vars_pderiv_subset f i hder))
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨i, hf hi, (mem_vars_X hvar).symm⟩

private theorem vars_momentDrift0_subset (f : MomentPolynomial) (S : Finset ℕ)
    (hf : f.vars ⊆ S) : (momentDrift0 f).vars ⊆ S ∪ S.image (fun j => j+1) := by
  classical
  unfold momentDrift0
  intro x hx
  have hmul := vars_mul (MvPolynomial.C (1/2 : ℝ))
    (∑ i ∈ f.vars, ∑ j ∈ f.vars,
      pderiv j (pderiv i f) * MvPolynomial.X (i+1) * MvPolynomial.X (j+1)) hx
  have hxsum : x ∈ (∑ i ∈ f.vars, ∑ j ∈ f.vars,
      pderiv j (pderiv i f) * MvPolynomial.X (i+1) * MvPolynomial.X (j+1)).vars := by
    rcases Finset.mem_union.mp hmul with hC | h
    · simp [vars_C] at hC
    · exact h
  have houter := vars_sum_subset f.vars (fun i =>
    ∑ j ∈ f.vars, pderiv j (pderiv i f) * MvPolynomial.X (i+1) * MvPolynomial.X (j+1)) hxsum
  rcases Finset.mem_biUnion.mp houter with ⟨i, hi, hinner⟩
  have hinner' := vars_sum_subset f.vars
    (fun j => pderiv j (pderiv i f) * MvPolynomial.X (i+1) * MvPolynomial.X (j+1)) hinner
  rcases Finset.mem_biUnion.mp hinner' with ⟨j, hj, hterm⟩
  have hterm1 := vars_mul (pderiv j (pderiv i f) * MvPolynomial.X (i+1))
    (MvPolynomial.X (j+1)) hterm
  rcases Finset.mem_union.mp hterm1 with hleft | hjvar
  · have hterm2 := vars_mul (pderiv j (pderiv i f)) (MvPolynomial.X (i+1)) hleft
    rcases Finset.mem_union.mp hterm2 with hder | hivar
    · exact Finset.mem_union_left _
        (hf (vars_pderiv_subset f i (vars_pderiv_subset (pderiv i f) j hder)))
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨i, hf hi, (mem_vars_X hivar).symm⟩
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    exact ⟨j, hf hj, (mem_vars_X hjvar).symm⟩

private theorem mem_of_mem_union_image_succ {S : Finset ℕ} {x : ℕ}
    (hx : x ∈ S ∪ S.image (fun j => j+1)) : x ∈ S ∨ ∃ j ∈ S, j + 1 = x := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Or.inl h
  · obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨j, hj, hjx⟩

private theorem vars_momentDrift1_subset_one (f : MomentPolynomial)
    (hf : f.vars ⊆ ({1} : Finset ℕ)) : (momentDrift1 f).vars ⊆ ({1} : Finset ℕ) := by
  classical
  intro x hx
  unfold momentDrift1 at hx
  rcases Finset.mem_union.mp (vars_mul _ _ hx) with hC | hS
  · simp [vars_C] at hC
  · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (vars_sum_subset f.vars _ hS)
    have hj1 : j = 1 := by
      have := hf hj
      rw [Finset.mem_singleton] at this
      exact this
    rcases Finset.mem_union.mp (vars_mul _ _ hxj) with h1 | h2
    · exact hf (vars_pderiv_subset f j h1)
    · obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h2)
      have hk' := Finset.mem_Icc.mp hk
      rcases Finset.mem_union.mp (vars_mul _ _ hxk) with h3 | h3
      · rcases Finset.mem_union.mp (vars_mul _ _ h3) with h4 | h4
        · rw [MvPolynomial.vars_C] at h4
          simp at h4
        · rw [vars_X, Finset.mem_singleton] at h4
          rw [Finset.mem_singleton, h4]
          omega
      · rw [vars_X, Finset.mem_singleton] at h3
        rw [Finset.mem_singleton, h3]
        omega

private theorem hessianCube_source_polynomial_vars :
    (momentDrift0 hessianCubeTest).vars ⊆ {0,1,2,3} ∧
    (dynkinTransportPolynomial hessianCubeTest).vars ⊆ {0,1,2,3} ∧
    (polynomialSpatialDerivative hessianCubeTest).vars ⊆ {0,1,2,3} ∧
    (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)).vars ⊆
      {0,1,2,3} := by
  have hF : hessianCubeTest.vars ⊆ ({1} : Finset ℕ) := by
    intro x hx
    have h := vars_pow (MvPolynomial.X 1 : MomentPolynomial) 3 hx
    rw [vars_X, Finset.mem_singleton] at h
    rw [Finset.mem_singleton]
    exact h
  have hD0 : (momentDrift0 hessianCubeTest).vars ⊆ ({1,2} : Finset ℕ) := by
    intro x hx
    rcases mem_of_mem_union_image_succ (vars_momentDrift0_subset hessianCubeTest {1} hF hx)
      with h | ⟨j, hj, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      simp
    · rw [Finset.mem_singleton] at hj
      subst hj
      simp
  have hS1 : (polynomialSpatialDerivative hessianCubeTest).vars ⊆ ({1,2} : Finset ℕ) := by
    intro x hx
    rcases mem_of_mem_union_image_succ
        (vars_polySpatialDerivative_subset hessianCubeTest {1} hF hx)
      with h | ⟨j, hj, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      simp
    · rw [Finset.mem_singleton] at hj
      subst hj
      simp
  have hS2 : (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)).vars ⊆
      ({1,2,3} : Finset ℕ) := by
    intro x hx
    rcases mem_of_mem_union_image_succ
        (vars_polySpatialDerivative_subset (polynomialSpatialDerivative hessianCubeTest)
          {1,2} hS1 hx)
      with h | ⟨j, hj, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      omega
  have hM1 : (momentDrift1 hessianCubeTest).vars ⊆ ({1} : Finset ℕ) :=
    vars_momentDrift1_subset_one hessianCubeTest hF
  have hTransport : (dynkinTransportPolynomial hessianCubeTest).vars ⊆
      ({0,1,2} : Finset ℕ) := by
    unfold dynkinTransportPolynomial
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_of_subset (vars_sub_subset _) hx) with h | h
    · have h1 := hM1 h
      rw [Finset.mem_singleton] at h1
      subst h1
      simp
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
      · rw [vars_X, Finset.mem_singleton] at h'
        subst h'
        simp
      · have h2 := hS1 h'
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
        omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have := hD0 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  · intro x hx
    have := hTransport hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  · intro x hx
    have := hS1 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega
  · intro x hx
    have := hS2 hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega

private theorem norm_scalarDynkinSource_le_hessianCubeBound
    (β σ D K : ℝ) (hβ : 0 ≤ β^2) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (X d : ℝ≥0 → Paper.BrownianSample → ℝ) (μ : Paper.ParisiMeasure)
    (a r : ℝ) (ω : Paper.BrownianSample)
    (hdrift : ‖d r.toNNReal ω‖ ≤ D)
    (hjet : ∀ j, j ≤ 3 →
      ‖parisiSpatialJet β μ (j+1) (a+r) (X r.toNNReal ω)‖ ≤ K)
    (hvars : (momentDrift0 hessianCubeTest).vars ⊆ {0,1,2,3} ∧
      (dynkinTransportPolynomial hessianCubeTest).vars ⊆ {0,1,2,3} ∧
      (polynomialSpatialDerivative hessianCubeTest).vars ⊆ {0,1,2,3} ∧
      (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)).vars ⊆
        {0,1,2,3}) :
    ‖scalarDynkinSource X d β σ μ hessianCubeTest a r ω‖ ≤
      β^2 * (hessianCubePolyBound K (momentDrift0 hessianCubeTest) +
        hessianCubePolyBound K (dynkinTransportPolynomial hessianCubeTest)) +
        D * hessianCubePolyBound K (polynomialSpatialDerivative hessianCubeTest) +
        |(σ^2-β^2)/2| *
          hessianCubePolyBound K
            (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)) := by
  let W0 := hessianCubePolyBound K (momentDrift0 hessianCubeTest)
  let W1 := hessianCubePolyBound K (dynkinTransportPolynomial hessianCubeTest)
  let W2 := hessianCubePolyBound K (polynomialSpatialDerivative hessianCubeTest)
  let W3 := hessianCubePolyBound K
    (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest))
  have hW0 : 0 ≤ W0 := hessianCubePolyBound_nonneg K hK _
  have hW1 : 0 ≤ W1 := hessianCubePolyBound_nonneg K hK _
  have hW2 : 0 ≤ W2 := hessianCubePolyBound_nonneg K hK _
  have hW3 : 0 ≤ W3 := hessianCubePolyBound_nonneg K hK _
  have hfield0 : ‖scalarDynkinField X β μ (momentDrift0 hessianCubeTest) a r ω‖ ≤ W0 :=
    norm_polynomialJetField_le_hessianCubePolyBound β μ K hK _ (a+r)
      (X r.toNNReal ω) hjet hvars.1
  have hfield1 : ‖scalarDynkinField X β μ (dynkinTransportPolynomial hessianCubeTest) a r ω‖ ≤ W1 :=
    norm_polynomialJetField_le_hessianCubePolyBound β μ K hK _ (a+r)
      (X r.toNNReal ω) hjet hvars.2.1
  have hfield2 : ‖scalarDynkinField X β μ (polynomialSpatialDerivative hessianCubeTest) a r ω‖ ≤ W2 :=
    norm_polynomialJetField_le_hessianCubePolyBound β μ K hK _ (a+r)
      (X r.toNNReal ω) hjet hvars.2.2.1
  have hfield3 : ‖scalarDynkinField X β μ
      (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)) a r ω‖ ≤ W3 :=
    norm_polynomialJetField_le_hessianCubePolyBound β μ K hK _ (a+r)
      (X r.toNNReal ω) hjet hvars.2.2.2
  unfold scalarDynkinSource
  have hinner :
      ‖scalarDynkinField X β μ (momentDrift0 hessianCubeTest) a r ω +
        parisiCDF μ (a+r) * scalarDynkinField X β μ
          (dynkinTransportPolynomial hessianCubeTest) a r ω‖ ≤ W0 + W1 := by
    apply (norm_add_le _ _).trans
    apply add_le_add hfield0
    rw [norm_mul, Real.norm_of_nonneg (parisiCDF_nonneg μ (a+r))]
    exact (mul_le_mul (parisiCDF_le_one μ (a+r)) hfield1 (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hfirst : ‖β^2 *
      (scalarDynkinField X β μ (momentDrift0 hessianCubeTest) a r ω +
        parisiCDF μ (a+r) * scalarDynkinField X β μ
          (dynkinTransportPolynomial hessianCubeTest) a r ω)‖ ≤ β^2 * (W0+W1) := by
    rw [norm_mul, Real.norm_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hinner hβ
  have hsecond : ‖d r.toNNReal ω * scalarDynkinField X β μ
      (polynomialSpatialDerivative hessianCubeTest) a r ω‖ ≤ D*W2 := by
    rw [norm_mul]
    exact mul_le_mul hdrift hfield2 (norm_nonneg _) hD
  have hthird : ‖((σ^2-β^2)/2) * scalarDynkinField X β μ
      (polynomialSpatialDerivative (polynomialSpatialDerivative hessianCubeTest)) a r ω‖ ≤
        |(σ^2-β^2)/2| * W3 := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hfield3 (abs_nonneg _)
  calc
    _ ≤ β^2*(W0+W1) + D*W2 + |(σ^2-β^2)/2| * W3 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)
      · exact hthird
    _ = _ := rfl

private theorem hessianCubeMoment_eq_actual
    (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (a r : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) (1-a)) :
    scalarDynkinMoment Paper.canonicalBrownianMeasure
      (Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal)
      β μ hessianCubeTest a r = SKUpper.actualScalarCurvatureB (β^2) μ (a+r) := by
  let v : ℝ → ℝ → ℝ := fun t x => parisiGradient β μ (t,x)
  have htime :
      ((a.toNNReal + r.toNNReal : ℝ≥0) : ℝ) = a+r := by
    simp only [NNReal.coe_add, Real.coe_toNNReal a ha.1, Real.coe_toNNReal r hr.1]
  have hsum : a+r ≤ 1 := by linarith [hr.2]
  have hstate (ω : Paper.BrownianSample) :
      Paper.canonicalParisiShiftState β 0 μ v (continuous_parisiGradient β μ)
        (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal r.toNNReal ω =
      optimalStateReal β μ ω (a+r) := by
    change Paper.canonicalParisiItoState β 0 μ v (continuous_parisiGradient β μ)
      (fun t x => norm_parisiGradient_le_one β μ (t,x))
      (lipschitzWith_parisiGradient_all β μ) (a.toNNReal + r.toNNReal) ω = _
    rw [Paper.canonicalParisiItoState_eq β 0 μ v (continuous_parisiGradient β μ)
      (fun t x => norm_parisiGradient_le_one β μ (t,x))
      (lipschitzWith_parisiGradient_all β μ) (by rw [htime]; exact hsum)]
    rw [htime]
    rfl
  unfold scalarDynkinMoment scalarDynkinField SKUpper.actualScalarCurvatureB
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    simp only [hessianCubeTest, polynomialJetField, map_pow, eval_X, Nat.reduceAdd,
      FRSB.C_eq_hessian, FRSB.parisiSpatialJet_two]
    rw [hstate ω]
    simp only [Real.sqrt_sq_eq_abs, abs_of_pos hβ]

private theorem hessianCubeSource_shift
    (β : ℝ) (μ : Paper.ParisiMeasure) (a r : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) (1-a)) :
    (∫ ω, scalarDynkinSource
      (Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal)
      (Paper.canonicalParisiShiftDrift β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal)
      β β μ hessianCubeTest a r ω ∂Paper.canonicalBrownianMeasure) =
    ∫ ω, scalarDynkinSource
      (Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) 0)
      (Paper.canonicalParisiShiftDrift β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) 0)
      β β μ hessianCubeTest 0 (a+r) ω ∂Paper.canonicalBrownianMeasure := by
  have htime : a.toNNReal + r.toNNReal = (a+r).toNNReal := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, Real.coe_toNNReal a ha.1, Real.coe_toNNReal r hr.1,
      Real.coe_toNNReal (a+r) (add_nonneg ha.1 hr.1)]
  have hstate (ω : Paper.BrownianSample) :
      Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal r.toNNReal ω =
      Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) 0 (a+r).toNNReal ω := by
    unfold Paper.canonicalParisiShiftState
    rw [htime]
    simp only [zero_add]
  have hdrift (ω : Paper.BrownianSample) :
      Paper.canonicalParisiShiftDrift β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) a.toNNReal r.toNNReal ω =
      Paper.canonicalParisiShiftDrift β 0 μ (fun t x => parisiGradient β μ (t,x))
        (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
        (lipschitzWith_parisiGradient_all β μ) 0 (a+r).toNNReal ω := by
    unfold Paper.canonicalParisiShiftDrift
    rw [htime]
    simp only [zero_add]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    simp only [scalarDynkinSource, scalarDynkinField, polynomialJetField, zero_add]
    rw [hstate ω, hdrift ω]

private theorem hessianCube_source_intervalIntegrable (β : ℝ) (_hβ : 0 < β)
    (μ : Paper.ParisiMeasure) (l r : ℝ) :
    IntervalIntegrable (fun t => ∫ ω, scalarDynkinSource
      (Paper.canonicalParisiShiftState β 0 μ (fun s x => parisiGradient β μ (s,x))
        (continuous_parisiGradient β μ) (fun s x => norm_parisiGradient_le_one β μ (s,x))
        (lipschitzWith_parisiGradient_all β μ) 0)
      (Paper.canonicalParisiShiftDrift β 0 μ (fun s x => parisiGradient β μ (s,x))
        (continuous_parisiGradient β μ) (fun s x => norm_parisiGradient_le_one β μ (s,x))
        (lipschitzWith_parisiGradient_all β μ) 0)
      β β μ hessianCubeTest 0 t ω ∂Paper.canonicalBrownianMeasure) volume l r :=
  scalarDynkinSource_expected_intervalIntegrable
    (Paper.boundedDriftItoCharacteristics_canonicalParisiShift β 0 μ
      (fun s x => parisiGradient β μ (s,x))
      (continuous_parisiGradient β μ) (fun s x => norm_parisiGradient_le_one β μ (s,x))
      (lipschitzWith_parisiGradient_all β μ) 0) β μ hessianCubeTest 0 l r

private theorem hessianCube_tail_identity
    (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    SKUpper.actualScalarCurvatureB (β^2) μ 1 - SKUpper.actualScalarCurvatureB (β^2) μ a =
      ∫ t in a..1,
        (∫ ω, scalarDynkinSource
          (Paper.canonicalParisiShiftState β 0 μ (fun t x => parisiGradient β μ (t,x))
            (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
            (lipschitzWith_parisiGradient_all β μ) 0)
          (Paper.canonicalParisiShiftDrift β 0 μ (fun t x => parisiGradient β μ (t,x))
            (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
            (lipschitzWith_parisiGradient_all β μ) 0)
          β β μ hessianCubeTest 0 t ω ∂Paper.canonicalBrownianMeasure) := by
  let v : ℝ → ℝ → ℝ := fun t x => parisiGradient β μ (t,x)
  let S : ℝ → ℝ := fun t => ∫ ω, scalarDynkinSource
    (Paper.canonicalParisiShiftState β 0 μ v (continuous_parisiGradient β μ)
      (fun t x => norm_parisiGradient_le_one β μ (t,x)) (lipschitzWith_parisiGradient_all β μ) 0)
    (Paper.canonicalParisiShiftDrift β 0 μ v (continuous_parisiGradient β μ)
      (fun t x => norm_parisiGradient_le_one β μ (t,x)) (lipschitzWith_parisiGradient_all β μ) 0)
    β β μ hessianCubeTest 0 t ω ∂Paper.canonicalBrownianMeasure
  let aN := a.toNNReal
  let Xa := Paper.canonicalParisiShiftState β 0 μ v (continuous_parisiGradient β μ)
    (fun t x => norm_parisiGradient_le_one β μ (t,x)) (lipschitzWith_parisiGradient_all β μ) aN
  let da := Paper.canonicalParisiShiftDrift β 0 μ v (continuous_parisiGradient β μ)
    (fun t x => norm_parisiGradient_le_one β μ (t,x)) (lipschitzWith_parisiGradient_all β μ) aN
  have hca := Paper.boundedDriftItoCharacteristics_canonicalParisiShift β 0 μ v
    (continuous_parisiGradient β μ) (fun t x => norm_parisiGradient_le_one β μ (t,x))
    (lipschitzWith_parisiGradient_all β μ) aN
  have htail := scalarDynkin_tail hca β hβ.ne' μ hessianCubeTest a ha
  have hmoment0 : scalarDynkinMoment Paper.canonicalBrownianMeasure Xa β μ
      hessianCubeTest a 0 = SKUpper.actualScalarCurvatureB (β^2) μ a := by
    simpa only [add_zero] using hessianCubeMoment_eq_actual β hβ μ a 0 ha
      ⟨le_rfl, by linarith [ha.2]⟩
  have hmoment1 : scalarDynkinMoment Paper.canonicalBrownianMeasure Xa β μ
      hessianCubeTest a (1-a) = SKUpper.actualScalarCurvatureB (β^2) μ 1 := by
    have hh := hessianCubeMoment_eq_actual β hβ μ a (1-a) ha
      ⟨sub_nonneg.mpr ha.2, le_rfl⟩
    simpa only [add_sub_cancel] using hh
  have hshift : ∀ r ∈ Icc (0 : ℝ) (1-a),
      ∫ ω, scalarDynkinSource Xa da β β μ hessianCubeTest a r ω
        ∂Paper.canonicalBrownianMeasure = S (a+r) := by
    intro r hr
    exact hessianCubeSource_shift β μ a r ha hr
  have hS_interval : ∀ l r, IntervalIntegrable S volume l r :=
    fun l r => hessianCube_source_intervalIntegrable β hβ μ l r
  have hchange : (∫ r in (0 : ℝ)..(1-a), S (a+r)) = ∫ t in a..1, S t := by
    rw [intervalIntegral.integral_comp_add_left]
    simp only [add_zero, add_sub_cancel]
  have hcongr : (∫ r in (0 : ℝ)..(1-a), ∫ ω, scalarDynkinSource Xa da β β μ hessianCubeTest a r ω
      ∂Paper.canonicalBrownianMeasure) = ∫ r in (0 : ℝ)..(1-a), S (a+r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) (1-a) := by
      simpa only [Set.uIcc_of_le (sub_nonneg.mpr ha.2)] using hr
    exact hshift r hr'
  rw [hmoment1, hmoment0] at htail
  exact htail.trans (hcongr.trans hchange)

private theorem hessianCube_uniformSourceBound
    (β : ℝ) (hβ : 1 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ (μ : Paper.ParisiMeasure)
      (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖∫ ω, scalarDynkinSource
        (Paper.canonicalParisiShiftState (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Real.sqrt d) (Real.sqrt d) μ hessianCubeTest 0 t ω
        ∂Paper.canonicalBrownianMeasure‖ ≤ C := by
  obtain ⟨K, hK, hbound⟩ := HexagonPaper.currentScalarFiniteJetNormBound β
    (by linarith) 4
  let W0 := hessianCubePolyBound K (momentDrift0 hessianCubeTest)
  let W1 := hessianCubePolyBound K (dynkinTransportPolynomial hessianCubeTest)
  let W2 := hessianCubePolyBound K (polynomialSpatialDerivative hessianCubeTest)
  let C := β^2 * (W0 + W1 + W2)
  have hK0 : 0 ≤ K := by linarith
  have hvars := hessianCube_source_polynomial_vars
  have hW0 : 0 ≤ W0 := hessianCubePolyBound_nonneg K hK0 _
  have hW1 : 0 ≤ W1 := hessianCubePolyBound_nonneg K hK0 _
  have hW2 : 0 ≤ W2 := hessianCubePolyBound_nonneg K hK0 _
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg β) (add_nonneg (add_nonneg hW0 hW1) hW2)
  refine ⟨C, hC, ?_⟩
  intro d hd μ t ht
  have hdnonneg : 0 ≤ d := (by positivity : (0:ℝ) ≤ β^2/2).trans hd.1
  have hdle : d ≤ β^2 := hd.2
  have hcoeff : (Real.sqrt d)^2 = d := Real.sq_sqrt hdnonneg
  have hD (s : ℝ) (ω : Paper.BrownianSample) :
      ‖Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
          (fun u x => parisiGradient (Real.sqrt d) μ (u,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun u x => norm_parisiGradient_le_one (Real.sqrt d) μ (u,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0 s.toNNReal ω‖ ≤ d := by
    have hh := Paper.norm_canonicalParisiShiftDrift_le (Real.sqrt d) 0 μ
      (fun u x => parisiGradient (Real.sqrt d) μ (u,x))
      (continuous_parisiGradient (Real.sqrt d) μ)
      (fun u x => norm_parisiGradient_le_one (Real.sqrt d) μ (u,x))
      (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0 s.toNNReal ω
    simpa only [hcoeff] using hh
  have hpoint (ω : Paper.BrownianSample) :
      ‖scalarDynkinSource
        (Paper.canonicalParisiShiftState (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Real.sqrt d) (Real.sqrt d) μ hessianCubeTest 0 t ω‖ ≤ C := by
    have hsrc := norm_scalarDynkinSource_le_hessianCubeBound (Real.sqrt d) (Real.sqrt d) d K
      (sq_nonneg (Real.sqrt d)) hdnonneg hK0
      (Paper.canonicalParisiShiftState (Real.sqrt d) 0 μ
        (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
        (continuous_parisiGradient (Real.sqrt d) μ)
        (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
        (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
      (Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
        (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
        (continuous_parisiGradient (Real.sqrt d) μ)
        (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
        (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
      μ 0 t ω (hD t ω) (fun j hj => (norm_parisiSpatialJet_succ_le (Real.sqrt d) μ j (0 + t) _).trans
        (hbound d hd μ j (by omega)))
      hvars
    have hW : d*(W0+W1) + d*W2 ≤ C := by
      have hmul := mul_le_mul_of_nonneg_right hdle (add_nonneg (add_nonneg hW0 hW1) hW2)
      calc d*(W0+W1) + d*W2 = d*(W0+W1+W2) := by ring
        _ ≤ β^2*(W0+W1+W2) := hmul
    have hsrc' := hsrc
    simp only [hcoeff, sub_self, zero_div, abs_zero, zero_mul, add_zero] at hsrc'
    exact hsrc'.trans hW
  have hIntegral :
      ‖∫ ω, scalarDynkinSource
        (Paper.canonicalParisiShiftState (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
          (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
          (continuous_parisiGradient (Real.sqrt d) μ)
          (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
          (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
        (Real.sqrt d) (Real.sqrt d) μ hessianCubeTest 0 t ω
        ∂Paper.canonicalBrownianMeasure‖ ≤ C := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ:=Paper.canonicalBrownianMeasure) (C:=C)
        (Filter.Eventually.of_forall hpoint)
  exact hIntegral

private theorem lipschitzOnWith_of_tail {S B : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ l r, IntervalIntegrable S volume l r)
    (hSb : ∀ t ∈ Icc (0 : ℝ) 1, ‖S t‖ ≤ C)
    (key : ∀ a ∈ Icc (0 : ℝ) 1, B 1 - B a = ∫ t in a..1, S t) :
    LipschitzOnWith ⟨C, hC⟩ B (Icc (0 : ℝ) 1) := by
  refine (lipschitzOnWith_iff_dist_le_mul).mpr ?_
  intro x hx y hy
  change dist (B x) (B y) ≤ C * dist x y
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : B 1 - B x = ∫ t in x..1, S t := key x hx
  have h2 : B 1 - B y = ∫ t in y..1, S t := key y hy
  have hsplit : (∫ t in y..x, S t) + (∫ t in x..1, S t) = ∫ t in y..1, S t :=
    intervalIntegral.integral_add_adjacent_intervals (hS y x) (hS x 1)
  have hdiff : B x - B y = ∫ t in y..x, S t := by linarith
  have hsubset : Set.uIoc y x ⊆ Icc (0 : ℝ) 1 :=
    Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hy hx)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := S) (a := y) (b := x) (C := C) (fun t ht => hSb t (hsubset ht))
  rw [hdiff, ← Real.norm_eq_abs]
  exact hnorm

public theorem main : SKUpper.ActualCurvatureActualSpeedJetsStatement →
    SKUpper.ActualCurvatureHessianCubeLipschitzStatement := by
  intro _hspeed β hβ
  obtain ⟨C, hC, hsrc⟩ := hessianCube_uniformSourceBound β hβ
  refine ⟨⟨C, hC⟩, fun d hd μ => ?_⟩
  have hβpos : 0 < β := by linarith
  have hβsq : 0 < β^2 := pow_pos hβpos 2
  have hdpos : 0 < d := lt_of_lt_of_le (by linarith) hd.1
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
  refine lipschitzOnWith_of_tail (S := fun t => ∫ ω, scalarDynkinSource
      (Paper.canonicalParisiShiftState (Real.sqrt d) 0 μ
        (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
        (continuous_parisiGradient (Real.sqrt d) μ)
        (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
        (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
      (Paper.canonicalParisiShiftDrift (Real.sqrt d) 0 μ
        (fun s x => parisiGradient (Real.sqrt d) μ (s,x))
        (continuous_parisiGradient (Real.sqrt d) μ)
        (fun s x => norm_parisiGradient_le_one (Real.sqrt d) μ (s,x))
        (lipschitzWith_parisiGradient_all (Real.sqrt d) μ) 0)
      (Real.sqrt d) (Real.sqrt d) μ hessianCubeTest 0 t ω ∂Paper.canonicalBrownianMeasure)
    hC (fun l r => hessianCube_source_intervalIntegrable (Real.sqrt d) hsqrt μ l r)
    (fun t ht => hsrc d hd μ t ht) ?_
  intro a ha
  have h := hessianCube_tail_identity (Real.sqrt d) hsqrt μ a ha
  rw [hsq] at h
  exact h

end SKUpper.W.K_IV_3_1c_8ec42afa1803
