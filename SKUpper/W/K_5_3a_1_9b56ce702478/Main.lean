module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Native.Moments
public import SKUpper.Native.Interpolation
public import SKUpper.Statements.II.WeightedPlantedVarianceParts

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped BigOperators NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 128

private def residualEnergy {n : ℕ} (H : Field n →L[ℝ] Field n)
    (m : Field n) (σ : Configuration n) : ℝ :=
  let v := spinVector σ - m
  inner ℝ v (H v)

private theorem residualEnergy_bound {n : ℕ} (H : Field n →L[ℝ] Field n)
    (m : Field n) (σ : Configuration n) (hH : ‖H‖ ≤ (n : ℝ))
    (hm : ‖m‖ ≤ Real.sqrt n) :
    ‖residualEnergy H m σ‖ ≤ (n : ℝ) * (2 * Real.sqrt n)^2 := by
  let v := spinVector σ - m
  have hv : ‖v‖ ≤ 2 * Real.sqrt n := (norm_sub_le _ _).trans (by
    rw [norm_spinVector]
    linarith)
  change ‖inner ℝ v (H v)‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖v‖ * ‖H v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * ((n : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((H.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _))) (norm_nonneg _)
    _ = (n : ℝ) * ‖v‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity)

private theorem tendsto_residualEnergy {n : ℕ}
    {H : ℕ → Field n →L[ℝ] Field n} {H₀ : Field n →L[ℝ] Field n}
    {m : ℕ → Field n} {m₀ : Field n}
    (hH : Tendsto H atTop (𝓝 H₀)) (hm : Tendsto m atTop (𝓝 m₀)) (σ : Configuration n) :
    Tendsto (fun j => residualEnergy (H j) (m j) σ) atTop
      (𝓝 (residualEnergy H₀ m₀ σ)) := by
  let Q : (Field n →L[ℝ] Field n) × Field n → ℝ := fun w => residualEnergy w.1 w.2 σ
  have hv : Continuous (fun w : (Field n →L[ℝ] Field n) × Field n => spinVector σ - w.2) :=
    continuous_const.sub continuous_snd
  have hQ : Continuous Q := hv.inner (continuous_fst.clm_apply hv)
  change Tendsto (Q ∘ fun j => (H j, m j)) atTop (𝓝 (Q (H₀, m₀)))
  exact (hQ.tendsto (H₀, m₀)).comp (hH.prodMk_nhds hm)

private def finiteResidualEnergy {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (q : Level) (z : VectorMarkedSample n) : ℝ :=
  let x := vectorFiniteState s β t ht (q : ℝ).toNNReal z.1
  residualEnergy (vectorFiniteTailHessian s β t q z.1.1 x)
    (vectorFiniteTailGradient s β t q z.1.1 x) z.2

private def historyResidualEnergy {n k : ℕ} (s : RSBScheme k) (β t : ℝ) (i : ℕ)
    (z : FiniteHistory (VectorState n) (k+2) × Configuration n) : ℝ :=
  vectorSpinHessianEnergy s β t (k+2-i) z.2 (z.1 (Fin.ofNat (k+3) i))

private theorem measurable_historyResidualEnergy {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (i : ℕ) : Measurable (historyResidualEnergy (n := n) s β t i) :=
  measurable_from_prod_countable_left fun σ =>
    ((continuous_vectorSpinHessianEnergy s β t (k+2-i) σ).comp
      (continuous_apply (Fin.ofNat (k+3) i))).measurable

private theorem finiteResidualEnergy_at_node {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (i : ℕ) (hi : i ≤ k+2) (z : VectorMarkedSample n) :
    finiteResidualEnergy s β t ht ⟨s.q i, s.q_nonneg hi, s.q_le_one hi⟩ z =
      historyResidualEnergy s β t i (vectorFiniteHistory s β t ht (k+2) z.1, z.2) := by
  have hindex : (Fin.ofNat (k+3) i).val = i := by
    simp only [Fin.ofNat_eq_cast, Fin.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  unfold finiteResidualEnergy
  dsimp only
  rw [vectorFiniteTailGradient_at_node s β t i hi]
  unfold vectorFiniteTailHessian
  rw [vectorTailRecursion_at_node s β t i hi]
  simp only [historyResidualEnergy, vectorFiniteHistory, historySample, hindex]
  rfl

private theorem integral_finiteResidualEnergy_at_node {n k : ℕ} (s : RSBScheme k)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (i : ℕ) (hi : i ≤ k+2) :
    (∫ z : VectorMarkedSample n,
      finiteResidualEnergy s β t ht.le ⟨s.q i, s.q_nonneg hi, s.q_le_one hi⟩ z
      ∂vectorFiniteSpinPathLaw s β t a ht.le) =
    ∫ p : VectorGaussianSpace n k × Configuration n,
      (vectorFieldHessianMatrix s β t i (vectorEuclideanStateLinear s β t i p.1) *
        vectorSpinCovariance s β t i (vectorEuclideanStateLinear s β t i p.1)).trace
      ∂vectorEuclideanJointLaw s β t a := by
  let G := historyResidualEnergy (n := n) s β t i
  have hG : Measurable G := measurable_historyResidualEnergy s β t i
  simp_rw [finiteResidualEnergy_at_node s β t ht.le i hi]
  rw [integral_vectorFiniteSpinPathLaw_history s β t a hβ ht G hG,
    ← integral_vectorEuclideanJointLaw_history s β t a G hG,
    ← integral_vectorSpinHessianEnergy_eq_trace s β t a i hi]
  apply integral_congr_ae
  exact .of_forall fun p => by
    dsimp only [G, historyResidualEnergy]
    rw [vectorEuclideanStateLinear_apply]
    rfl

private theorem finite_grid_variance_le {n : ℕ} (hn : 0 < n)
    (hfinite : PlantedFiniteNativeStatement) (μ : Paper.ParisiMeasure) (a β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ scalarFloor a)
    (κ : Level → ℝ) (hκ : Measurable κ) (j : ℕ) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let P := vectorFiniteSpinPathLaw (n := n) s β t a ht.le
    let round := Paper.parisiGridRound (vectorDyadicIndex j)
    variance (vectorDyadicWeightedOverlapScore μ a β t ht.le κ j) P ≤
      (∫ q, κ (round q)^2 *
        (∫ z, finiteResidualEnergy s β t ht.le (round q) z ∂P) ∂parisiFreeMeasure μ a) /
          (n : ℝ)^2 := by
  dsimp only
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let P := vectorFiniteSpinPathLaw (n := n) s β t a ht.le
  let F := fun q : Level => κ q ^ 2 * ∫ z, finiteResidualEnergy s β t ht.le q z ∂P
  have hs : a ≤ s.m 1 := parisiGridRSBScheme_floor μ a hμ _
  have hq : s.q 1 = 0 := Paper.parisiGridSchemeOverlap_one _
  have hmap : (parisiFreeMeasure μ a).map (Paper.parisiGridRound (vectorDyadicIndex j)) =
      vectorProfileFreeMeasure s a := by
    rw [parisiFreeMeasure_grid_map μ a ha hμ _,
      vectorProfileFreeMeasure_eq_actual_free s a ha.1 hs hq, FRSB.parisiSchemeMeasure_grid_eq]
  have hgrid : (∫ q, F q ∂vectorProfileFreeMeasure s a) =
      ∫ q, F (Paper.parisiGridRound (vectorDyadicIndex j) q) ∂parisiFreeMeasure μ a := by
    have hF := (integrable_vectorProfileFreeMeasure s a F).aestronglyMeasurable
    rw [← hmap] at hF ⊢
    exact integral_map (Paper.measurable_parisiGridRound _).aemeasurable hF
  change _ ≤ (∫ q, F (Paper.parisiGridRound (vectorDyadicIndex j) q)
    ∂parisiFreeMeasure μ a) / (n : ℝ)^2
  rw [variance_vectorDyadicWeightedOverlapScore_eq_posterior μ a β t hβ ht ha hμ κ hκ j,
    ← hgrid, integral_vectorProfileFreeMeasure s a hs]
  have h := hfinite hn s β t a hβ ht hq hs (fun q => κ (projIcc 0 1 zero_le_one q))
  refine h.trans_eq (congrArg (fun x : ℝ => x / (n : ℝ)^2) ?_)
  apply Finset.sum_congr rfl
  intro i _
  have hi : vectorPosteriorFeatureTime i ≤ (vectorDyadicIndex j + 1) + 2 := by
    cases i <;> dsimp [vectorPosteriorFeatureTime] <;> omega
  have hkernel : vectorPosteriorFeatureKernel s (fun q => κ (projIcc 0 1 zero_le_one q)) i =
      κ (vectorProfileAtom s i) := by
    change κ (projIcc 0 1 zero_le_one (vectorProfileAtom s i : ℝ)) = _
    rw [projIcc_of_mem zero_le_one (vectorProfileAtom s i).property]
  have henergy := integral_finiteResidualEnergy_at_node (n := n) s β t a hβ ht _ hi
  change (∫ z, finiteResidualEnergy s β t ht.le (vectorProfileAtom s i) z ∂P) = _ at henergy
  rw [hkernel]
  dsimp only [F]
  rw [henergy, mul_assoc]

private def measureResidualEnergy (D : Trial) (q : Level) (z : Sample D) : ℝ :=
  residualEnergy
    (vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1)
    (spinMean D q z.1) z.2

private theorem tendsto_integral_residualEnergy (D : Trial) (q : Level) :
    Tendsto (fun j =>
      let s := Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)
      ∫ z : Sample D, finiteResidualEnergy s D.β (oldTime D) (oldTimeBound D)
        (Paper.parisiGridRound (vectorDyadicIndex j) q) z
        ∂vectorFiniteSpinPathLaw s D.β (oldTime D) D.s (oldTimeBound D))
      atTop (𝓝 (∫ z, measureResidualEnergy D q z ∂physicalLaw D)) := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTimeBound D
  let s := fun j => Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let r := fun j => Paper.parisiGridRound (vectorDyadicIndex j) q
  let F (j : ℕ) : Sample D → ℝ := finiteResidualEnergy (s j) D.β t ht (r j)
  have hF (j : ℕ) : Measurable (F j) := by
    let i := vectorDyadicTimeIndex q j
    have hi : i ≤ (vectorDyadicIndex j + 1) + 2 :=
      (vectorDyadicTimeIndex_le q j).trans (by omega)
    have hr : (⟨(s j).q i, (s j).q_nonneg hi, (s j).q_le_one hi⟩ : Level) = r j :=
      Subtype.ext (vectorDyadicTimeIndex_node μ q j)
    change Measurable (fun z : Sample D => finiteResidualEnergy (s j) D.β t ht (r j) z)
    rw [← hr]
    simp_rw [finiteResidualEnergy_at_node (s j) D.β t ht i hi]
    exact (measurable_historyResidualEnergy (s j) D.β t i).comp
      (((measurable_vectorFiniteHistory (s j) D.β t ht _).comp measurable_fst).prodMk measurable_snd)
  have hlim (z : Sample D) : Tendsto (fun j => F j z) atTop (𝓝 (measureResidualEnergy D q z)) := by
    have hFj (j : ℕ) : F j z = residualEnergy
        (vectorDyadicMovingHessian μ D.β t ht q j z.1)
        (vectorDyadicSpinMean μ D.β t ht q j z.1) z.2 := by
      simp only [F, finiteResidualEnergy, vectorDyadicMovingHessian, vectorDyadicSpinMean,
        vectorDyadicTailGradient, vectorDyadicState, vectorDyadicTime, s, r]
    simp_rw [hFj]
    have hH := tendsto_vectorDyadicMovingHessian μ D.β t ht q z.1
    have hm := tendsto_vectorDyadicSpinMean μ D.β t ht q z.1
    have h := tendsto_residualEnergy hH hm z.2
    simpa only [measureResidualEnergy, vectorMeasureHessianProcess, spinMean, μ, t, ht] using h
  apply tendsto_integral_vectorDyadicSpinPathLaw_bounded μ D.β t D.s ht F (measureResidualEnergy D q)
    ((D.N : ℝ) * (2 * Real.sqrt D.N)^2) (by positivity) hF
  · exact measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr hlim)
  · intro j z
    exact residualEnergy_bound _ _ _
      (norm_vectorFiniteTailHessian_le (s j) D.β t (r j) z.1.1 _)
      (norm_vectorFiniteTailGradient_le (s j) D.β t (r j) z.1.1 _)
  · intro z
    exact residualEnergy_bound _ _ _
      (norm_vectorMeasureHessianProcess_le μ D.β t ht q z.1)
      (norm_vectorMeasureGradient_le μ D.β t ht q z.1.1 _)
  · exact fun sample σ => hlim (sample, σ)

private theorem condExp_centered_product {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X Y U V C : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hUm : StronglyMeasurable[m] U) (hVm : StronglyMeasurable[m] V)
    (hXU : P[X | m] =ᵐ[P] U) (hYV : P[Y | m] =ᵐ[P] V)
    (hXY : P[X * Y | m] =ᵐ[P] C + U * V) :
    P[(X-U) * (Y-V) | m] =ᵐ[P] C := by
  rw [show (X-U) * (Y-V) = X*Y - X*V - U*Y + U*V by ring]
  have h₁ := hX.integrable_mul hY
  have h₂ := hX.integrable_mul hV
  have h₃ := hU.integrable_mul hY
  have h₄ := hU.integrable_mul hV
  have hUV := condExp_of_stronglyMeasurable hm (hUm.mul hVm) h₄
  filter_upwards [condExp_add ((h₁.sub h₂).sub h₃) h₄ m,
    condExp_sub (h₁.sub h₂) h₃ m, condExp_sub h₁ h₂ m,
    condExp_mul_of_stronglyMeasurable_right (m := m) hVm h₂ (hX.integrable one_le_two),
    condExp_mul_of_stronglyMeasurable_left (m := m) hUm h₃ (hY.integrable one_le_two),
    hXU, hYV, hXY] with z ha hb hc hd he hx hy hxy
  rw [ha]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hb, hc, hd, he, hx, hy, hxy, hUV]
  ring

private theorem integral_measureResidualEnergy_eq_trace (D : Trial) (q : Level)
    (hprob : IsProbabilityMeasure (physicalLaw D))
    (hcond : SpinMomentsBracketsConditionalMomentsStatement) (hD : MomentTrial D) :
    (∫ z, measureResidualEnergy D q z ∂physicalLaw D) =
      ∫ z, (spinHessian D q z.1 * spinCovariance D q z.1).trace ∂physicalLaw D := by
  let P := physicalLaw D
  let m₀ : MeasurableSpace (Sample D) := inferInstance
  let m := brownianPast D q
  let : MeasurableSpace (Sample D) := m₀
  let : IsProbabilityMeasure P := hprob
  have hm : m ≤ m₀ := vectorSpinPast_le D.N _
  let X (i : Fin D.N) (z : Sample D) := Paper.spinSign (z.2 i)
  let U (i : Fin D.N) (z : Sample D) := spinMean D q z.1 i
  let C (i j : Fin D.N) (z : Sample D) := spinCovariance D q z.1 i j
  let H (i j : Fin D.N) (z : Sample D) := spinHessian D q z.1 i j
  have hX (i : Fin D.N) : MemLp (X i) 2 P :=
    MemLp.of_bound ((measurable_of_finite (fun σ : Configuration D.N =>
      Paper.spinSign (σ i))).comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun z => by simp [X, Real.norm_eq_abs, Paper.abs_spinSign])
  have hUm (i : Fin D.N) : Measurable[m] (U i) :=
    adapted_vectorMeasureSpinMean_joint D.profile.val D.β (oldTime D) (oldTimeBound D) q i
  have hU (i : Fin D.N) : MemLp (U i) 2 P :=
    MemLp.of_bound ((hUm i).mono hm le_rfl).aestronglyMeasurable 1
      (.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact vectorMeasureSpinMean_component_bound D.profile.val D.β (oldTime D)
          (oldTimeBound D) q z.1 i)
  have hHm (i j : Fin D.N) : Measurable[m] (H i j) :=
    (show Continuous (fun A : Field D.N →L[ℝ] Field D.N =>
      (A (EuclideanSpace.single j 1)) i) from by fun_prop).measurable.comp
      ((adapted_vectorMeasureHessianProcess D.profile.val D.β (oldTime D)
        (oldTimeBound D) q).comp (comap_measurable Prod.fst))
  have hHb (i j : Fin D.N) (z : Sample D) : ‖H i j z‖ ≤ (D.N : ℝ) := by
    let A := vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
    exact (PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i).trans
      ((by simpa only [PiLp.norm_single, norm_one, mul_one] using
        A.le_opNorm (EuclideanSpace.single j 1) : ‖A (EuclideanSpace.single j 1)‖ ≤ ‖A‖).trans
        (norm_vectorMeasureHessianProcess_le D.profile.val D.β (oldTime D)
          (oldTimeBound D) q z.1))
  let T (ij : Fin D.N × Fin D.N) := H ij.1 ij.2 * ((X ij.1 - U ij.1) * (X ij.2 - U ij.2))
  have hT (ij : Fin D.N × Fin D.N) : Integrable (T ij) P :=
    (((hX ij.1).sub (hU ij.1)).integrable_mul ((hX ij.2).sub (hU ij.2))).bdd_mul
      (((hHm ij.1 ij.2).mono hm le_rfl).aestronglyMeasurable) (.of_forall (hHb ij.1 ij.2))
  obtain ⟨hpast, hmoment⟩ := hcond D hD.1 hD.2.2.1
  have hcentered (i j : Fin D.N) :
      P[(X i - U i) * (X j - U j) | m] =ᵐ[P] C i j := by
    have hi := (hmoment q i j).1
    have hj := (hmoment q j i).1
    have hij := (hmoment q i j).2.1
    rw [hpast q] at hi hj hij
    exact condExp_centered_product hm (hX i) (hX j) (hU i) (hU j)
      (hUm i).stronglyMeasurable (hUm j).stronglyMeasurable hi hj hij
  have hpull (ij : Fin D.N × Fin D.N) :
      P[T ij | m] =ᵐ[P] H ij.1 ij.2 * C ij.1 ij.2 :=
    (condExp_mul_of_stronglyMeasurable_left (m := m) (hHm ij.1 ij.2).stronglyMeasurable
      (hT ij) (((hX ij.1).sub (hU ij.1)).integrable_mul ((hX ij.2).sub (hU ij.2)))).trans
        (EventuallyEq.rfl.mul (hcentered ij.1 ij.2))
  have henergy : (∑ ij, T ij) = measureResidualEnergy D q := by
    funext z
    simp only [Finset.sum_apply, Fintype.sum_prod_type, T, Pi.mul_apply, Pi.sub_apply,
      measureResidualEnergy, residualEnergy, euclidean_clm_quadratic_eq_sum,
      PiLp.sub_apply, spinVector]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => (mul_assoc (H i j z) _ _).symm
  calc
    _ = ∫ z, P[∑ ij, T ij | m] z ∂P := by rw [integral_condExp hm, henergy]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [condExp_finsetSum (fun ij _ => hT ij) m, ae_all_iff.mpr hpull]
        with z hsum hterms
      rw [hsum]
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
        Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hterms (i,j)]
      change H i j z * C i j z = H i j z * C j i z
      simp [C, spinCovariance, mul_comm]

private theorem integral_eq_finset_of_compl_null {P : Measure Level} [IsFiniteMeasure P]
    (A : Finset Level) (hA : P (A : Set Level)ᶜ = 0) (g : Level → ℝ) :
    (∫ q, g q ∂P) = ∑ q ∈ A, P.real {q} * g q := by
  have hr : P.restrict (A : Set Level) = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hA)
  calc
    _ = ∫ q in (A : Set Level), g q ∂P := by rw [hr]
    _ = _ := by rw [setIntegral_finset A IntegrableOn.finset]; rfl

private theorem weighted_overlap_variance_le (D : Trial) (hD : MomentTrial D)
    (hcond : SpinMomentsBracketsConditionalMomentsStatement) (hfinite : PlantedFiniteNativeStatement)
    (hprob : IsProbabilityMeasure (physicalLaw D))
    (A : Finset Level) (hA : freeMeasure D (A : Set Level)ᶜ = 0)
    (κ : Level → ℝ) (hκ : Continuous κ) :
    variance (vectorMeasureWeightedOverlapScore (n := D.N) D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D) κ) (physicalLaw D) ≤
        ∫ q, κ q ^ 2 * meanHessianCovariance D q ∂freeMeasure D := by
  let μ := D.profile.val
  let t := oldTime D
  have ht : t < 1 := by unfold t oldTime; linarith [hD.2.2.1]
  have ha : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hβ := D.positiveBeta.ne'
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite μ D.s
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hκ.continuousOn
  have hbound (q : Level) : |κ q| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact hK q (mem_univ q)
  have hK₀ := (abs_nonneg (κ 0)).trans (hbound 0)
  let F := fun j q =>
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let r := Paper.parisiGridRound (vectorDyadicIndex j) q
    κ r ^ 2 * ∫ z : Sample D, finiteResidualEnergy s D.β t ht.le r z
      ∂vectorFiniteSpinPathLaw s D.β t D.s ht.le
  let G := fun q => κ q ^ 2 * ∫ z, measureResidualEnergy D q z ∂physicalLaw D
  have hlim : Tendsto (fun j => ∫ q, F j q ∂freeMeasure D) atTop
      (𝓝 (∫ q, G q ∂freeMeasure D)) := by
    simp only [integral_eq_finset_of_compl_null A hA]
    apply tendsto_finsetSum
    intro q _
    apply Tendsto.const_mul
    exact (((hκ.tendsto q).comp ((Paper.tendsto_parisiGridRound q).comp
      tendsto_vectorDyadicIndex)).pow 2).mul (tendsto_integral_residualEnergy D q)
  have hv := tendsto_variance_vectorDyadicWeightedOverlapScore (n := D.N) μ D.s D.β
    t ht.le ha κ hκ K hK₀ hbound
  have hi := le_of_tendsto_of_tendsto hv (hlim.div_const ((D.N : ℝ)^2))
    (.of_forall fun j => finite_grid_variance_le D.positiveSize hfinite
      μ D.s D.β t hβ ht ha D.profile.property κ hκ.measurable j)
  refine hi.trans_eq ?_
  rw [← integral_div]
  apply integral_congr_ae
  exact .of_forall fun q => by
    dsimp only [G]
    rw [integral_measureResidualEnergy_eq_trace D q hprob hcond hD]
    simp only [meanHessianCovariance, mul_div_assoc]

public theorem weightedPlantedVarianceFinitePosteriorEnergy_of_deps :
    SpinMomentsBracketsStatement → PlantedFiniteNativeStatement → VectorLawNativeStatement →
      WeightedPlantedVarianceFinitePosteriorEnergyStatement := by
  classical
  intro hbracket hfinite hlaw D hD ⟨A, hA⟩ f _ _
  let : IsProbabilityMeasure (physicalLaw D) :=
    hlaw.2.2 (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hAae : ∀ᵐ q ∂freeMeasure D, q ∈ (A : Set Level) := ae_iff.mpr hA
  let fA : C((A : Set Level), ℝ) := ⟨fun q => f q, continuous_of_discreteTopology⟩
  obtain ⟨κ, hκA⟩ := fA.exists_restrict_eq A.finite_toSet.isClosed
  have heq : f =ᵐ[freeMeasure D] κ := by
    filter_upwards [hAae] with q hq
    exact (congrArg (fun g : C((A : Set Level), ℝ) => g ⟨q, hq⟩) hκA).symm
  have hscore : weightedPlantedScore D f = weightedPlantedScore D κ := by
    funext z
    exact integral_congr_ae (heq.mono fun q hq => by simp only [hq])
  have henergy : (∫ q, f q ^ 2 * meanHessianCovariance D q ∂freeMeasure D) =
      ∫ q, κ q ^ 2 * meanHessianCovariance D q ∂freeMeasure D :=
    integral_congr_ae (heq.mono fun q hq => by simp only [hq])
  have hInt (g : Level → ℝ) : Integrable g (freeMeasure D) := by
    have hg : IntegrableOn g (A : Set Level) (freeMeasure D) := IntegrableOn.finset
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hAae] at hg
  let W := vectorMeasureWeightedOverlapScore (n := D.N) D.profile.val D.s D.β
    (oldTime D) (oldTimeBound D) κ
  have hcenter : weightedPlantedScore D κ =
      fun z => 2 * W z - ∫ q, κ q * expectedSelfOverlap D q ∂freeMeasure D := by
    funext z
    change (∫ q, κ q * (2 * spinScore D q z - expectedSelfOverlap D q) ∂freeMeasure D) =
      2 * (∫ q, κ q * spinScore D q z ∂freeMeasure D) -
        ∫ q, κ q * expectedSelfOverlap D q ∂freeMeasure D
    simp_rw [mul_sub, mul_left_comm (κ _) (2 : ℝ)]
    rw [integral_sub (hInt _) (hInt _), integral_const_mul]
  have hW : Measurable W := measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s
    D.β (oldTime D) (oldTimeBound D) κ κ.continuous.measurable
  rw [hscore, henergy, hcenter, variance_sub_const (hW.const_mul 2).aestronglyMeasurable,
    variance_const_mul]
  simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
    mul_le_mul_of_nonneg_left (weighted_overlap_variance_le D hD hbracket.1 hfinite
      inferInstance A hA κ κ.continuous) (by norm_num : (0 : ℝ) ≤ 4)

end SKUpper
