module
public import ShortThermalCovarianceDiff
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

open MeasureTheory Matrix Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 500000 in
theorem conditionalMatrix_posSemidef {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    {A : Ω → Matrix ι ι ℝ} (hi : ∀ i j, Integrable (fun ω => A ω i j) P)
    (hA : ∀ᵐ ω ∂P, (A ω).PosSemidef) :
    ∀ᵐ ω ∂P, (Matrix.of fun i j => P[fun ω => A ω i j | m] ω).PosSemidef := by
  classical
  let B : Ω → Matrix ι ι ℝ := fun ω => Matrix.of fun i j => P[fun ω => A ω i j | m] ω
  have hsym : ∀ᵐ ω ∂P, ∀ i j, B ω i j = B ω j i := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    apply condExp_congr_ae
    filter_upwards [hA] with ω hω
    simpa only [star_trivial] using hω.isHermitian.apply j i
  have quadratic (v : ι → ℝ) : ∀ᵐ ω ∂P, 0 ≤ star v ⬝ᵥ (B ω *ᵥ v) := by
    let F (i j : ι) : Ω → ℝ := (v i*v j) • fun ω => A ω i j
    have hiF (i j : ι) : Integrable (F i j) P := (hi i j).const_mul (v i*v j)
    have hQ (M : Matrix ι ι ℝ) : star v ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, (v i*v j) * M i j := by
      rw [real_matrix_quadratic_eq_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hAq : (0 : Ω → ℝ) ≤ᵐ[P] ∑ i, ∑ j, F i j := by
      filter_upwards [hA] with ω hω
      simpa only [Finset.sum_apply, F, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hQ] using
        hω.dotProduct_mulVec_nonneg v
    have houter := condExp_finsetSum (μ := P) (f := fun i => ∑ j, F i j)
      (s := Finset.univ) (fun i _ => integrable_finsetSum' _ fun j _ => hiF i j) m
    have hinner : ∀ᵐ ω ∂P, ∀ i,
        P[∑ j, F i j | m] ω = ∑ j, P[F i j|m] ω := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [condExp_finsetSum (μ := P) (s := Finset.univ) (fun j _ => hiF i j) m]
        with ω hω
      simpa only [Finset.sum_apply] using hω
    have hcoeff : ∀ᵐ ω ∂P, ∀ i j, P[F i j|m] ω = (v i*v j)*B ω i j := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      filter_upwards [condExp_smul (μ := P) (v i*v j) (fun ω => A ω i j) m] with ω hω
      exact hω
    filter_upwards [condExp_nonneg (m := m) hAq,houter,hinner,hcoeff] with ω hq ho hn hc
    change 0 ≤ P[∑ i, ∑ j, F i j | m] ω at hq
    rw [ho, Finset.sum_apply] at hq
    simp_rw [hn, hc] at hq
    rwa [hQ]
  have hr : ∀ᵐ ω ∂P, ∀ v : ι → ℚ,
      0 ≤ star (fun i => (v i : ℝ)) ⬝ᵥ (B ω *ᵥ fun i => (v i : ℝ)) :=
    ae_all_iff.mpr fun v => quadratic (fun i => (v i : ℝ))
  let cast : (ι → ℚ) → (ι → ℝ) := fun v i => (v i : ℝ)
  have hd : DenseRange cast := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  filter_upwards [hsym, hr] with ω hω hn
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact (star_trivial _).trans (hω j i)
  · intro v
    change 0 ≤ star v ⬝ᵥ (B ω *ᵥ v)
    refine hd.induction_on v ?_ hn
    refine isClosed_le continuous_const ?_
    simp_rw [real_matrix_quadratic_eq_sum]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

theorem outerProduct_posSemidef {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Matrix.of fun i j => x i*x j).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Matrix.of_apply]
    exact mul_comm _ _
  · intro v
    rw [real_matrix_quadratic_eq_sum]
    simp only [Matrix.of_apply]
    simp_rw [show ∀ i j, (x i*x j)*v i*v j = (x i*v i)*(x j*v j) from fun _ _ => by ring]
    rw [← Finset.sum_mul_sum, ← pow_two]
    exact sq_nonneg _

variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

theorem futureCovariance_matrix_order (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) :
    ∀ᵐ z ∂physicalLaw D,
      (Matrix.of (expectedFutureCovariance D q u z)).PosSemidef ∧
      (spinCovariance D q z.1 - Matrix.of (expectedFutureCovariance D q u z)).PosSemidef := by
  let P := physicalLaw D
  let m := brownianPast D q
  let A (z : Sample D) := spinCovariance D u z.1
  let B (z : Sample D) : Matrix (Fin D.N) (Fin D.N) ℝ :=
    Matrix.of fun i j => spinMeanIncrement D q u i z * spinMeanIncrement D q u j z
  have hA : ∀ᵐ z ∂P, (A z).PosSemidef :=
    ((native.spin.2.1 D hN ht).2.2.2).mono fun _ hz => (hz u).1
  have hAi (i j : Fin D.N) : Integrable (fun z => A z i j) P := by
    apply ((measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).integrable_comp_of_integrable
      (integrable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) u i j)).congr
    filter_upwards [covariance_ae_eq_native D hN ht u] with z hz
    change _ = spinCovariance D u z.1 i j
    rw [hz]
    rfl
  have hBm (i : Fin D.N) : Measurable[Prod.instMeasurableSpace] (spinMeanIncrement D q u i) :=
    (meanComponent_measurable D u i).sub (meanComponent_measurable D q i)
  have hBb (i : Fin D.N) (z : Sample D) : ‖spinMeanIncrement D q u i z‖ ≤ 2 := by
    change ‖meanComponent D u i z - meanComponent D q i z‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (meanComponent_abs_le D u i z)
      (meanComponent_abs_le D q i z)).trans (by norm_num))
  have hBi (i j : Fin D.N) : Integrable (fun z => B z i j) P := by
    change Integrable (spinMeanIncrement D q u i * spinMeanIncrement D q u j) P
    apply Integrable.of_bound ((hBm i).mul (hBm j)).aestronglyMeasurable 4
    filter_upwards with z
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_mul (hBb i z) (hBb j z) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hB : ∀ᵐ z ∂P, (B z).PosSemidef :=
    .of_forall fun z => outerProduct_posSemidef (fun i => spinMeanIncrement D q u i z)
  have hFuture : ∀ᵐ z ∂P, ∀ i j, P[fun ω => A ω i j | m] z =
      expectedFutureCovariance D q u z i j := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => futureCovariance_condExp D hN ht hqu i j
  have hDiff : ∀ᵐ z ∂P, ∀ i j, P[fun ω => B ω i j | m] z =
      (spinCovariance D q z.1 - Matrix.of (expectedFutureCovariance D q u z)) i j := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => covarianceDifference_condExp D hN ht hqu i j
  filter_upwards [conditionalMatrix_posSemidef (mΩ := Prod.instMeasurableSpace) (P := P) (m := m) hAi hA,
    conditionalMatrix_posSemidef (mΩ := Prod.instMeasurableSpace) (P := P) (m := m) hBi hB,
    hFuture, hDiff] with z ha hb he hf
  exact ⟨(show (Matrix.of fun i j => P[fun ω => A ω i j | m] z) =
    Matrix.of (expectedFutureCovariance D q u z) from funext fun i => funext (he i)) ▸ ha,
    (show (Matrix.of fun i j => P[fun ω => B ω i j | m] z) =
      spinCovariance D q z.1 - Matrix.of (expectedFutureCovariance D q u z) from
        funext fun i => funext (hf i)) ▸ hb⟩

theorem futureTrace_order_ae (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) :
    ∀ᵐ z ∂physicalLaw D,
      let H := spinHessian D q z.1
      let C := spinCovariance D q z.1
      let E := Matrix.of (expectedFutureCovariance D q u z)
      0 ≤ Matrix.trace (H * (C-E)) ∧ Matrix.trace (H * (C-E)) ≤ Matrix.trace (H*C) := by
  filter_upwards [futureCovariance_matrix_order D hN ht hqu] with z hz
  dsimp only
  let H := spinHessian D q z.1
  let C := spinCovariance D q z.1
  let E := Matrix.of (expectedFutureCovariance D q u z)
  have hH : H.PosSemidef := vectorMeasureHessianMatrix_posSemidef _ _ _ _ _ _
  refine ⟨matrix_trace_mul_nonneg H (C-E) hH hz.2, ?_⟩
  have hE := matrix_trace_mul_nonneg H E hH hz.1
  change Matrix.trace (H * (C-E)) ≤ Matrix.trace (H*C)
  rw [Matrix.mul_sub, Matrix.trace_sub]
  exact sub_le_self _ hE

theorem spinHessian_entry_adapted (q : Level) (i j : Fin D.N) :
    Measurable[brownianPast D q] (fun z => spinHessian D q z.1 i j) := by
  have he : Continuous (fun A : Field D.N →L[ℝ] ℝ => A (EuclideanSpace.single j 1)) := by
    fun_prop
  have h := adapted_vectorMeasureHessianRow D.profile.val D.β (oldTime D) (oldTimeBound D) q i
  have hF : Measurable[brownianPast D q, vectorBrownianFiltration D.N (q:ℝ).toNNReal]
      (Prod.fst : Sample D → VectorDisorderBrownianSample D.N) :=
    comap_measurable Prod.fst
  exact he.measurable.comp (h.comp hF)

theorem spinHessian_entry_bound (q : Level) (i j : Fin D.N) (z : Sample D) :
    ‖spinHessian D q z.1 i j‖ ≤ (D.N:ℝ) := by
  let A := vectorMeasureHessianRow D.profile.val D.β (oldTime D) (oldTimeBound D) q i z.1
  change ‖A (EuclideanSpace.single j 1)‖ ≤ _
  refine (A.le_opNorm _).trans ?_
  change ‖A‖ * ‖PiLp.single 2 (β := fun _ : Fin D.N => ℝ) j (1:ℝ)‖ ≤ _
  simp only [PiLp.norm_single, norm_one, mul_one]
  exact norm_vectorMeasureHessianRow_le _ _ _ _ _ _ _

theorem integral_hessian_covarianceTrace (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Integrable (fun z => Matrix.trace (spinHessian D q z.1 * spinCovariance D q z.1)) (physicalLaw D) := by
  let H (z : Sample D) := spinHessian D q z.1
  let S (z : Sample D) := spinCovariance D q z.1
  let C (z : Sample D) := vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) q z.1
  have h : Integrable (fun z => ∑ i, ∑ j, H z i j * C z j i) (physicalLaw D) := by
    apply integrable_finsetSum _
    intro i hi
    apply integrable_finsetSum _
    intro j hj
    have hH := (spinHessian_entry_adapted D q i j).mono (vectorSpinPast_le _ _) le_rfl
    have hC := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).integrable_comp_of_integrable
      (integrable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q j i)
    exact hC.bdd_mul hH.aestronglyMeasurable (.of_forall (spinHessian_entry_bound D q i j))
  apply h.congr
  filter_upwards [covariance_ae_eq_native D hN ht q] with z hz
  change (∑ i, ∑ j, H z i j * C z j i) = Matrix.trace (H z * S z)
  rw [show S z = C z from hz]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

def branchHessianCovariance (q u : Level) : ℝ :=
  (∫ z, Matrix.trace (spinHessian D q z.1 * (spinCovariance D q z.1 -
    Matrix.of (expectedFutureCovariance D q u z))) ∂physicalLaw D) / (D.N:ℝ)^2

theorem branchHessianCovariance_le (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) :
    branchHessianCovariance D q u ∈ Icc 0 (meanHessianCovariance D q) := by
  have h := futureTrace_order_ae D hN ht hqu
  have h0 := h.mono fun _ hz => hz.1
  have h1 := h.mono fun _ hz => hz.2
  exact ⟨div_nonneg (integral_nonneg_of_ae h0) (sq_nonneg _),
    div_le_div_of_nonneg_right
      (integral_mono_of_nonneg h0 (integral_hessian_covarianceTrace D hN ht q) h1) (sq_nonneg _)⟩

end
end SKSharp.Thermal
