module
public import SKUpper.Statements.II.SupportTrace
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.UnaryPlantedGradientPriceV2
public import SKUpper.Statements.II.PinnedGradientEnergy
public import SKUpper.Statements.I.PenalizedSlope
import QuantitativeFollowup.VectorMeanIncrementEndpoints

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SKUpper

private theorem exists_normalized_pin_test {L : Type} [MeasurableSpace L]
    {μ : Measure L} {a : ℝ≥0} {Ψ : L × (ℝ × ℝ) → ℝ}
    (h : AnchoredPinTest μ a Ψ) :
    ∃ Ψ₀ : L × (ℝ × ℝ) → ℝ,
      Measurable Ψ₀ ∧ AnchoredPinTest μ a Ψ₀ ∧
      (∀ p, Ψ₀ (p, (0, 0)) = 0) ∧
      (∀ᵐ p ∂μ, ∀ x y : ℝ, Ψ₀ (p, (x, y)) = Ψ (p, (x, y)) - Ψ (p, (0, 0))) := by
  classical
  let eval (r : ℚ × ℚ) (p : L) :=
    Ψ (p, ((r.1 : ℝ), (r.2 : ℝ))) - Ψ (p, (0, 0))
  have ha (r : ℚ × ℚ) : AEMeasurable (eval r) μ := h.2.2 r.1 r.2
  have hgood : ∀ᵐ p ∂μ, ∀ r : ℚ × ℚ, eval r p = (ha r).mk (eval r) p :=
    ae_all_iff.mpr fun r => (ha r).ae_eq_mk
  rw [ae_iff] at hgood
  obtain ⟨E, hsub, hE, hE0⟩ := exists_measurable_superset_of_null hgood
  let Ψ₀ : L × (ℝ × ℝ) → ℝ :=
    fun z => if z.1 ∈ E then 0 else Ψ z - Ψ (z.1, (0, 0))
  have hx (p : L) (y : ℝ) : LipschitzWith a (fun x : ℝ => Ψ₀ (p, (x, y))) := by
    by_cases hp : p ∈ E
    · apply LipschitzWith.of_dist_le_mul
      intro x x'
      simpa [Ψ₀, hp] using mul_nonneg a.2 (dist_nonneg (x := x) (y := x'))
    · apply LipschitzWith.of_dist_le_mul
      intro x x'
      simpa [Ψ₀, hp, Real.dist_eq] using (h.1 p y).dist_le_mul x x'
  have hy (p : L) (x : ℝ) : LipschitzWith a (fun y : ℝ => Ψ₀ (p, (x, y))) := by
    by_cases hp : p ∈ E
    · apply LipschitzWith.of_dist_le_mul
      intro y y'
      simpa [Ψ₀, hp] using mul_nonneg a.2 (dist_nonneg (x := y) (y := y'))
    · apply LipschitzWith.of_dist_le_mul
      intro y y'
      simpa [Ψ₀, hp, Real.dist_eq] using (h.2.1 p x).dist_le_mul y y'
  have hc (p : L) : Continuous (fun v : ℝ × ℝ => Ψ₀ (p, v)) := by
    apply LipschitzWith.continuous (K := a + a)
    apply LipschitzWith.of_dist_le_mul
    intro v w
    calc
      dist (Ψ₀ (p, v)) (Ψ₀ (p, w)) ≤
          dist (Ψ₀ (p, v)) (Ψ₀ (p, (w.1, v.2))) +
            dist (Ψ₀ (p, (w.1, v.2))) (Ψ₀ (p, w)) := dist_triangle _ _ _
      _ ≤ (a : ℝ) * dist v.1 w.1 + (a : ℝ) * dist v.2 w.2 :=
        add_le_add ((hx p v.2).dist_le_mul v.1 w.1) ((hy p w.1).dist_le_mul v.2 w.2)
      _ ≤ ((a + a : ℝ≥0) : ℝ) * dist v w := by
        rw [NNReal.coe_add, add_mul, Prod.dist_eq]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) a.2)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) a.2)
  have hrat (r : ℚ × ℚ) :
      Measurable (fun p => Ψ₀ (p, ((r.1 : ℝ), (r.2 : ℝ)))) := by
    have he : (fun p => Ψ₀ (p, ((r.1 : ℝ), (r.2 : ℝ)))) =
        (fun p => if p ∈ E then 0 else (ha r).mk (eval r) p) := by
      funext p
      by_cases hp : p ∈ E
      · simp [Ψ₀, hp]
      · have hr : ∀ t : ℚ × ℚ, eval t p = (ha t).mk (eval t) p :=
          by_contra fun hn => hp (hsub hn)
        simpa only [Ψ₀, ite_eq_right hp] using hr r
    rw [he]
    exact measurable_const.ite hE (ha r).measurable_mk
  have hsection (v : ℝ × ℝ) : Measurable (fun p => Ψ₀ (p, v)) := by
    obtain ⟨r, _, _, hr⟩ := Real.exists_seq_rat_strictMono_tendsto v.1
    obtain ⟨s, _, _, hs⟩ := Real.exists_seq_rat_strictMono_tendsto v.2
    apply measurable_of_tendsto_metrizable (f := fun n p =>
      Ψ₀ (p, ((r n : ℝ), (s n : ℝ)))) (fun n => hrat (r n, s n))
    rw [tendsto_pi_nhds]
    intro p
    exact ((hc p).tendsto v).comp (hr.prodMk_nhds hs)
  have hm : Measurable Ψ₀ :=
    (measurable_uncurry_of_continuous_of_measurable hc hsection).comp measurable_swap
  refine ⟨Ψ₀, hm, ⟨hx, hy, ?_⟩, fun p => by simp [Ψ₀], ?_⟩
  · intro x y
    exact ((hsection ((x : ℝ), (y : ℝ))).sub (hsection (0, 0))).aemeasurable
  · have hEae : ∀ᵐ p ∂μ, p ∉ E := ae_iff.mpr (by simpa using hE0)
    filter_upwards [hEae] with p hp
    simp [Ψ₀, hp]

private theorem signed_centered_variance {L Ω : Type}
    [MeasurableSpace L] [MeasurableSpace Ω] (Λ : SignedMeasure L)
    (P : Measure Ω) [IsFiniteMeasure P] (A : L × Ω → ℝ)
    (hA : Measurable A) (B : ℝ) (hb : ∀ v, ‖A v‖ ≤ B) :
    (∫ z, (signedIntegral Λ (fun p => A (p, z) -
      (∫ w, A (p, w) ∂P))) ^ 2 ∂P) =
      variance (fun z => signedIntegral Λ (fun p => A (p, z))) P := by
  have hprod (μ : Measure L) [IsFiniteMeasure μ] : Integrable A (μ.prod P) :=
    (integrable_const B).mono' hA.aestronglyMeasurable (.of_forall hb)
  have hsect (μ : Measure L) [IsFiniteMeasure μ] (z : Ω) :
      Integrable (fun p => A (p, z)) μ :=
    (integrable_const B).mono'
      (hA.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun p => hb (p, z))
  let pos := Λ.toJordanDecomposition.posPart
  let neg := Λ.toJordanDecomposition.negPart
  have m (μ : Measure L) [SFinite μ] : Measurable (fun z => ∫ p, A (p, z) ∂μ) :=
    hA.stronglyMeasurable.integral_prod_left'.measurable
  have ms : Measurable (fun z => signedIntegral Λ (fun p => A (p, z))) :=
    (m pos).sub (m neg)
  rw [variance_eq_integral ms.aemeasurable]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  simp only [signedIntegral]
  rw [integral_sub (hsect pos z) (hprod pos).integral_prod_left,
    integral_sub (hsect neg z) (hprod neg).integral_prod_left,
    integral_sub (hprod pos).integral_prod_right (hprod neg).integral_prod_right,
    integral_integral_swap (f := fun p z => A (p, z)) (hprod pos),
    integral_integral_swap (f := fun p z => A (p, z)) (hprod neg)]
  ring

private theorem cdf_at_least_floor (D : Trial) (q : Level) : D.s ≤ cdf D q :=
  scalarFloor_cdf_lower D.profile.property q.property.1

set_option maxHeartbeats 400000 in
private theorem physical_trace_measurable (h : MarkedLimitStatement) (D : Trial)
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) : Measurable (plantedPinTrace D) := by
  have state_meas : Measurable (fun v : Level × VectorDisorderBrownianSample D.N =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (v.1 : ℝ).toNNReal v.2) := by
    change Measurable (Function.uncurry (fun (q : Level) (w : VectorDisorderBrownianSample D.N) =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w))
    apply measurable_uncurry_of_continuous_of_measurable
    · intro w
      exact (continuous_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) w).comp
        (continuous_real_toNNReal.comp continuous_subtype_val)
    · intro q
      exact ((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal).measurable).mono ((vectorBrownianFiltration D.N).le _) le_rfl
  have param_meas : Measurable (fun v : Level × VectorDisorderBrownianSample D.N =>
      (v.1, v.2.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (v.1 : ℝ).toNNReal v.2)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk state_meas)
  have mean_meas (i : Fin D.N) : Measurable
      (fun v : Level × VectorDisorderBrownianSample D.N => spinMean D v.1 v.2 i) :=
    (PiLp.continuous_apply _ _ i).measurable.comp
      ((measurable_vectorMeasureGradient D.profile.val D.β (oldTime D)
        (oldTimeBound D)).comp param_meas)
  have hessian_meas (i j : Fin D.N) : Measurable
      (fun v : Level × VectorDisorderBrownianSample D.N => spinHessian D v.1 v.2 i j) := by
    have eval_cont : Continuous
        (fun L : Field D.N →L[ℝ] Field D.N => L (EuclideanSpace.single j 1)) :=
      continuous_id.clm_apply continuous_const
    have entry_cont := (PiLp.continuous_apply 2 (fun _ : Fin D.N => ℝ) i).comp eval_cont
    have hessian_cont :=
      continuous_vectorMeasureHessian (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
    have entry_meas := ((entry_cont.comp hessian_cont).measurable.comp param_meas)
    simpa only [Function.comp_def, spinHessian, vectorMeasureHessianMatrix] using entry_meas
  have weight_meas (σ : Configuration D.N) : Measurable
      (fun v : Level × VectorDisorderBrownianSample D.N => restartSpinWeight D v.1 v.2 σ) := by
    have spin_meas := (h.2.1.2 D hN ht).2.2.1
    exact ((Measure.measurable_coe (measurableSet_singleton σ)).comp
      (spin_meas.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk state_meas)))).ennreal_toReal
  have cov_meas (i j : Fin D.N) : Measurable
      (fun v : Level × VectorDisorderBrownianSample D.N => spinCovariance D v.1 v.2 i j) :=
    (Finset.measurable_sum _ fun σ _ => (weight_meas σ).const_mul _).sub
      ((mean_meas i).mul (mean_meas j))
  have trace_meas : Measurable (fun v : Level × VectorDisorderBrownianSample D.N =>
      (spinHessian D v.1 v.2 * spinCovariance D v.1 v.2).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (hessian_meas i j).mul (cov_meas j i)
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have trace_on_sample := (trace_meas.comp (measurable_fst.prodMk
    (measurable_snd.fst : Measurable (fun z : Level × Sample D => z.2.1)))).stronglyMeasurable
  exact trace_on_sample.integral_prod_right'.measurable

private theorem pin_trace_bounded (D : Trial) :
    ∃ C : ℝ, ∀ q : Level, |plantedPinTrace D q| ≤ C := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hessian_bound (q : Level) (w : VectorDisorderBrownianSample D.N) (i j : Fin D.N) :
      |spinHessian D q w i j| ≤ (D.N : ℝ) := by
    let H := vectorMeasureHessian D.profile.val D.β (oldTime D) q w.1
      (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w)
    change |(H (EuclideanSpace.single j 1)) i| ≤ (D.N : ℝ)
    rw [← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le (H (EuclideanSpace.single j 1)) i).trans ?_
    simpa only [PiLp.norm_single, norm_one, mul_one] using
      (H.le_opNorm (EuclideanSpace.single j 1)).trans
        (mul_le_mul_of_nonneg_right
          (norm_vectorMeasureHessian_le D.profile.val D.β (oldTime D) (oldTimeBound D) q w.1 _)
          (norm_nonneg _))
  have weight_bound (q : Level) (w : VectorDisorderBrownianSample D.N) (σ : Configuration D.N) :
      |restartSpinWeight D q w σ| ≤ 1 := by
    let P := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
      (w.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w)
    change |P.real {σ}| ≤ 1
    have : IsProbabilityMeasure P := by
      dsimp only [P]
      infer_instance
    rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ {σ})).trans_eq probReal_univ
  let B := (Fintype.card (Configuration D.N) : ℝ) + 1
  have cov_bound (q : Level) (w : VectorDisorderBrownianSample D.N) (i j : Fin D.N) :
      |spinCovariance D q w i j| ≤ B := by
    have hm := mul_le_mul
      (vectorMeasureSpinMean_component_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q w i)
      (vectorMeasureSpinMean_component_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q w j)
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    unfold spinCovariance
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply add_le_add _ (hm.trans_eq (one_mul 1))
    calc
      _ ≤ ∑ σ : Configuration D.N,
          |Paper.spinSign (σ i) * Paper.spinSign (σ j) * restartSpinWeight D q w σ| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Configuration D.N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        simpa only [abs_mul, Paper.abs_spinSign, one_mul] using weight_bound q w σ
      _ = (Fintype.card (Configuration D.N) : ℝ) := by simp
  refine ⟨∑ _i : Fin D.N, ∑ _j : Fin D.N, (D.N : ℝ) * B, fun q => ?_⟩
  rw [plantedPinTrace, ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const ?_).trans_eq
  · rw [probReal_univ, mul_one]
  · apply Eventually.of_forall
    intro w
    simp only [Real.norm_eq_abs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hessian_bound q w.1 i j) (cov_bound q w.1 j i)
      (abs_nonneg _) (Nat.cast_nonneg _)

set_option maxHeartbeats 500000 in
private theorem pin_trace_nonneg (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    0 ≤ plantedPinTrace D q := by
  let μ := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  have hf := measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hCov (i j : Fin D.N) :
      (fun w => spinCovariance D q w i j) =ᵐ[μ] (fun w =>
        vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q w i j) := by
    let d (σ : Configuration D.N) := Paper.spinSign (σ i) * Paper.spinSign (σ j)
    have he := cavityVectorEndpointSpinKernel_conditional_mean D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q d
    filter_upwards [he] with w hw
    let P := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
      (w.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w)
    change _ = (∫ σ, d σ ∂P) at hw
    have hI : Integrable d P := by
      have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
      refine (integrable_const (1 : ℝ)).mono' (measurable_of_finite d).aestronglyMeasurable
        (.of_forall fun σ => ?_)
      simp [d, Real.norm_eq_abs, Paper.abs_spinSign]
    rw [integral_fintype hI] at hw
    unfold spinCovariance vectorMeasureSpinCovariance
    rw [show spinMean D q w = vectorMeasureSpinMean D.profile.val D.β (oldTime D)
      (oldTimeBound D) q w from rfl]
    congr 1
    rw [hw]
    apply Finset.sum_congr rfl
    intro σ _
    change d σ * P.real {σ} = P.real {σ} • d σ
    rw [smul_eq_mul, mul_comm]
  have hC : (fun w => spinCovariance D q w) =ᵐ[μ] (fun w =>
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q w) := by
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hCov i)] with w hw
    exact Matrix.ext hw
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hOrder := vectorMeasure_trace_covariance_order (n := D.N) D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' ht' q
  have hNonneg : ∀ᵐ w ∂μ, 0 ≤ (spinHessian D q w * spinCovariance D q w).trace := by
    filter_upwards [hC, hOrder] with w hw horder
    rw [hw]
    exact horder.1
  exact integral_nonneg_of_ae (hf.quasiMeasurePreserving.ae hNonneg)

private theorem trace_price_of_moment (h : SupportTraceStatement) (hm : MarkedLimitStatement)
    (D : Trial) (hD : MomentTrial D) (a : ℝ≥0) (density : Level → ℝ)
    (hd : MemLp density 2 (freeMeasure D)) :
    (4 * (a : ℝ)^2 / (D.N : ℝ)^2) *
        (∫ q, (density q)^2 * plantedPinTrace D q ∂freeMeasure D) ≤
      (16 * (a : ℝ)^2 / clockMass D.N D.β D.ρ) *
        (∫ q, (density q)^2 / cdf D q ∂freeMeasure D) := by
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe
  have hs : Integrable (fun q => (density q)^2) (freeMeasure D) := hd.integrable_sq
  obtain ⟨B, hB⟩ := pin_trace_bounded D
  have hTraceInt : Integrable (fun q => (density q)^2 * plantedPinTrace D q) (freeMeasure D) := by
    apply (hs.mul_const B).mono'
      (hs.aestronglyMeasurable.mul (physical_trace_measurable hm D hD.1 hD.2.2.1).aestronglyMeasurable)
    exact .of_forall fun q => by
      change ‖density q ^ 2 * plantedPinTrace D q‖ ≤ density q ^ 2 * B
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (density q))]
      exact mul_le_mul_of_nonneg_left (hB q) (sq_nonneg (density q))
  have hCdfInt : Integrable (fun q => (density q)^2 / cdf D q) (freeMeasure D) := by
    apply (hs.div_const D.s).mono' (hs.aemeasurable.div hc.aemeasurable).aestronglyMeasurable
    exact .of_forall fun q => by
      have hq := cdf_at_least_floor D q
      change ‖density q ^ 2 / cdf D q‖ ≤ density q ^ 2 / D.s
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (D.floorRange.1.le.trans hq))]
      exact div_le_div_of_nonneg_left (sq_nonneg _) D.floorRange.1 hq
  have hclock : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_pos (by exact_mod_cast D.positiveSize)
      (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hTraceInt.const_mul _) (hCdfInt.const_mul _)
  filter_upwards [(freeMeasure D).support_mem_ae] with q hq
  have hb := (h D hD q hq).2.2.2.2.1
  change plantedPinTrace D q / (D.N : ℝ)^2 ≤ 4 / (clockMass D.N D.β D.ρ * cdf D q) at hb
  change (4 * (a : ℝ)^2 / (D.N : ℝ)^2) * ((density q)^2 * plantedPinTrace D q) ≤
    (16 * (a : ℝ)^2 / clockMass D.N D.β D.ρ) * ((density q)^2 / cdf D q)
  calc
    _ = (4 * (a : ℝ)^2 * (density q)^2) * (plantedPinTrace D q / (D.N : ℝ)^2) := by ring
    _ ≤ (4 * (a : ℝ)^2 * (density q)^2) * (4 / (clockMass D.N D.β D.ρ * cdf D q)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      field_simp [hclock.ne', (D.floorRange.1.trans_le (cdf_at_least_floor D q)).ne']
      ring

private theorem moment_of_ordinary (D : Trial) (hN : 2 ≤ D.N) (hβ : 1 < D.β) (ht : 0 < D.ρ)
    (hMin : Ordinary D) : MomentTrial D := by
  refine ⟨hN, hβ, ht, fun q hq z => ?_⟩
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hi := vector_mean_increment_towards_support_full D.positiveSize D.profile.val D.s hs
    D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne' ht' D.floorRange.1.le
    (fun ν hν => hMin ⟨ν, hν⟩) q hq z
  exact hi.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

private theorem measurable_planted_pin_argument (D : Trial) :
    Measurable (fun v : Level × Sample D => plantedPinArgument D v.1 v.2) := by
  have hScore : Measurable (fun v : Level × Sample D => spinScore D v.1 v.2) :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hMean : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  exact (hScore.const_mul 2).sub (hMean.comp measurable_fst)

private theorem abs_planted_pin_argument_le (D : Trial) (q : Level) (z : Sample D) :
    |plantedPinArgument D q z| ≤ 4 := by
  have hScore : |spinScore D q z| ≤ 3 / 2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hMean : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hMean.1]
  linarith [hMean.2]

private theorem variance_le_of_centered_pairing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℝ} {B T : ℝ}
    (hF : Measurable F) (hB : ∀ z, ‖F z‖ ≤ B) (hT : 0 ≤ T)
    (hPair : ∀ W : Ω → ℝ, Measurable W → (∃ C : ℝ, ∀ z, ‖W z‖ ≤ C) →
      (∫ z, W z ∂P) = 0 →
      (∫ z, W z * F z ∂P)^2 ≤ (∫ z, (W z)^2 ∂P) * T) :
    variance F P ≤ T := by
  let m := ∫ z, F z ∂P
  let W := fun z => F z - m
  have hW : Measurable W := hF.sub measurable_const
  have hWB (z : Ω) : ‖W z‖ ≤ B + ‖m‖ :=
    (norm_sub_le (F z) m).trans (add_le_add (hB z) le_rfl)
  have hFI : Integrable F P :=
    (integrable_const B).mono' hF.aestronglyMeasurable (.of_forall hB)
  have hWI : Integrable W P := hFI.sub (integrable_const m)
  have hWzero : (∫ z, W z ∂P) = 0 := by
    dsimp only [W]
    rw [integral_sub hFI (integrable_const m)]
    simp [m]
  have hWsqI : Integrable (fun z => (W z)^2) P := by
    apply (integrable_const ((B + ‖m‖)^2)).mono' (hW.pow_const 2).aestronglyMeasurable
    exact .of_forall fun z => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hWB z) 2
  have hprod : (∫ z, W z * F z ∂P) = ∫ z, (W z)^2 ∂P := by
    calc
      _ = ∫ z, (W z)^2 + m * W z ∂P := by congr 1; funext z; simp only [W]; ring
      _ = _ := by
        rw [integral_add hWsqI (hWI.const_mul m), integral_const_mul, hWzero, mul_zero, add_zero]
  have hv := hPair W hW ⟨_, hWB⟩ hWzero
  rw [hprod] at hv
  rw [variance_eq_integral hF.aemeasurable]
  change (∫ z, W z ^ 2 ∂P) ≤ T
  have hn := integral_nonneg (μ := P) (fun z => sq_nonneg (W z))
  by_contra! hlt
  exact (not_lt_of_ge hv) (by nlinarith only [mul_pos (hT.trans_lt hlt) (sub_pos.mpr hlt)])

private theorem unary_variance_from_pairing
    (hPair : UnaryPlantedCenteredPairingV2Statement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (Λ : SignedMeasure Level) (a : ℝ≥0) (Ψ : Level × (ℝ × ℝ) → ℝ)
    (hMeas : Measurable Ψ) (hAnchored : AnchoredPinTest Λ.totalVariation a Ψ)
    (hZero : ∀ q, Ψ (q, (0, 0)) = 0) (hAc : Λ.totalVariation ≪ freeMeasure D) :
    let d := fun q => (Λ.totalVariation.rnDeriv (freeMeasure D) q).toReal
    MemLp d 2 (freeMeasure D) →
      variance (unaryPlantedPayoff D Λ Ψ) (physicalLaw D) ≤ unaryPlantedTracePrice D a d := by
  intro d hLp
  let A := fun v : Level × Sample D => Ψ (v.1, (plantedPinArgument D v.1 v.2, 0))
  have hA : Measurable A :=
    hMeas.comp (measurable_fst.prodMk ((measurable_planted_pin_argument D).prodMk measurable_const))
  have hB (v : Level × Sample D) : ‖A v‖ ≤ (a : ℝ) * 4 := by
    have h := (hAnchored.1 v.1 0).dist_le_mul (plantedPinArgument D v.1 v.2) 0
    simp only [Real.dist_eq, hZero v.1, sub_zero] at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (abs_planted_pin_argument_le D v.1 v.2) a.2)
  let pos := Λ.toJordanDecomposition.posPart
  let neg := Λ.toJordanDecomposition.negPart
  have hMeasIntegral (μ : Measure Level) [SFinite μ] :
      Measurable (fun z => ∫ q, A (q, z) ∂μ) :=
    hA.stronglyMeasurable.integral_prod_left'.measurable
  have hPayoffMeas : Measurable (unaryPlantedPayoff D Λ Ψ) :=
    (hMeasIntegral pos).sub (hMeasIntegral neg)
  have hIntegralBound (μ : Measure Level) [IsFiniteMeasure μ] (z : Sample D) :
      ‖∫ q, A (q, z) ∂μ‖ ≤ (a : ℝ) * 4 * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun q => hB (q, z))
  have hPayoffBound (z : Sample D) :
      ‖unaryPlantedPayoff D Λ Ψ z‖ ≤ (a : ℝ) * 4 * pos.real Set.univ +
        (a : ℝ) * 4 * neg.real Set.univ :=
    (norm_sub_le (∫ q, A (q, z) ∂pos) (∫ q, A (q, z) ∂neg)).trans
      (add_le_add (hIntegralBound pos z) (hIntegralBound neg z))
  have hT : 0 ≤ unaryPlantedTracePrice D a d := by
    unfold unaryPlantedTracePrice
    exact mul_nonneg (by positivity)
      (integral_nonneg fun q => mul_nonneg (sq_nonneg _) (pin_trace_nonneg D ht q))
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact variance_le_of_centered_pairing hPayoffMeas hPayoffBound hT
    (hPair D hN ht Λ a Ψ hMeas hAnchored hZero hAc hLp)

set_option maxHeartbeats 500000 in

public theorem unaryPlantedGradientPrice_of_centeredPairingV2
    (hTrace : SupportTraceStatement) (hMarked : MarkedLimitStatement)
    (hPenalizedSlope : PenalizedSlopeSupportSlopeStatement)
    (hPair : UnaryPlantedCenteredPairingV2Statement) :
    PinnedGradientEnergyUnaryGradientPriceStatement := by
  intro D hN ht Λ a Ψ hΨ hSlots density hLp
  have hAc : Λ.totalVariation ≪ freeMeasure D := by
    simpa only [Measure.map_id] using (hSlots id (List.mem_cons_self ..)).2
  let d := fun q => (Λ.totalVariation.rnDeriv (freeMeasure D) q).toReal
  have hLd : MemLp d 2 (freeMeasure D) := by
    simpa only [d, density, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      id_eq, add_zero, Measure.map_id] using hLp
  obtain ⟨Ψ₀, hMeas, hAnchored, hZero, hEq⟩ := exists_normalized_pin_test hΨ
  simp only [density, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Measure.map_id]
  refine ⟨Ψ₀, hMeas, hAnchored, hZero, hEq, ?_, ?_⟩
  · let A := fun v : Level × Sample D => Ψ₀ (v.1, (plantedPinArgument D v.1 v.2, 0))
    have hA : Measurable A :=
      hMeas.comp (measurable_fst.prodMk ((measurable_planted_pin_argument D).prodMk measurable_const))
    have hB (v : Level × Sample D) : ‖A v‖ ≤ (a : ℝ) * 4 := by
      have h := (hAnchored.1 v.1 0).dist_le_mul (plantedPinArgument D v.1 v.2) 0
      simp only [Real.dist_eq, hZero v.1, sub_zero] at h
      rw [Real.norm_eq_abs]
      exact h.trans (mul_le_mul_of_nonneg_left (abs_planted_pin_argument_le D v.1 v.2) a.2)
    have : IsProbabilityMeasure (physicalLaw D) :=
      vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    change (∫ z, (signedIntegral Λ (fun p => A (p, z) -
      (∫ w, A (p, w) ∂physicalLaw D))) ^ 2 ∂physicalLaw D) ≤
      (4 * (a : ℝ)^2 / (D.N : ℝ)^2) * ∫ q, (d q)^2 * plantedPinTrace D q ∂freeMeasure D
    rw [signed_centered_variance Λ (physicalLaw D) A hA _ hB]
    exact unary_variance_from_pairing hPair D hN ht Λ a Ψ₀ hMeas hAnchored hZero hAc hLd
  · intro K tag hSection
    have hMoment : MomentTrial D := by
      cases tag with
      | ordinary =>
        exact moment_of_ordinary D hN hSection.1 ht hSection.2.2.1
      | hard =>
        obtain ⟨μ, _, _, hPen⟩ := hSection.2.2.2.2
        exact ⟨hN, hSection.1, ht, (hPenalizedSlope D _ hPen).2⟩
      | middle =>
        obtain ⟨_, μ, _, hPen⟩ := hSection.2.2.2.2
        exact ⟨hN, hSection.1, ht, (hPenalizedSlope D _ hPen).2⟩
    exact trace_price_of_moment hTrace hMarked D hMoment a d hLd

public theorem pinnedGradientEnergyV2_of_deps :
    SupportTraceStatement → MarkedLimitStatement → PenalizedSlopeSupportSlopeStatement →
    (MarkedLimitStatement → UnaryPlantedCenteredPairingV2Statement) →
    PinnedGradientEnergyTwoSlotGradientPriceStatement → PinnedGradientEnergyStatement :=
  fun trace marked slope pair binary =>
    ⟨unaryPlantedGradientPrice_of_centeredPairingV2 trace marked slope (pair marked), binary⟩

end SKUpper
