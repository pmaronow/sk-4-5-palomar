module
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Response
public import SKUpper.Statements.II.ReceivingRuleProjectionParts
public import SKUpper.Statements.III.ReceiveProjectionKernels
import QuantitativePaper.VectorProfilePosteriorMomentLaw
import QuantitativePaper.VectorDyadicStateConvergence
import QuantitativePaper.VectorNoiseRestartConditional

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped BigOperators NNReal Topology

namespace SKUpper

private theorem integral_grid_restart_spin {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Level) (p : Couplings n × ℝ)
    (x : Field n) (i : Fin n) (j : ℕ) :
    (∫ w, terminalMean (vectorTerminalExponent n β t p
      (vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht.le
        q p x (vectorRestartHorizon q) w)) (fun σ => Paper.spinSign (σ i))
      ∂vectorDisorderBrownianMeasure n) =
      vectorDyadicTailGradient μ β t q j p x i := by
  let k := vectorDyadicIndex j + 3
  let s := vectorClampedScheme (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)) q q.property
  let path := vectorRestartGridHistory μ j β t ht.le q p x k
  let d : Configuration n → ℝ := fun σ => Paper.spinSign (σ i)
  let G : FiniteHistory (VectorState n) k → ℝ := fun h =>
    terminalMean (vectorTerminalExponent n β t (h (Fin.last k)).1 (h (Fin.last k)).2) d
  have hG : Measurable G :=
    (continuous_vectorTerminalMean_joint β t d).measurable.comp (measurable_pi_apply _)
  have hend : vectorRestartGridElapsed μ j q k = vectorRestartHorizon q := by
    unfold vectorRestartGridElapsed vectorRestartHorizon
    rw [show (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q k = 1 from
      (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q_top, max_eq_right q.property.2]
  calc
    _ = ∫ w, G (path w) ∂vectorDisorderBrownianMeasure n := by
      apply integral_congr_ae
      exact .of_forall fun w => by
        simp only [G, path, vectorRestartGridHistory, historySample, Fin.val_last,
          hend, vectorRestartJointState, d]
    _ = ∫ h, G h ∂(vectorDisorderBrownianMeasure n).map path :=
      (integral_map (measurable_vectorRestartGridHistory_full μ j β t ht.le q p x).aemeasurable
        hG.aestronglyMeasurable).symm
    _ = ∫ h, G h ∂vectorTailFieldLaw s β t p x k := by
      rw [show (vectorDisorderBrownianMeasure n).map path = vectorTailFieldLaw s β t p x k
        from vectorRestartGrid_full_history_law μ j β t hβ ht q p x]
    _ = ∫ z, d z.2 ∂vectorTailPosteriorLaw s β t p x k := by
      have hi : Integrable (fun z : FiniteHistory (VectorState n) k × Configuration n => d z.2)
          (vectorTailPosteriorLaw s β t p x k) :=
        bounded_real_integrable _ ((measurable_of_finite d).comp measurable_snd) 1
          (fun z => by simp [d, Real.norm_eq_abs, Paper.abs_spinSign])
      rw [vectorTailPosteriorLaw, Measure.integral_compProd hi]
      apply integral_congr_ae
      exact .of_forall fun h => (integral_terminalLaw _ d).symm
    _ = _ := by
      rw [integral_vectorTailPosteriorLaw_spin s β t p x k (by dsimp only [k]; omega) d,
        vectorConditionalMean_zero_eq_response, vectorDyadicTailGradient,
        vectorFiniteTailGradient_eq_magnetization]
      rfl

private theorem tendsto_grid_restart_state {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (ht : t ≤ 1) (q : Level) (p : Couplings n × ℝ) (x : Field n)
    (w : VectorDisorderBrownianSample n) :
    Tendsto (fun j => vectorRestartState (Paper.parisiGridMeasure μ (vectorDyadicIndex j))
      β t ht q p x (vectorRestartHorizon q) w) atTop
      (𝓝 (vectorRestartState μ β t ht q p x (vectorRestartHorizon q) w)) := by
  let ν := fun j => Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let T := vectorRestartHorizon q
  let c := (1 - t) * β ^ 2
  let E := vectorDyadicGradientError n β t
  let a (j : ℕ) (u : ℝ) :=
    c * (Real.sqrt n * |Paper.parisiCDF (ν j) u - Paper.parisiCDF μ u| + E j)
  have hT : (T : ℝ) = 1 - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)
  have hE (j : ℕ) : 0 ≤ E j := vectorDyadicGradientError_nonneg n β t ht j
  have hai (j : ℕ) (u v : ℝ) : IntervalIntegrable (a j) volume u v :=
    (((Paper.parisiCDF_abs_diff_intervalIntegrable (ν j) μ u v).const_mul
      (Real.sqrt n)).add intervalIntegrable_const).const_mul c
  have ha0 (j : ℕ) (u : ℝ) : 0 ≤ a j u :=
    mul_nonneg hc (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hE j))
  have hell (j : ℕ) :
      (∫ u in (0 : ℝ)..(T : ℝ), a j ((q : ℝ) + u)) ≤
        c * (Real.sqrt n * Paper.parisiCDFDistance μ (ν j) + E j) := by
    have hend : (q : ℝ) + (T : ℝ) = 1 := by rw [hT]; ring
    rw [intervalIntegral.integral_comp_add_left, add_zero, hend]
    refine (intervalIntegral.integral_mono_interval q.property.1 q.property.2 le_rfl
      (.of_forall (ha0 j)) (hai j 0 1)).trans_eq ?_
    rw [vectorMeasureDrift_envelope_integral (ν j) μ β t (E j)]
    simp only [Paper.parisiCDFDistance, abs_sub_comm, c]
  have hb (j : ℕ) :
      dist (vectorRestartState (ν j) β t ht q p x T w) (vectorRestartState μ β t ht q p x T w) ≤
        (c * (Real.sqrt n * Paper.parisiCDFDistance μ (ν j) + E j)) *
          Real.exp (c * n * (T : ℝ)) := by
    have hshift : IntervalIntegrable (fun u => a j ((q : ℝ) + u)) volume 0 T := by
      simpa only [add_comm (q : ℝ), sub_self, hT] using
        (hai j (q : ℝ) 1).comp_add_right (q : ℝ)
    have hgrad (v : Level) (p' : Couplings n × ℝ) (y : Field n) :
        ‖vectorMeasureGradient (ν j) β t v p' y - vectorMeasureGradient μ β t v p' y‖ ≤ E j := by
      rw [← dist_eq_norm, show ν j = Paper.parisiGridMeasure μ (vectorDyadicIndex j) from rfl,
        vectorMeasureGradient_grid_eq_finite μ j β t ht]
      exact vectorDyadicTailGradient_limit_dist_le μ β t ht v j p' y
    have h := norm_vectorAdditiveState_sub_le_of_L1Drift
      (vectorRestartDriftData (ν j) β t ht q p) (vectorRestartDriftData μ β t ht q p)
      (Real.sqrt c) x T (fun u => a j ((q : ℝ) + u)) hshift
      (fun u _ => ha0 j _) (fun r _ _ y => by
        have hd := norm_vectorMeasureDrift_sub_le (ν j) μ β t ht (E j) (hE j) hgrad
          ((q : ℝ).toNNReal + r) p y
        change _ ≤ a j (((q : ℝ).toNNReal + r : ℝ≥0) : ℝ) at hd
        rwa [NNReal.coe_add, Real.coe_toNNReal _ q.property.1] at hd)
      T le_rfl w
    rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (hell j) (Real.exp_nonneg _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have hCDF := (Paper.tendsto_parisiCDFDistance_grid μ).comp tendsto_vectorDyadicIndex
  simpa only [Function.comp_def, ν, E, mul_zero, add_zero, zero_mul] using
    (((hCDF.const_mul (Real.sqrt n)).add (tendsto_vectorDyadicGradientError n β t)).const_mul c).mul_const
      (Real.exp (c * n * (T : ℝ)))

private theorem continuous_fixed_terminal_mean {n : ℕ} (β t : ℝ) (p : Couplings n × ℝ)
    (d : Configuration n → ℝ) :
    Continuous (fun y : Field n => terminalMean (vectorTerminalExponent n β t p y) d) := by
  let F : VectorState n → ℝ := fun s => terminalMean (vectorTerminalExponent n β t s.1 s.2) d
  let embed : Field n → VectorState n := fun y => (p, y)
  have hF : Continuous F := continuous_vectorTerminalMean_joint (n := n) β t d
  have he : Continuous embed := continuous_const.prodMk continuous_id
  have hc : Continuous (F ∘ embed) := hF.comp he
  simpa only [F, embed, Function.comp_def] using hc

set_option maxHeartbeats 600000 in
private theorem integral_restart_spin {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (q : Level) (p : Couplings n × ℝ) (x : Field n) (i : Fin n) :
    (∫ w, terminalMean (vectorTerminalExponent n β t p
      (vectorRestartState μ β t ht.le q p x (vectorRestartHorizon q) w))
      (fun σ => Paper.spinSign (σ i)) ∂vectorDisorderBrownianMeasure n) =
        vectorMeasureGradient μ β t q p x i := by
  let d : Configuration n → ℝ := fun σ => Paper.spinSign (σ i)
  let f : Field n → ℝ := fun y => terminalMean (vectorTerminalExponent n β t p y) d
  have hf : Continuous f := continuous_fixed_terminal_mean β t p d
  have hfb (y : Field n) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact terminalMean_bound _ d 1 (fun σ => (Paper.abs_spinSign (σ i)).le)
  let H (ν : Paper.ParisiMeasure) (w : VectorDisorderBrownianSample n) :=
    f (vectorRestartState ν β t ht.le q p x (vectorRestartHorizon q) w)
  let grid (j : ℕ) := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  change (∫ w, H μ w ∂vectorDisorderBrownianMeasure n) = _
  have hlim : Tendsto (fun j => vectorDyadicTailGradient μ β t q j p x i) atTop
      (𝓝 (vectorMeasureGradient μ β t q p x i)) :=
    ((EuclideanSpace.proj i).continuous.tendsto (vectorMeasureGradient μ β t q p x)).comp
      (tendsto_vectorDyadicTailGradient μ β t ht.le q p x)
  have hleft : Tendsto (fun j => ∫ w, H (grid j) w ∂vectorDisorderBrownianMeasure n) atTop
      (𝓝 (∫ w, H μ w ∂vectorDisorderBrownianMeasure n)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro j
      have hstate : Measurable (vectorRestartState (grid j) β t ht.le q p x (vectorRestartHorizon q)) :=
        (measurable_uncurry_vectorRestartState (grid j) β t ht.le q p x).of_uncurry_left
      exact (hf.measurable.comp hstate).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact .of_forall fun w => hfb _
    · exact .of_forall fun w =>
        (hf.tendsto (vectorRestartState μ β t ht.le q p x (vectorRestartHorizon q) w)).comp
          (tendsto_grid_restart_state μ β t ht.le q p x w)
  have hg (j : ℕ) : (∫ w, H (grid j) w ∂vectorDisorderBrownianMeasure n) =
      vectorDyadicTailGradient μ β t q j p x i :=
    integral_grid_restart_spin μ β t hβ ht q p x i j
  exact tendsto_nhds_unique (hleft.congr' (.of_forall hg)) hlim

set_option maxHeartbeats 600000 in

private theorem integral_endpoint_spin {n : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (q : Level) (p : Couplings n × ℝ) (x : Field n) (i : Fin n) :
    (∫ σ : Configuration n, Paper.spinSign (σ i)
      ∂cavityVectorEndpointSpinKernel (n := n) μ β t ht.le q (p, x)) =
        vectorMeasureGradient μ β t q p x i := by
  let d : Configuration n → ℝ := fun σ => Paper.spinSign (σ i)
  let f : Field n → ℝ := fun y => terminalMean (vectorTerminalExponent n β t p y) d
  let T := vectorRestartHorizon q
  let drift := vectorMeasureDriftData (n := n) μ β t ht.le
  let noise := Real.sqrt ((1 - t) * β ^ 2)
  have hf : Measurable f := (continuous_fixed_terminal_mean β t p d).measurable
  have hT : (T : ℝ) = 1 - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  let advance (w : VectorWienerPath n) (r : ℝ) :=
    vectorNoiseRestartStatePath drift noise q ((p, x), w) r
  calc
    _ = ∫ w, f (advance w (1 - (q : ℝ))) ∂vectorWienerMeasure n :=
      cavityVectorEndpointSpinKernel_mean μ β t ht.le q d (p, x)
    _ = ∫ w, f (advance w T) ∂vectorWienerMeasure n :=
      integral_congr_ae (.of_forall fun w => congrArg (f ∘ advance w) hT.symm)
    _ = ∫ w, f (vectorRestartState μ β t ht.le q p x T w) ∂vectorDisorderBrownianMeasure n :=
      integral_vectorNoiseRestartStatePath_eq_fresh drift noise q p x T le_rfl f hf
    _ = _ := integral_restart_spin μ β t hβ ht q p x i

private theorem condExp_finite_draw {Ω Y : Type} [m : MeasurableSpace Ω]
    [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (H : MeasurableSpace Ω)
    (draw : Ω → Y) (hdraw : Measurable[m] draw) (K : Ω → Measure Y)
    (hK : ∀ ω, IsProbabilityMeasure (K ω))
    (hAtoms : ∀ a : Y, Q[({a} : Set Y).indicator (fun _ => (1 : ℝ)) ∘ draw | H] =ᵐ[Q]
      (fun ω => (K ω).real {a})) (d : Y → ℝ) :
    Q[d ∘ draw | H] =ᵐ[Q] (fun ω => ∫ a, d a ∂K ω) := by
  classical
  let X (a : Y) : Ω → ℝ := ({a} : Set Y).indicator (fun _ => 1) ∘ draw
  let Z (a : Y) : Ω → ℝ := d a • X a
  have hZ (a : Y) : Integrable (Z a) Q := by
    have hX : Measurable[m] (X a) := (measurable_of_finite _).comp hdraw
    refine @bounded_real_integrable Ω m Q _ (Z a) (hX.const_smul (d a)) ‖d a‖ ?_
    intro ω
    simp only [Z, X, Function.comp_apply, Pi.smul_apply, indicator_apply]
    split <;> simp [smul_eq_mul]
  have hsum : d ∘ draw = ∑ a, Z a := by
    funext ω
    simp only [Z, X, Finset.sum_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      indicator_apply, mem_singleton_iff, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  have hterms : ∀ᵐ ω ∂Q, ∀ a, Q[Z a | H] ω = (K ω).real {a} • d a := by
    apply ae_all_iff.mpr
    intro a
    filter_upwards [condExp_smul (μ := Q) (d a) (X a) H, hAtoms a] with ω hω hA
    change Q[Z a | H] ω = d a * Q[X a | H] ω at hω
    change Q[X a | H] ω = (K ω).real {a} at hA
    rw [hω, hA, smul_eq_mul, mul_comm]
  rw [hsum]
  refine (condExp_finsetSum (fun a _ => hZ a) H).trans ?_
  filter_upwards [hterms] with ω hω
  let _ := hK ω
  rw [integral_fintype (Integrable.of_finite (f := d) (μ := K ω))]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _ => hω a)

public theorem receiveProjectionEstimatesActualUnaryReceiver_of_deps :
    RowKernelStatement → JointSpinVersionStatement → ReceivingRuleUnusedPairStatement →
    ReceivingRuleCancellationStatement → ReceiveProjectionEstimatesActualUnaryReceiverStatement := by
  intro _ _ _ hcancel
  intro D hρ Ω m P F hee z g x draw _ _ hcompat
  let Q := P.toMeasure
  let O : Ω → ℝ := fun ω => overlap D.N (draw ω).1 (draw ω).2
  let C : Ω → ℝ := fun ω => enteringSelf D z (g ω) (x ω)
  let r := O - C
  change Integrable r Q ∧ Q[r | F.kept] =ᵐ[Q] 0 ∧
    ∀ W B, Measurable[F.kept] W → (∀ ω, |W ω| ≤ B) →
      Q[(fun ω => W ω * r ω) | F.early] =ᵐ[Q] 0
  let _ : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P : Measure Ω))
  let K (ω : Ω) := receivingPairKernel D z (g ω) (x ω)
  obtain ⟨hek, hkm, hdraw, _, hK, hEvents⟩ := hcompat
  have hlt : oldTime D < 1 := by unfold oldTime; linarith
  let obs : Configuration D.N × Configuration D.N → ℝ := fun a => overlap D.N a.1 a.2
  have hmean (ω : Ω) : (∫ a, obs a ∂K ω) = C ω := by
    let _ := hK ω
    let S := receivingSpinKernel D z (g ω) (x ω)
    let c := vectorMeasureGradient D.profile.val D.β (oldTime D) z (g ω, 0) (WithLp.toLp 2 (x ω))
    have hprod (i : Fin D.N) :
        (∫ a : Configuration D.N × Configuration D.N,
          Paper.spinSign (a.1 i) * Paper.spinSign (a.2 i) ∂K ω) = (c i) ^ 2 := by
      have hspin : (∫ σ : Configuration D.N, Paper.spinSign (σ i) ∂S) = c i :=
        integral_endpoint_spin D.profile.val D.β (oldTime D) D.positiveBeta.ne' hlt z
          (g ω, 0) (WithLp.toLp 2 (x ω)) i
      change (∫ a : Configuration D.N × Configuration D.N,
        Paper.spinSign (a.1 i) * Paper.spinSign (a.2 i) ∂S.prod S) = _
      rw [integral_prod_mul (fun σ : Configuration D.N => Paper.spinSign (σ i))
        (fun σ : Configuration D.N => Paper.spinSign (σ i)), hspin, pow_two]
    change (∫ a : Configuration D.N × Configuration D.N,
      (1 / (D.N : ℝ)) * ∑ i, Paper.spinSign (a.1 i) * Paper.spinSign (a.2 i) ∂K ω) =
      (∑ i, (c i) ^ 2) / (D.N : ℝ)
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => Integrable.of_finite)]
    simp only [hprod, div_eq_mul_inv, one_mul]
    exact mul_comm ((D.N : ℝ)⁻¹) (∑ i : Fin D.N, (c i) ^ 2)
  have hO : Q[O | F.kept] =ᵐ[Q] C := by
    refine (condExp_finite_draw Q F.kept draw hdraw K hK ?_ obs).trans (.of_forall hmean)
    intro a
    refine (condExp_congr_ae (m := F.kept) (.of_forall fun ω => ?_)).trans
      (hEvents {a} (measurableSet_singleton a)).2
    by_cases h : draw ω ∈ ({a} : Set (Configuration D.N × Configuration D.N))
    · simp only [Function.comp_apply, indicator_of_mem h, ite_eq_left h]
    · simp only [Function.comp_apply, indicator_of_notMem h, ite_eq_right h]
  have hOi : Integrable O Q :=
    bounded_real_integrable O ((measurable_of_finite obs).comp hdraw) 1 (fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_vectorOverlap_le_one D.positiveSize (draw ω).1 (draw ω).2)
  have hCi : Integrable C Q := integrable_condExp.congr hO
  have hC : Q[C | F.kept] =ᵐ[Q] C :=
    (condExp_congr_ae (m := F.kept) hO.symm).trans
      ((condExp_condExp_of_le le_rfl hkm).trans hO)
  have hr : Integrable r Q := hOi.sub hCi
  have hzero : Q[r | F.kept] =ᵐ[Q] 0 := by
    refine (condExp_sub hOi hCi _).trans ?_
    filter_upwards [hO, hC] with ω h₁ h₂
    simp only [Pi.sub_apply, Pi.zero_apply, h₁, h₂, sub_self]
  refine ⟨hr, hzero, ?_⟩
  intro W B hW hB
  exact ((@hcancel Ω m Q _ F.early F.kept (hee.trans hek) hkm r hr).mpr hzero)
    W hW ⟨B, .of_forall hB⟩

end SKUpper
