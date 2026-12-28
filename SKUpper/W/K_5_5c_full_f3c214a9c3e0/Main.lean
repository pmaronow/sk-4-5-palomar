module
public import SKUpper.Statements.II.HighTail
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.MomentTailGoals

noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators ENNReal Function NNReal

namespace SKUpper

private theorem integrable_bounded_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} {B : ℝ}
    (hX : Measurable X) (h₀ : ∀ z, 0 ≤ X z) (hB : ∀ z, X z ≤ B) :
    Integrable X P :=
  (integrable_const B).mono' hX.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (h₀ z)] using hB z

private theorem fourth_of_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (h₀ : ∀ z, 0 ≤ X z) (h₂ : ∀ z, X z ≤ 2)
    {N : ℕ} (hN : 0 < N) {a B : ℝ} (ha : (N : ℝ)⁻¹ ≤ a) (hB : 0 ≤ B)
    (ht : ∀ y : ℝ, a ≤ y → y ≤ 2 → P.real {z | y < X z} ≤ B / y^4) :
    (∫ z, X z^4 ∂P) ≤ a * (∫ z, X z^3 ∂P) + 8 * B * logSize N := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha₀ := (inv_pos.mpr hn).trans_le ha
  have hL : 1 ≤ logSize N := by
    unfold logSize
    linarith [Real.log_nonneg (show 1 ≤ 2 + (N : ℝ) by linarith)]
  have hi (k : ℕ) : Integrable (fun z => X z^k) P :=
    integrable_bounded_nonneg (hX.pow_const k) (fun z => pow_nonneg (h₀ z) _)
      (fun z => pow_le_pow_left₀ (h₀ z) (h₂ z) _)
  by_cases ha₂ : a ≤ 2
  · let F : Ω → ℝ := fun z => max (X z^4 - a^4) 0
    let b : ℝ := 16 - a^4
    have hb : 0 ≤ b := by
      have := pow_le_pow_left₀ ha₀.le ha₂ 4
      norm_num at this
      exact sub_nonneg.mpr this
    have hF₀ (z : Ω) : 0 ≤ F z := le_max_right _ _
    have hFb (z : Ω) : F z ≤ b := by
      apply max_le _ hb
      have := pow_le_pow_left₀ (h₀ z) (h₂ z) 4
      norm_num at this
      exact sub_le_sub_right this _
    have hFi : Integrable F P :=
      integrable_bounded_nonneg (((hX.pow_const 4).sub_const _).max measurable_const) hF₀ hFb
    have hFint : (∫ z, F z ∂P) ≤ 8 * B * logSize N := by
      let T : ℝ → ℝ := fun t => P.real {z | t < F z}
      have hT : ∫ z, F z ∂P = ∫ t in Ioc 0 b, T t := by
        rw [hFi.integral_eq_integral_Ioc_meas_le
          (Filter.Eventually.of_forall hF₀) (Filter.Eventually.of_forall hFb)]
        apply integral_congr_ae
        filter_upwards [meas_le_ae_eq_meas_lt P (volume.restrict (Ioc 0 b)) F] with t ht'
        exact congrArg ENNReal.toReal ht'
      have hcont : ContinuousOn (fun t : ℝ => B / (t + a^4)) (Icc 0 b) :=
        continuousOn_const.div (continuous_id.add_const _).continuousOn fun t h =>
          (add_pos_of_nonneg_of_pos h.1 (pow_pos ha₀ _)).ne'
      have hdom : (∫ t in Ioc 0 b, T t) ≤ ∫ t in Ioc 0 b, B / (t + a^4) := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun _ => measureReal_nonneg
        · exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        · change ∀ᵐ t ∂volume.restrict (Ioc 0 b), T t ≤ B / (t + a^4)
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun t ht' => ?_
          have ht₀ : 0 < t := ht'.1
          let y := (t + a^4) ^ ((4 : ℝ)⁻¹)
          have hy₀ : 0 ≤ y := Real.rpow_nonneg (by positivity) _
          have hy4 : y^4 = t + a^4 := by
            exact Real.rpow_inv_natCast_pow (n := 4) (by positivity) (by norm_num)
          have hay : a ≤ y := by
            apply le_of_not_gt
            intro h
            have := pow_lt_pow_left₀ h hy₀ (by decide : 4 ≠ 0)
            rw [hy4] at this
            linarith
          have hy₂ : y ≤ 2 := by
            apply le_of_not_gt
            intro h
            have := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 2) (by decide : 4 ≠ 0)
            rw [hy4] at this
            have := ht'.2
            dsimp [b] at this
            norm_num at *
            linarith
          have he : {z | t < F z} = {z | y < X z} := by
            ext z
            simp only [mem_ofPred_eq, F, lt_max_iff, not_lt.mpr ht₀.le, or_false]
            rw [lt_sub_iff_add_lt, ← hy4]
            exact pow_lt_pow_iff_left₀ hy₀ (h₀ z) (by decide : 4 ≠ 0)
          simpa only [T, he, hy4] using ht y hay hy₂
      have hlog : Real.log (16 / a^4) ≤ 8 * logSize N := by
        have hinv : a⁻¹ ≤ (N : ℝ) := (inv_le_comm₀ ha₀ hn).mpr ha
        have hr : 2 / a ≤ 2 * (N : ℝ) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (by norm_num)
        have hr4 : 16 / a^4 ≤ (2 * (N : ℝ))^4 := by
          rw [← show (2 : ℝ)^4 = 16 by norm_num, ← div_pow]
          exact pow_le_pow_left₀ (by positivity) hr _
        have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (show 2 ≤ 2 + (N : ℝ) by linarith)
        have hlogn := Real.log_le_log hn (show (N : ℝ) ≤ 2 + (N : ℝ) by linarith)
        calc
          _ ≤ Real.log ((2 * (N : ℝ))^4) := Real.log_le_log (by positivity) hr4
          _ = 4 * (Real.log 2 + Real.log (N : ℝ)) := by
            rw [Real.log_pow, Real.log_mul (by norm_num) hn.ne']
            norm_num
          _ ≤ _ := by unfold logSize; linarith
      have hex : (∫ t in Ioc 0 b, B / (t + a^4)) = B * Real.log (16 / a^4) := by
        rw [← intervalIntegral.integral_of_le hb]
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹),
          integral_inv_of_pos (by positivity) (add_pos_of_nonneg_of_pos hb (pow_pos ha₀ _))]
        simp [b, div_eq_mul_inv]
      rw [hT]
      exact hdom.trans (hex ▸ (mul_le_mul_of_nonneg_left hlog hB).trans_eq (by ring))
    calc
      _ ≤ ∫ z, a * X z^3 + F z ∂P := by
        apply integral_mono (hi 4) ((hi 3).const_mul a |>.add hFi)
        intro z
        change X z^4 ≤ a * X z^3 + F z
        by_cases hz : X z ≤ a
        · have := mul_le_mul_of_nonneg_right hz (pow_nonneg (h₀ z) 3)
          rw [pow_succ, mul_comm]
          linarith [hF₀ z]
        · have h := pow_le_pow_left₀ ha₀.le (le_of_not_ge hz) 3
          have h' := mul_le_mul_of_nonneg_left h ha₀.le
          have hF := le_max_left (X z^4 - a^4) 0
          change X z^4 - a^4 ≤ F z at hF
          rw [show a * a^3 = a^4 by ring] at h'
          linarith
      _ ≤ _ := by
        rw [integral_add ((hi 3).const_mul a) hFi, integral_const_mul]
        exact add_le_add_right hFint _
  · have h := integral_mono (hi 4) ((hi 3).const_mul a) fun z => by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right ((h₂ z).trans (le_of_not_ge ha₂)) (pow_nonneg (h₀ z) 3)
    rw [integral_const_mul] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))

private local instance physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private local instance replicaLaw_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (replicaLaw D q) :=
  vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private abbrev ReplicaSample (D : Trial) := Sample D × (Configuration D.N × Configuration D.N)

private theorem measurable_selfOverlap (D : Trial) :
    Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro z
    exact ((continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D)
      (oldTimeBound D) z.1).norm.pow 2).div_const _
  · exact measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D)

private theorem measurable_expectedSelfOverlap (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem selfOverlap_bounds (D : Trial) (q : Level) (z : Sample D) :
    0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
  vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z

private theorem expectedSelfOverlap_bounds (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private def replicaDeviation (D : Trial) (c : Level × Sample D → ℝ)
    (p : Level × ReplicaSample D) : ℝ :=
  |overlap D.N p.2.2.1 p.2.2.2 - c (p.1, p.2.1)|

private theorem measurable_replicaDeviation (D : Trial) {c : Level × Sample D → ℝ}
    (hc : Measurable c) : Measurable (replicaDeviation D c) :=
  (((measurable_of_finite (fun s : Configuration D.N × Configuration D.N =>
    overlap D.N s.1 s.2)).comp measurable_snd.snd).sub
    (hc.comp (measurable_fst.prodMk measurable_snd.fst))).abs

private theorem replicaDeviation_le (D : Trial) {c : Level × Sample D → ℝ}
    (hc : ∀ p, 0 ≤ c p ∧ c p ≤ 1) (p : Level × ReplicaSample D) :
    replicaDeviation D c p ≤ 2 := by
  have h := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize p.2.2.1 p.2.2.2)
  exact abs_le.mpr ⟨by linarith [(hc (p.1, p.2.1)).2], by linarith [(hc (p.1, p.2.1)).1]⟩

private theorem centeredSelf_abs_le (D : Trial) (p : Level × Sample D) :
    |centeredSelf D p.1 p.2| ≤ 2 := by
  have hs := selfOverlap_bounds D p.1 p.2
  have hm := expectedSelfOverlap_bounds D p.1
  unfold centeredSelf
  exact abs_le.mpr ⟨by linarith [hs.1, hm.2], by linarith [hs.2, hm.1]⟩

private theorem measurable_centeredSelf (D : Trial) :
    Measurable (fun p : Level × Sample D => centeredSelf D p.1 p.2) :=
  (measurable_selfOverlap D).sub ((measurable_expectedSelfOverlap D).comp measurable_fst)

private theorem measurable_restart_end {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ) :
    Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ))) := by
  let d' (q : Level) := vectorTimeShiftDriftData d (q : ℝ).toNNReal
  let f (p : Level × VectorNoiseInitialData n) := vectorContinuousNoiseDrift (d' p.1) σ p.2
  let E := (ℝ × Field n) × (Level × VectorNoiseInitialData n)
  have hf : Measurable (fun p : E => f p.2 p.1.1 p.1.2) := by
    have hq : Measurable (fun p : E => (p.2.1 : ℝ).toNNReal) :=
      continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_snd.fst)
    have hr : Measurable (fun p : E => p.1.1.toNNReal) :=
      continuous_real_toNNReal.measurable.comp measurable_fst.fst
    have hnoise : Measurable (fun p : E => vectorContinuousNoise p.2.2.2 p.1.1) :=
      continuous_vectorContinuousNoise.measurable.comp (measurable_fst.fst.prodMk measurable_snd.snd.snd)
    have hx : Measurable (fun p : E => p.2.2.1.2 + p.1.2 + σ • vectorContinuousNoise p.2.2.2 p.1.1) :=
      (measurable_snd.snd.fst.snd.add measurable_fst.snd).add (hnoise.const_smul σ)
    exact d.measurable.comp ((hq.add hr).prodMk (measurable_snd.snd.fst.fst.prodMk hx))
  have hm := VectorIntegralPicard.measurable_uncurry_solution_compProj
    (show (0 : ℝ) ≤ (1 : ℝ≥0) from zero_le_one) (0 : Field n) f
    (fun p => bounded_vectorContinuousNoiseDrift (d' p.1) σ p.2) hf
  have hstate : Measurable (fun p : ℝ × (Level × VectorNoiseInitialData n) =>
      vectorNoiseStatePath (d' p.2.1) σ 1 p.2.2 p.1) :=
    (measurable_snd.snd.fst.snd.add hm).add
      ((continuous_vectorContinuousNoise.measurable.comp
        (measurable_fst.prodMk measurable_snd.snd.snd)).const_smul σ)
  have hmeas : Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseStatePath (d' p.1) σ 1 p.2 (1 - (p.1 : ℝ))) :=
    hstate.comp ((measurable_const.sub (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_id)
  have he (p : Level × VectorNoiseInitialData n) :
      vectorNoiseStatePath (d' p.1) σ 1 p.2 (1 - (p.1 : ℝ)) =
        vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ)) := by
    have hH : (vectorRestartHorizon p.1 : ℝ) = 1 - (p.1 : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr p.1.property.2)
    have hle : (vectorRestartHorizon p.1 : ℝ) ≤ (1 : ℝ≥0) := by
      rw [hH, NNReal.coe_one]
      linarith [p.1.property.1]
    exact vectorNoiseStatePath_unique (d' p.1) σ (vectorRestartHorizon p.1) p.2
      (vectorNoiseStatePath (d' p.1) σ 1 p.2) (continuous_vectorNoiseStatePath _ _ _ _)
      (fun r hr => vectorNoiseStatePath_equation _ _ _ _ r ⟨hr.1, hr.2.trans hle⟩)
      _ ⟨sub_nonneg.mpr p.1.property.2, hH.ge⟩
  simpa only [he] using hmeas

private theorem measurable_endpointAdvance (D : Trial) :
    Measurable (fun p : (Level × VectorState D.N) × VectorWienerPath D.N =>
      cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D)
        p.1.1 (p.1.2, p.2)) := by
  unfold cavityVectorEndpointAdvance
  exact measurable_fst.snd.fst.prodMk ((measurable_restart_end _ _).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))

private def entranceState (D : Trial) (q : Level) (z : Sample D) : VectorState D.N :=
  vectorMeasureJointState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1

private def endpointFromSample (D : Trial) (p : (Level × Sample D) × VectorWienerPath D.N) :
    VectorState D.N :=
  cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D)
    p.1.1 (entranceState D p.1.1 p.1.2, p.2)

private theorem measurable_entranceState (D : Trial) :
    Measurable (fun p : Level × Sample D => entranceState D p.1 p.2) := by
  have hq : Measurable (fun q : Level => (q : ℝ).toNNReal) :=
    continuous_real_toNNReal.measurable.comp measurable_subtype_coe
  let input : Level × Sample D → ℝ≥0 × VectorDisorderBrownianSample D.N :=
    fun p => ((p.1 : ℝ).toNNReal, p.2.1)
  have hinput : Measurable input := (hq.comp measurable_fst).prodMk measurable_snd.fst
  have hm := (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp hinput
  unfold entranceState vectorMeasureJointState
  exact measurable_snd.fst.fst.prodMk hm

private theorem measurable_endpointFromSample (D : Trial) : Measurable (endpointFromSample D) := by
  have h : Measurable (fun p : Level × Sample D => (p.1, entranceState D p.1 p.2)) :=
    measurable_fst.prodMk (measurable_entranceState D)
  unfold endpointFromSample
  exact (measurable_endpointAdvance D).comp ((h.comp measurable_fst).prodMk measurable_snd)

private def jointTerminal (D : Trial) : Kernel (Level × Sample D) (Configuration D.N) :=
  (terminalSpinKernel
    (fun p : VectorState D.N => vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))) ∘ₖ
      independentNoiseKernel (vectorWienerMeasure D.N) (endpointFromSample D)

private local instance jointTerminal_markov (D : Trial) : IsMarkovKernel (jointTerminal D) := by
  let : IsMarkovKernel (independentNoiseKernel (vectorWienerMeasure D.N) (endpointFromSample D)) :=
    isMarkovKernel_independentNoiseKernel _ _ (measurable_endpointFromSample D)
  unfold jointTerminal
  infer_instance

private theorem jointTerminal_apply (D : Trial) (q : Level) (z : Sample D) :
    jointTerminal D (q, z) =
      cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
        (entranceState D q z) := by
  apply Measure.ext
  intro s hs
  rw [jointTerminal, cavityVectorEndpointSpinKernel,
    Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs,
    independentNoiseKernel_apply _ _ (measurable_endpointFromSample D),
    independentNoiseKernel_apply _ _ (measurable_cavityVectorEndpointAdvance D.profile.val D.β
      (oldTime D) (oldTimeBound D) q)]
  rfl

private theorem measurable_replica_integral {Q Ω S : Type*}
    [MeasurableSpace Q] [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] (K : Kernel (Q × Ω) S) [IsMarkovKernel K]
    (J : Q → Kernel Ω S) (hJ : ∀ q, IsMarkovKernel (J q))
    (hK : ∀ q, ∀ᵐ z ∂P, J q z = K (q, z))
    (f : Q × (Ω × (S × S)) → ℝ) (hf : Measurable f)
    (hi : ∀ q, Integrable (fun z => f (q, z)) (P ⊗ₘ (J q ×ₖ J q))) :
    Measurable (fun q => ∫ z, f (q, z) ∂(P ⊗ₘ (J q ×ₖ J q))) := by
  let g := fun p : (Q × Ω) × (S × S) => f (p.1.1, (p.1.2, p.2))
  have hg : Measurable g :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have he (q : Q) :
      (∫ z, f (q, z) ∂(P ⊗ₘ (J q ×ₖ J q))) = ∫ z, ∫ s, g ((q, z), s) ∂(K ×ₖ K) (q, z) ∂P := by
    let : IsMarkovKernel (J q) := hJ q
    rw [Measure.integral_compProd (hi q)]
    apply integral_congr_ae
    filter_upwards [hK q] with z hz
    simp only [g, Kernel.prod_apply, hz]
  simp_rw [he]
  exact (hg.stronglyMeasurable.integral_kernel_prod_right' (κ := K ×ₖ K)).integral_prod_right.measurable

private theorem measurable_replica_power (D : Trial) (k : ℕ)
    {c : Level × Sample D → ℝ} (hc : Measurable c) (hb : ∀ p, 0 ≤ c p ∧ c p ≤ 1) :
    Measurable (fun q : Level => ∫ z, replicaDeviation D c (q, z)^k ∂replicaLaw D q) := by
  let f := fun p : Level × ReplicaSample D => replicaDeviation D c p ^ k
  have hf : Measurable f := (measurable_replicaDeviation D hc).pow_const k
  have hK (q : Level) : ∀ᵐ z ∂physicalLaw D, terminalKernel D q z = jointTerminal D (q, z) := by
    filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint
      (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
    exact hz.trans (jointTerminal_apply D q z).symm
  change Measurable (fun q => ∫ z, f (q, z) ∂(physicalLaw D ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)))
  refine measurable_replica_integral (physicalLaw D) (jointTerminal D) (terminalKernel D) ?_ hK f hf ?_
  · intro q
    exact vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  · intro q
    change Integrable (fun z => f (q, z)) (replicaLaw D q)
    exact integrable_bounded_nonneg (hf.comp measurable_prodMk_left)
      (fun z => pow_nonneg (abs_nonneg _) _)
      (fun z => pow_le_pow_left₀ (abs_nonneg _) (replicaDeviation_le D hb (q, z)) _)

private theorem measurable_momentPower (D : Trial) (test : MomentTest) (k : ℕ) :
    Measurable (fun q => momentPower D q test k) := by
  cases test with
  | overlap =>
    exact measurable_replica_power D k ((measurable_expectedSelfOverlap D).comp measurable_fst)
      (fun p => expectedSelfOverlap_bounds D p.1)
  | self =>
    exact ((measurable_centeredSelf D).abs.pow_const k).stronglyMeasurable.integral_prod_right.measurable
  | thermal =>
    exact measurable_replica_power D k (measurable_selfOverlap D)
      (fun p => selfOverlap_bounds D p.1 p.2)

private theorem momentPower_bounds (D : Trial) (q : Level) (test : MomentTest) (k : ℕ) :
    0 ≤ momentPower D q test k ∧ momentPower D q test k ≤ (2 : ℝ)^k := by
  have bounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → ℝ) (h₀ : ∀ z, 0 ≤ X z) (h₂ : ∀ z, X z ≤ 2) :
      0 ≤ (∫ z, X z^k ∂P) ∧ (∫ z, X z^k ∂P) ≤ (2 : ℝ)^k := by
    refine ⟨integral_nonneg (fun z => pow_nonneg (h₀ z) _), ?_⟩
    simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => pow_nonneg (h₀ z) k)
      (integrable_const (μ := P) ((2 : ℝ)^k)) (Filter.Eventually.of_forall fun z =>
        pow_le_pow_left₀ (h₀ z) (h₂ z) k)
  cases test with
  | overlap =>
    exact bounds (replicaLaw D q) (fun z => replicaDeviation D (fun p => expectedSelfOverlap D p.1) (q, z))
      (fun z => abs_nonneg _) (fun z => replicaDeviation_le D (fun p => expectedSelfOverlap_bounds D p.1) (q, z))
  | self =>
    exact bounds (physicalLaw D) (fun z => |centeredSelf D q z|)
      (fun z => abs_nonneg _) (fun z => centeredSelf_abs_le D (q, z))
  | thermal =>
    exact bounds (replicaLaw D q) (fun z => replicaDeviation D (fun p => selfOverlap D p.1 p.2) (q, z))
      (fun z => abs_nonneg _) (fun z => replicaDeviation_le D (fun p => selfOverlap_bounds D p.1 p.2) (q, z))

private theorem momentPower_fourth_of_tail (D : Trial) (q : Level) (test : MomentTest)
    {a B : ℝ} (ha : (D.N : ℝ)⁻¹ ≤ a) (hB : 0 ≤ B)
    (ht : ∀ y : ℝ, a ≤ y → y ≤ 2 → momentTail D q test y ≤ B / y^4) :
    momentPower D q test 4 ≤ a * momentPower D q test 3 + 8 * B * logSize D.N := by
  cases test with
  | overlap =>
    exact fourth_of_tail
      ((measurable_replicaDeviation D ((measurable_expectedSelfOverlap D).comp measurable_fst)).comp
        (measurable_prodMk_left (x := q)))
      (fun z => abs_nonneg _) (fun z => replicaDeviation_le D (fun p => expectedSelfOverlap_bounds D p.1) (q, z))
      D.positiveSize ha hB ht
  | self =>
    exact fourth_of_tail ((measurable_centeredSelf D).abs.comp (measurable_prodMk_left (x := q)))
      (fun z => abs_nonneg _) (fun z => centeredSelf_abs_le D (q, z))
      D.positiveSize ha hB ht
  | thermal =>
    exact fourth_of_tail
      ((measurable_replicaDeviation D (measurable_selfOverlap D)).comp (measurable_prodMk_left (x := q)))
      (fun z => abs_nonneg _) (fun z => replicaDeviation_le D (fun p => selfOverlap_bounds D p.1 p.2) (q, z))
      D.positiveSize ha hB ht

private local instance freeMeasure_finite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

private theorem cdf_mem (D : Trial) (q : Level) : cdf D q ∈ Icc D.s 1 :=
  ⟨scalarFloor_cdf_lower D.profile.property q.property.1, Paper.parisiCDF_le_one _ _⟩

private theorem measurable_cdf (D : Trial) : Measurable (fun q : Level => cdf D q) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem mem_cdfBand (D : Trial) (j : ℕ) (q : Level) :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  change (_ ∧ _ ∧ (_ ∨ _ ∧ _)) ↔ _
  constructor
  · rintro ⟨_, hlo, hhi | ⟨ht, he⟩⟩
    · exact ⟨hlo, hhi⟩
    · exact ⟨hlo, by rwa [he]⟩
  · exact fun ⟨hlo, hhi⟩ => ⟨hlo.trans (cdf_mem D q).2, hlo, Or.inl hhi⟩

private theorem measurable_cdfBand (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have he : cdfBand D j = {q : Level | bandValue D.s j ≤ cdf D q} ∩
      {q : Level | cdf D q < 2 * bandValue D.s j} :=
    Set.ext (mem_cdfBand D j)
  rw [he]
  exact (measurableSet_le measurable_const (measurable_cdf D)).inter
    (measurableSet_lt (measurable_cdf D) measurable_const)

private theorem bandValue_pos (D : Trial) (j : ℕ) : 0 < bandValue D.s j :=
  mul_pos (pow_pos (by norm_num) _) D.floorRange.1

private theorem bandValue_succ (D : Trial) (j : ℕ) :
    bandValue D.s (j + 1) = 2 * bandValue D.s j := by
  simp only [bandValue, pow_succ]
  ring

private theorem bandValue_mono (D : Trial) : Monotone (bandValue D.s) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) D.floorRange.1.le

private theorem exists_band (D : Trial) {x : ℝ} (hx : D.s ≤ x) :
    ∃ j, bandValue D.s j ≤ x ∧ x < 2 * bandValue D.s j := by
  have hs := D.floorRange.1
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near
    ((le_div_iff₀ hs).2 (by simpa using hx)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨j, (le_div_iff₀ hs).1 h₁, ?_⟩
  rw [← bandValue_succ]
  exact (div_lt_iff₀ hs).1 h₂

private theorem integrable_momentPower (D : Trial) (test : MomentTest) (k : ℕ) :
    Integrable (fun q => momentPower D q test k) (freeMeasure D) :=
  integrable_bounded_nonneg (measurable_momentPower D test k)
    (fun q => (momentPower_bounds D q test k).1) (fun q => (momentPower_bounds D q test k).2)

private theorem integrable_weighted_cube (D : Trial) (test : MomentTest) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Integrable (fun q : Level => (cdf D q + Δ) * momentPower D q test 3) (freeMeasure D) :=
  integrable_bounded_nonneg (B := (1 + Δ) * (2 : ℝ)^3)
    ((measurable_cdf D).add_const _ |>.mul (measurable_momentPower D test 3))
    (fun q => mul_nonneg (add_nonneg (D.floorRange.1.le.trans (cdf_mem D q).1) hΔ)
      (momentPower_bounds D q test 3).1)
    (fun q => mul_le_mul (add_le_add_left (cdf_mem D q).2 Δ)
      (momentPower_bounds D q test 3).2 (momentPower_bounds D q test 3).1 (by positivity))

private theorem weighted_cube_bound (D : Trial) (test : MomentTest) {Δ A : ℝ}
    (hΔ : 0 ≤ Δ) (hA : 0 ≤ A)
    (hc : ∀ j, (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) ≤
      A * (1 + Δ / bandValue D.s j)) :
    (∫ q, (cdf D q + Δ) * momentPower D q test 3 ∂freeMeasure D) ≤
      8 * A * (1 + Δ^2 / D.s) := by
  have hs := D.floorRange.1
  obtain ⟨J, hJ, hJ'⟩ := exists_band D (D.floorRange.2.trans (by norm_num) : D.s ≤ 1)
  let I := Finset.range (J + 1)
  have hcover : (⋃ j ∈ I, cdfBand D j) = univ := by
    ext q
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj, hj'⟩ := exists_band D (cdf_mem D q).1
    have hindex : j < J + 1 := by
      by_contra! h
      have hv := (bandValue_mono D h).trans (hj.trans (cdf_mem D q).2)
      rw [bandValue_succ] at hv
      exact (not_le_of_gt hJ') hv
    exact ⟨j, Finset.mem_range.mpr hindex, (mem_cdfBand D j q).mpr ⟨hj, hj'⟩⟩
  have hdis : Set.Pairwise (↑I) (Disjoint on cdfBand D) := by
    have hsep {i j : ℕ} (h : i < j) {q : Level} (hi : q ∈ cdfBand D i) (hj : q ∈ cdfBand D j) :
        False := by
      have hv := bandValue_mono D (Nat.succ_le_of_lt h)
      rw [bandValue_succ] at hv
      exact (not_lt_of_ge (hv.trans ((mem_cdfBand D j q).mp hj).1))
        ((mem_cdfBand D i q).mp hi).2
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun q hi hj =>
      (lt_or_gt_of_ne hij).elim (fun h => hsep h hi hj) (fun h => hsep h hj hi)
  have hband (j : ℕ) :
      (∫ q in cdfBand D j, (cdf D q + Δ) * momentPower D q test 3 ∂freeMeasure D) ≤
        4 * A * (bandValue D.s j + Δ^2 / bandValue D.s j) := by
    let v := bandValue D.s j
    have hv : 0 < v := bandValue_pos D j
    have hw : Integrable (fun q => (2 * v + Δ) * momentPower D q test 3) (freeMeasure D) :=
      (integrable_momentPower D test 3).const_mul _
    have hpoly : (2 * v + Δ) * (1 + Δ / v) ≤ 4 * (v + Δ^2 / v) := by
      apply (mul_le_mul_iff_left₀ hv).mp
      have h₁ : (1 + Δ / v) * v = v + Δ := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hv.ne']
      have h₂ : (v + Δ^2 / v) * v = v^2 + Δ^2 := by
        rw [pow_two v, add_mul, div_mul_cancel₀ _ hv.ne']
      rw [mul_assoc, h₁, mul_assoc, h₂]
      nlinarith [sq_nonneg (v - Δ), sq_nonneg v, sq_nonneg Δ]
    calc
      _ ≤ ∫ q in cdfBand D j, (2 * v + Δ) * momentPower D q test 3 ∂freeMeasure D := by
        apply integral_mono_ae (integrable_weighted_cube D test hΔ).integrableOn hw.integrableOn
        filter_upwards [ae_restrict_mem (measurable_cdfBand D j)] with q hq
        exact mul_le_mul_of_nonneg_right
          (add_le_add_left ((mem_cdfBand D j q).mp hq).2.le Δ)
          (momentPower_bounds D q test 3).1
      _ = (2 * v + Δ) * (∫ q in cdfBand D j, momentPower D q test 3 ∂freeMeasure D) :=
        integral_const_mul _ _
      _ ≤ (2 * v + Δ) * (A * (1 + Δ / v)) :=
        mul_le_mul_of_nonneg_left (hc j) (by positivity)
      _ = A * ((2 * v + Δ) * (1 + Δ / v)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly hA).trans_eq (by ring)
  have hsumv : (∑ j ∈ I, bandValue D.s j) ≤ 2 := by
    simp only [I, bandValue, ← Finset.sum_mul]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), show (2 : ℝ) - 1 = 1 by norm_num,
      div_one, sub_mul, one_mul]
    exact (sub_le_self _ hs.le).trans (by
      change bandValue D.s (J + 1) ≤ 2
      rw [bandValue_succ]
      linarith)
  have hsumInv : (∑ j ∈ I, Δ^2 / bandValue D.s j) ≤ 2 * (Δ^2 / D.s) := by
    calc
      _ = (Δ^2 / D.s) * ∑ j ∈ I, (1 / (2 : ℝ))^j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp [bandValue, div_eq_mul_inv, mul_inv_rev, inv_pow, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_geometric_two_le (J + 1)) (by positivity)).trans_eq
        (mul_comm _ _)
  calc
    _ = ∫ q in ⋃ j ∈ I, cdfBand D j, (cdf D q + Δ) * momentPower D q test 3 ∂freeMeasure D := by
      rw [hcover, setIntegral_univ]
    _ = ∑ j ∈ I, ∫ q in cdfBand D j, (cdf D q + Δ) * momentPower D q test 3 ∂freeMeasure D :=
      integral_biUnion_finset I (fun j _ => measurable_cdfBand D j) hdis
        (fun _ _ => (integrable_weighted_cube D test hΔ).integrableOn)
    _ ≤ ∑ j ∈ I, 4 * A * (bandValue D.s j + Δ^2 / bandValue D.s j) :=
      Finset.sum_le_sum fun j _ => hband j
    _ = 4 * A * ((∑ j ∈ I, bandValue D.s j) + ∑ j ∈ I, Δ^2 / bandValue D.s j) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hsumv hsumInv) (by positivity)).trans_eq
      (by ring)

public theorem W.K_5_5c_full_f3c214a9c3e0.main :
    HighTailStatement → IntegratedCubeStatement → IntegratedFourthFullOfDepsStatement := by
  intro hHigh hCube _ _ β K Cw hβ hK hCw
  obtain ⟨C₀, H, hC₀, hH, htail⟩ := hHigh β K hβ hK
  obtain ⟨Cc, hCc, hcube⟩ := hCube β K hβ hK
  let B := 8 * (1 + C₀) * Cc * (1 + Cw)
  let C := 1 + Cc + Cw + B + 8 * H
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D hD Δ hcomp hwidth test
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hM : 0 < M :=
    mul_pos hN (mul_pos (pow_pos D.positiveBeta 2) hcomp.1.2.2.1)
  have hΔ : 0 < Δ := (inv_pos.mpr hN).trans_le hcomp.2.1
  have hL : 1 ≤ L := by
    dsimp [L, logSize]
    linarith [Real.log_nonneg (show 1 ≤ 2 + (D.N : ℝ) by linarith)]
  have hL₀ := zero_lt_one.trans_le hL
  let A := Cc * L ^ Cc / M
  let R := 8 * (H / M) * L
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hweighted := weighted_cube_bound D test hΔ.le hA
    (fun j => by
      simpa only [A, div_mul_eq_mul_div, L, M] using (hcube D hD Δ hcomp test).1 j)
  have hwidth' : 1 + Δ^2 / D.s ≤ (1 + Cw) * L ^ Cw := by
    have h := add_le_add (Real.one_le_rpow hL hCw.le) hwidth
    simpa only [one_add_mul] using h
  have hae : ∀ᵐ q ∂freeMeasure D, momentPower D q test 4 ≤
      (1 + C₀) * ((cdf D q + Δ) * momentPower D q test 3) + R := by
    filter_upwards [show ∀ᵐ q ∂freeMeasure D, q ∈ freeSupport D from Measure.support_mem_ae] with q hq
    obtain ⟨j, hj, hj'⟩ := exists_band D (cdf_mem D q).1
    let a := (1 + C₀) * (cdf D q + Δ)
    have hcdf : 0 ≤ cdf D q := D.floorRange.1.le.trans (cdf_mem D q).1
    have hcdfΔ := add_nonneg hcdf hΔ.le
    have ha : (D.N : ℝ)⁻¹ ≤ a :=
      hcomp.2.1.trans ((le_add_of_nonneg_left hcdf).trans
        (le_mul_of_one_le_left hcdfΔ (by linarith)))
    have hcut : C₀ * (bandValue D.s j + Δ) ≤ a :=
      (mul_le_mul_of_nonneg_left (add_le_add_left hj Δ) hC₀.le).trans
        (mul_le_mul_of_nonneg_right (by linarith) hcdfΔ)
    have hx := momentPower_fourth_of_tail D q test ha (div_nonneg hH.le hM.le) fun y hy hy₂ => by
      have hy₀ := (inv_pos.mpr hN).trans_le (ha.trans hy)
      have := htail D hD Δ hcomp j q ((mem_cdfBand D j q).mpr ⟨hj, hj'⟩)
        hq test y hy₀ (hcut.trans hy) hy₂
      simpa only [div_div, M] using this
    simpa only [a, R, L, mul_assoc] using hx
  have hmass : (freeMeasure D).real univ ≤ 1 := by
    rw [freeMeasure, measureReal_def, parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith [D.floorRange.1]
  have hi := (integrable_weighted_cube D test hΔ.le).const_mul (1 + C₀)
  calc
    _ ≤ ∫ q, (1 + C₀) * ((cdf D q + Δ) * momentPower D q test 3) + R ∂freeMeasure D :=
      integral_mono_ae (integrable_momentPower D test 4) (hi.add (integrable_const R)) hae
    _ = (1 + C₀) * (∫ q, (cdf D q + Δ) * momentPower D q test 3 ∂freeMeasure D) +
        (freeMeasure D).real univ * R := by
      rw [integral_add hi (integrable_const R), integral_const_mul, integral_const, smul_eq_mul]
    _ ≤ (1 + C₀) * (8 * A * ((1 + Cw) * L ^ Cw)) + R := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hweighted.trans
          (mul_le_mul_of_nonneg_left hwidth' (by positivity))) (by positivity)
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass hR
    _ = (B * L ^ (Cc + Cw) + 8 * H * L) / M := by
      rw [Real.rpow_add hL₀]
      dsimp only [A, B, R]
      ring
    _ ≤ C * L ^ C / M := by
      apply div_le_div_of_nonneg_right _ hM.le
      have h₁ : L ^ (Cc + Cw) ≤ L ^ C :=
        Real.rpow_le_rpow_of_exponent_le hL (by dsimp [C]; linarith)
      have h₂ : L ≤ L ^ C := calc
        _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ L ^ C := Real.rpow_le_rpow_of_exponent_le hL (by dsimp [C]; linarith)
      calc
        _ ≤ B * L ^ C + 8 * H * L ^ C := add_le_add
          (mul_le_mul_of_nonneg_left h₁ hB.le) (mul_le_mul_of_nonneg_left h₂ (by positivity))
        _ = (B + 8 * H) * L ^ C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

end SKUpper
