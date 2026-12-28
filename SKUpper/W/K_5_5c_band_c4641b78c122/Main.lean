module
public import SKUpper.Statements.II.HighTail
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.MomentTailGoals

noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped ENNReal NNReal ProbabilityTheory

namespace SKUpper.W.K_5_5c_band_c4641b78c122

private theorem logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  have h : (1 : ℝ) ≤ 2 + (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [Real.log_nonneg h]

private theorem excess_log_bound (N : ℕ) (hN : 0 < N) {a : ℝ}
    (ha : 0 < a) (hmin : (N : ℝ)⁻¹ ≤ a) :
    Real.log ((16 + a ^ 4) / a ^ 4) ≤ 8 * logSize N := by
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinv : a⁻¹ ≤ (N : ℝ) := (inv_le_comm₀ ha hn).2 hmin
  have hratio : (16 + a ^ 4) / a ^ 4 ≤ (2 + (N : ℝ)) ^ 8 := by
    calc
      _ = 1 + (2 * a⁻¹) ^ 4 := by
        rw [add_div, div_self (by positivity : a ^ 4 ≠ 0), mul_pow, inv_pow, div_eq_mul_inv]
        ring
      _ ≤ 1 + (2 * (N : ℝ)) ^ 4 := by gcongr
      _ ≤ (1 + 2 * (N : ℝ)) ^ 4 := by
        nlinarith [sq_nonneg (N : ℝ), pow_nonneg hn.le 3]
      _ ≤ ((2 + (N : ℝ)) ^ 2) ^ 4 := by
        gcongr
        nlinarith [sq_nonneg (N : ℝ)]
      _ = _ := by ring
  have hl := Real.log_le_log (by positivity : 0 < (16 + a ^ 4) / a ^ 4) hratio
  rw [Real.log_pow] at hl
  unfold logSize
  norm_num at hl
  linarith

private theorem integrable_bounded_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hf₂ : ∀ z, f z ≤ 2) (k : ℕ) :
    Integrable (fun z => f z ^ k) P := by
  apply Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (2 ^ k)
  exact .of_forall fun z => by
    rw [Real.norm_of_nonneg (pow_nonneg (hf₀ z) _)]
    exact pow_le_pow_left₀ (hf₀ z) (hf₂ z) _

private theorem fourth_le_cube_add_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) (hf : Measurable f)
    (hf₀ : ∀ z, 0 ≤ f z) (hf₂ : ∀ z, f z ≤ 2)
    (N : ℕ) (hN : 0 < N) {a H M : ℝ} (ha : 0 < a) (hmin : (N : ℝ)⁻¹ ≤ a)
    (hH : 0 < H) (hM : 0 < M)
    (htail : ∀ y : ℝ, a ≤ y → y ≤ 2 → P.real {z | y < f z} ≤ H / (M * y ^ 4)) :
    (∫ z, f z ^ 4 ∂P) ≤ a * (∫ z, f z ^ 3 ∂P) + 8 * H * logSize N / M := by
  let g : Ω → ℝ := fun z => max (f z ^ 4 - a ^ 4) 0
  have hg₀ (z : Ω) : 0 ≤ g z := le_max_right _ _
  have hg₁ (z : Ω) : g z ≤ 16 := by
    have hp := pow_le_pow_left₀ (hf₀ z) (hf₂ z) 4
    dsimp only [g]
    norm_num at hp
    exact max_le (by linarith [pow_nonneg ha.le 4]) (by norm_num)
  have hgi : Integrable g P := by
    refine Integrable.of_bound (((hf.pow_const 4).sub measurable_const).max
      measurable_const).aestronglyMeasurable 16 (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hg₀ z)]
    exact hg₁ z
  have h3 := integrable_bounded_pow (P := P) hf hf₀ hf₂ 3
  have h4 := integrable_bounded_pow (P := P) hf hf₀ hf₂ 4
  have hsplit : (∫ z, f z ^ 4 ∂P) ≤ a * (∫ z, f z ^ 3 ∂P) + ∫ z, g z ∂P := by
    rw [← integral_const_mul, ← integral_add (h3.const_mul a) hgi]
    apply integral_mono h4 ((h3.const_mul a).add hgi)
    intro z
    change f z ^ 4 ≤ a * f z ^ 3 + g z
    by_cases hz : f z ≤ a
    · calc
        _ = f z * f z ^ 3 := by ring
        _ ≤ a * f z ^ 3 := mul_le_mul_of_nonneg_right hz (pow_nonneg (hf₀ z) _)
        _ ≤ _ := le_add_of_nonneg_right (hg₀ z)
    · have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (le_of_not_ge hz) 3) ha.le
      have hsub : f z ^ 4 - a ^ 4 ≤ g z := le_max_left _ _
      nlinarith only [hc, hsub]
  have htrunc : (∫ z, g z ∂P) = ∫ t in Ioc (0 : ℝ) 16, P.real {z | t < g z} := by
    rw [hgi.integral_eq_integral_meas_lt (.of_forall hg₀)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
      Ioc_subset_Ioi_self (.of_forall fun t ht => ?_)
    have hgt : 16 < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1, h⟩)
    have he : {z | t < g z} = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun z hz => (not_lt_of_ge ((hg₁ z).trans hgt.le)) hz)
    rw [he, measureReal_empty]
  have hmajor (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 16) :
      P.real {z | t < g z} ≤ (H / M) * (t + a ^ 4)⁻¹ := by
    let y := Real.sqrt (Real.sqrt (t + a ^ 4))
    have hp : 0 ≤ t + a ^ 4 := add_nonneg ht.1.le (pow_nonneg ha.le _)
    have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
    have hy₄ : y ^ 4 = t + a ^ 4 := by
      change (Real.sqrt (Real.sqrt (t + a ^ 4))) ^ (2 * 2) = _
      rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp]
    have hay : a ≤ y := (pow_le_pow_iff_left₀ ha.le hy₀ (by decide : 4 ≠ 0)).1 (by
      rw [hy₄]
      linarith [ht.1])
    have he : {z | t < g z} = {z | y < f z} := by
      ext z
      change t < max (f z ^ 4 - a ^ 4) 0 ↔ y < f z
      simp only [lt_max_iff, not_lt.mpr ht.1.le, or_false]
      rw [← pow_lt_pow_iff_left₀ hy₀ (hf₀ z) (by decide : 4 ≠ 0), hy₄]
      constructor <;> intro h <;> linarith only [h]
    rw [he]
    by_cases hy : y ≤ 2
    · rw [← div_eq_mul_inv, div_div, ← hy₄]
      exact htail y hay hy
    · have he' : {z | y < f z} = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun z hz => hy ((le_of_lt hz).trans (hf₂ z)))
      rw [he', measureReal_empty]
      positivity
  have hw : IntervalIntegrable (fun t : ℝ => (H / M) * (t + a ^ 4)⁻¹) volume 0 16 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    refine continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.inv₀ ?_)
    intro t ht
    exact ne_of_gt (add_pos_of_nonneg_of_pos ht.1 (pow_pos ha _))
  have htBound : (∫ z, g z ∂P) ≤ 8 * H * logSize N / M := by
    rw [htrunc]
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) 16, (H / M) * (t + a ^ 4)⁻¹ := by
        exact integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg) hw.1
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hmajor t ht)
      _ = (H / M) * Real.log ((16 + a ^ 4) / a ^ 4) := by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 16),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹), zero_add,
          integral_inv_of_pos (by positivity) (by positivity)]
      _ ≤ _ := by
        calc
          _ ≤ (H / M) * (8 * logSize N) :=
            mul_le_mul_of_nonneg_left (excess_log_bound N hN ha hmin) (by positivity)
          _ = _ := by ring
  exact hsplit.trans (add_le_add le_rfl htBound)

private theorem measurable_cdfBand (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable _).comp measurable_subtype_coe
  exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc).inter
    ((measurableSet_lt hc measurable_const).union
      ((MeasurableSet.const _).inter (measurableSet_eq_fun hc measurable_const))))

private theorem freeMeasure_band_le (D : Trial) (j : ℕ) :
    (freeMeasure D).real (cdfBand D j) ≤ 2 * bandValue D.s j := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hm := parisiFreeQuantile_measurable D.profile.val D.s
  rw [freeMeasure, ← parisiFreeQuantile_printed_open_map, map_measureReal_apply hm
    (measurable_cdfBand D j), measureReal_restrict_apply (hm (measurable_cdfBand D j))]
  have hsub : parisiFreeQuantile D.profile.val D.s ⁻¹' cdfBand D j ∩ Ioo 0 (1 - D.s) ⊆
      Ioo 0 (2 * bandValue D.s j) := by
    intro w hw
    have h := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hw.2
    have hb := hw.1
    change _ ∧ _ ∧ (cdf D (parisiFreeQuantile D.profile.val D.s w) < _ ∨
      (1 < _ ∧ cdf D (parisiFreeQuantile D.profile.val D.s w) = 1)) at hb
    change D.s + w ≤ cdf D (parisiFreeQuantile D.profile.val D.s w) at h
    refine ⟨hw.2.1, ?_⟩
    rcases hb.2.2 with hb' | ⟨hb', he⟩ <;> linarith [D.floorRange.1]
  have hv : 0 < bandValue D.s j := mul_pos (by positivity) D.floorRange.1
  calc
    _ ≤ volume.real (Ioo 0 (2 * bandValue D.s j)) :=
      measureReal_mono hsub (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    _ = _ := by
      rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]

private theorem measurable_restart_at_end {n : ℕ} (d : VectorAdditiveDriftData n) (σ : ℝ) :
    Measurable (fun p : Level × VectorNoiseInitialData n =>
      vectorNoiseRestartStatePath d σ p.1 p.2 (1 - (p.1 : ℝ))) := by
  let drift (p : Level × VectorNoiseInitialData n) :=
    vectorTimeShiftDriftData d (p.1 : ℝ).toNNReal
  let f (p : Level × VectorNoiseInitialData n) := vectorContinuousNoiseDrift (drift p) σ p.2
  have hf (p : Level × VectorNoiseInitialData n) :
      IsBoundedVectorDrift (f p) d.bound d.spatialLip :=
    bounded_vectorContinuousNoiseDrift (drift p) σ p.2
  have hm : Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) =>
      f p.2 p.1.1 p.1.2) := by
    have hq := continuous_real_toNNReal.measurable.comp
      (measurable_subtype_coe.comp measurable_snd.fst :
        Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) => (p.2.1 : ℝ)))
    have ht := continuous_real_toNNReal.measurable.comp
      (measurable_fst.fst :
        Measurable (fun p : (ℝ × Field n) × (Level × VectorNoiseInitialData n) => p.1.1))
    exact d.measurable.comp ((hq.add ht).prodMk
      (measurable_snd.snd.fst.fst.prodMk
        ((measurable_snd.snd.fst.snd.add measurable_fst.snd).add
          ((continuous_vectorContinuousNoise.measurable.comp
            (measurable_fst.fst.prodMk measurable_snd.snd.snd)).const_smul σ))))
  let path (p : Level × VectorNoiseInitialData n) :=
    vectorNoiseStatePath (drift p) σ 1 p.2
  have hpath : Measurable (fun p : ℝ × (Level × VectorNoiseInitialData n) => path p.2 p.1) :=
    (measurable_snd.snd.fst.snd.add
      (VectorIntegralPicard.measurable_uncurry_solution_compProj zero_le_one (0 : Field n)
        f hf hm)).add ((continuous_vectorContinuousNoise.measurable.comp
      (measurable_fst.prodMk measurable_snd.snd.snd)).const_smul σ)
  have hend : Measurable (fun p : Level × VectorNoiseInitialData n =>
      path p (1 - (p.1 : ℝ))) :=
    hpath.comp ((measurable_const.sub
      (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_id)
  convert hend using 1
  funext p
  have hq : (vectorRestartHorizon p.1 : ℝ) = 1 - (p.1 : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr p.1.property.2)
  have hT : (vectorRestartHorizon p.1 : ℝ) ≤ 1 := by rw [hq]; linarith [p.1.property.1]
  symm
  refine vectorNoiseStatePath_unique (drift p) σ (vectorRestartHorizon p.1) p.2 (path p)
    (continuous_vectorNoiseStatePath _ _ _ _) (fun r hr => ?_) _
    ⟨sub_nonneg.mpr p.1.property.2, hq.ge⟩
  exact vectorNoiseStatePath_equation (drift p) σ 1 p.2 r ⟨hr.1, hr.2.trans hT⟩

private abbrev ReplicaSample (D : Trial) := Sample D × (Configuration D.N × Configuration D.N)

private theorem physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem replicaLaw_probability (D : Trial) (q : Level) :
    IsProbabilityMeasure (replicaLaw D q) :=
  vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem terminalKernel_markov (D : Trial) (q : Level) :
    IsMarkovKernel (terminalKernel D q) :=
  vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private def entrance (D : Trial) (p : Level × Sample D) : VectorState D.N :=
  (p.2.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (p.1 : ℝ).toNNReal p.2.1)

private theorem measurable_entrance (D : Trial) : Measurable (entrance D) := by
  have hcoe : Measurable (fun q : Level => (q : ℝ)) := measurable_subtype_coe
  have htime : Measurable (fun p : Level × Sample D => (p.1 : ℝ).toNNReal) :=
    (continuous_real_toNNReal.measurable.comp hcoe).comp measurable_fst
  have hsample : Measurable (fun p : Level × Sample D => p.2.1) := measurable_snd.fst
  have hstate := (measurable_uncurry_vectorMeasureState (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D)).comp (htime.prodMk hsample)
  unfold entrance
  exact hsample.fst.prodMk hstate

private def advance (D : Trial) : (Level × Sample D) × VectorWienerPath D.N → VectorState D.N :=
  (fun p : Level × VectorNoiseInitialData D.N =>
    cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 p.2) ∘
    (fun p => (p.1.1, (entrance D p.1, p.2)))

private theorem measurable_endpoint_advance (D : Trial) :
    Measurable (fun p : Level × VectorNoiseInitialData D.N =>
      cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 p.2) := by
  have hdisorder : Measurable (fun p : Level × VectorNoiseInitialData D.N => p.2.1.1) :=
    measurable_snd.fst.fst
  have hstate := measurable_restart_at_end
    (vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D))
    (Real.sqrt ((1 - oldTime D) * D.β ^ 2))
  unfold cavityVectorEndpointAdvance
  exact hdisorder.prodMk hstate

private theorem measurable_advance (D : Trial) : Measurable (advance D) := by
  have hq : Measurable (fun p : (Level × Sample D) × VectorWienerPath D.N => p.1.1) :=
    measurable_fst.fst
  have hx : Measurable (fun p : (Level × Sample D) × VectorWienerPath D.N => entrance D p.1) :=
    (measurable_entrance D).comp measurable_fst
  have hinput : Measurable (fun p : (Level × Sample D) × VectorWienerPath D.N =>
      (p.1.1, (entrance D p.1, p.2))) :=
    hq.prodMk (hx.prodMk measurable_snd)
  exact (measurable_endpoint_advance D).comp hinput

private def endpointGibbs (D : Trial) : Kernel (VectorState D.N) (Configuration D.N) :=
  terminalSpinKernel (fun p : VectorState D.N => vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))

private def jointNoise (D : Trial) : Kernel (Level × Sample D) (VectorState D.N) :=
  independentNoiseKernel (vectorWienerMeasure D.N) (advance D)

private def jointSpin (D : Trial) : Kernel (Level × Sample D) (Configuration D.N) :=
  endpointGibbs D ∘ₖ jointNoise D

private theorem jointSpin_markov (D : Trial) : IsMarkovKernel (jointSpin D) := by
  let _ : IsMarkovKernel (jointNoise D) :=
    isMarkovKernel_independentNoiseKernel _ _ (measurable_advance D)
  unfold jointSpin endpointGibbs
  infer_instance

private theorem jointSpin_at (D : Trial) (q : Level) (z : Sample D) :
    jointSpin D (q, z) = cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
      (oldTimeBound D) q (entrance D (q, z)) := by
  let step := cavityVectorEndpointAdvance (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let W := vectorWienerMeasure D.N
  have hleft := independentNoiseKernel_apply W (advance D) (measurable_advance D) (q, z)
  have hright := independentNoiseKernel_apply W step
    (measurable_cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) q)
    (entrance D (q, z))
  have he : jointNoise D (q, z) = independentNoiseKernel W step (entrance D (q, z)) :=
    hleft.trans hright.symm
  exact congrArg (fun P : Measure (VectorState D.N) => P.bind (endpointGibbs D)) he

private theorem jointSpin_ae_eq (D : Trial) (q : Level) :
    (fun z => jointSpin D (q, z)) =ᵐ[physicalLaw D] terminalKernel D q := by
  have he : terminalKernel D q =ᵐ[physicalLaw D]
      fun z => cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
        (oldTimeBound D) q (entrance D (q, z)) :=
    vectorConditionalTerminalSpinKernel_eq_endpoint D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [he] with z hz
  exact (jointSpin_at D q z).trans hz.symm

private def jointReplica (D : Trial) : Kernel Level (ReplicaSample D) :=
  Kernel.const Level (physicalLaw D) ⊗ₖ (jointSpin D ×ₖ jointSpin D)

private theorem jointReplica_markov (D : Trial) : IsMarkovKernel (jointReplica D) := by
  let _ := physicalLaw_probability D
  let _ := jointSpin_markov D
  unfold jointReplica
  infer_instance

private theorem jointReplica_eq (D : Trial) (q : Level) : jointReplica D q = replicaLaw D q := by
  let _ := physicalLaw_probability D
  let _ := jointSpin_markov D
  let _ := terminalKernel_markov D q
  have hsection : jointReplica D q =
      physicalLaw D ⊗ₘ (jointSpin D ×ₖ jointSpin D).sectR q :=
    Kernel.compProd_apply_eq_compProd_sectR (Kernel.const Level (physicalLaw D))
      (jointSpin D ×ₖ jointSpin D) q
  refine hsection.trans ?_
  change _ = physicalLaw D ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)
  apply Measure.compProd_congr
  filter_upwards [jointSpin_ae_eq D q] with z hz
  simp only [Kernel.sectR_apply, Kernel.prod_apply, hz]

private theorem measurable_replica_integral (D : Trial) {F : Level × ReplicaSample D → ℝ}
    (hF : Measurable F) : Measurable (fun q => ∫ z, F (q, z) ∂replicaLaw D q) := by
  let _ := jointReplica_markov D
  simpa only [jointReplica_eq] using
    (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := jointReplica D)).measurable

private def amplitude (D : Trial) (test : MomentTest) (q : Level) (z : ReplicaSample D) : ℝ :=
  match test with
  | .overlap => |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|
  | .self => |centeredSelf D q z.1|
  | .thermal => |overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1|

private theorem measurable_amplitude (D : Trial) (test : MomentTest) :
    Measurable (fun p : Level × ReplicaSample D => amplitude D test p.1 p.2) := by
  have ho : Measurable (fun p : Level × ReplicaSample D => overlap D.N p.2.2.1 p.2.2.2) :=
    (measurable_of_finite (fun z : Configuration D.N × Configuration D.N =>
      overlap D.N z.1 z.2)).comp measurable_snd.snd
  have he : Measurable (fun p : Level × ReplicaSample D => expectedSelfOverlap D p.1) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable.comp measurable_fst
  have hs : Measurable (fun p : Level × Sample D => selfOverlap D p.1 p.2) :=
    ((measurable_vectorMeasureSpinMean_joint D.profile.val D.β (oldTime D)
      (oldTimeBound D)).norm.pow_const 2).div_const _
  have hs' := hs.comp (measurable_fst.prodMk
    (measurable_snd.fst : Measurable (fun p : Level × ReplicaSample D => p.2.1)))
  cases test
  · exact (ho.sub he).abs
  · exact (hs'.sub he).abs
  · exact (ho.sub hs').abs

private theorem measurable_section {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (f : X → Ω → ℝ) (hf : Measurable (Function.uncurry f)) (x : X) : Measurable (f x) :=
  hf.comp (measurable_prodMk_left (x := x))

private theorem amplitude_bounds (D : Trial) (test : MomentTest) (q : Level) (z : ReplicaSample D) :
    0 ≤ amplitude D test q z ∧ amplitude D test q z ≤ 2 := by
  have ho := abs_le.mp (abs_vectorOverlap_le_one D.positiveSize z.2.1 z.2.2)
  have he : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  have hs : 0 ≤ selfOverlap D q z.1 ∧ selfOverlap D q z.1 ≤ 1 :=
    vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
      (oldTimeBound D) q z.1
  cases test <;> simp only [amplitude, centeredSelf, abs_nonneg, true_and, abs_le] <;>
    constructor <;> linarith only [ho.1, ho.2, he.1, he.2, hs.1, hs.2]

private theorem replica_map_fst (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.fst = physicalLaw D := by
  let _ := physicalLaw_probability D
  let _ := terminalKernel_markov D q
  exact Measure.fst_compProd (physicalLaw D) (terminalKernel D q ×ₖ terminalKernel D q)

private theorem measurable_centeredSelf (D : Trial) (q : Level) :
    Measurable (centeredSelf D q) :=
  (measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D) q).sub measurable_const

private theorem momentPower_eq (D : Trial) (test : MomentTest) (q : Level) (k : ℕ) :
    momentPower D q test k = ∫ z, amplitude D test q z ^ k ∂replicaLaw D q := by
  cases test
  · rfl
  · change (∫ z, |centeredSelf D q z| ^ k ∂physicalLaw D) =
      ∫ z : ReplicaSample D, |centeredSelf D q z.1| ^ k ∂replicaLaw D q
    rw [← replica_map_fst D q]
    exact integral_map measurable_fst.aemeasurable
      (((measurable_centeredSelf D q).abs.pow_const k).aestronglyMeasurable)
  · rfl

private theorem momentTail_eq (D : Trial) (test : MomentTest) (q : Level) (y : ℝ) :
    momentTail D q test y = (replicaLaw D q).real {z | y < amplitude D test q z} := by
  cases test
  · rfl
  · change (physicalLaw D).real {z | y < |centeredSelf D q z|} =
      (replicaLaw D q).real {z | y < |centeredSelf D q z.1|}
    rw [← replica_map_fst D q]
    exact map_measureReal_apply measurable_fst
      (measurableSet_lt measurable_const (measurable_centeredSelf D q).abs)
  · rfl

private theorem integrable_momentPower (D : Trial) (test : MomentTest) (k : ℕ)
    (ν : Measure Level) [IsFiniteMeasure ν] :
    Integrable (fun q => momentPower D q test k) ν := by
  simp only [momentPower_eq]
  have hm := measurable_replica_integral D ((measurable_amplitude D test).pow_const k)
  refine Integrable.of_bound hm.aestronglyMeasurable (2 ^ k) (.of_forall fun q => ?_)
  let _ := replicaLaw_probability D q
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := replicaLaw D q) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (pow_nonneg (amplitude_bounds D test q z).1 k)]
      exact pow_le_pow_left₀ (amplitude_bounds D test q z).1 (amplitude_bounds D test q z).2 k))

set_option maxHeartbeats 450000 in
private theorem integratedFourthBand (high : HighTailStatement) (cube : IntegratedCubeStatement) :
    IntegratedFourthBandStatement := by
  intro β hβ
  refine ⟨1, zero_lt_one, ?_⟩
  intro K hK
  obtain ⟨C₀, H, _, hH, hhigh⟩ := high β K hβ hK
  obtain ⟨B, hB, hcube⟩ := cube β K hβ hK
  let A : ℝ := max 1 C₀
  have hA : 1 ≤ A := le_max_left _ _
  have hAB : 0 < A * B := mul_pos (zero_lt_one.trans_le hA) hB
  let C : ℝ := 1 + B + A * B + 16 * H
  have hC : 0 < C := by dsimp only [C]; linarith
  have hC₁ : 1 ≤ C := by dsimp only [C]; linarith
  have hCB : B ≤ C := by dsimp only [C]; linarith
  have hCAB : A * B ≤ C := by dsimp only [C]; linarith
  have hCH : 16 * H ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro D hD Δ hcomp test j
  let v := bandValue D.s j
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let ν := (freeMeasure D).restrict (cdfBand D j)
  change (∫ q, momentPower D q test 4 ∂ν) ≤
    C * L ^ C * ((v + Δ) * (1 + Δ / v) + v) / M + 1 * (D.N : ℝ) ^ (-6 : ℤ)
  have hv : 0 < v := mul_pos (by positivity) D.floorRange.1
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hM : 0 < M := by
    have hρ := hcomp.1.2.2.1
    have hβD := D.positiveBeta
    dsimp only [M, clockMass, fieldSpeed]
    positivity
  have hL : 1 ≤ L := logSize_ge_one D.N
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hΔ : 0 < Δ := (inv_pos.mpr hN).trans_le hcomp.2.1
  let a := A * (v + Δ)
  have haMin : (D.N : ℝ)⁻¹ ≤ a := by
    calc
      _ ≤ Δ := hcomp.2.1
      _ ≤ v + Δ := le_add_of_nonneg_left hv.le
      _ = 1 * (v + Δ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (by positivity)
  have ha : 0 < a := (inv_pos.mpr hN).trans_le haMin
  have hcut : C₀ * (v + Δ) ≤ a :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hrestrict : ν ≤ freeMeasure D := Measure.restrict_le_self
  have hs : ∀ᵐ q ∂ν, q ∈ freeSupport D :=
    ae_mono hrestrict (freeMeasure D).support_mem_ae
  have hb : ∀ᵐ q ∂ν, q ∈ cdfBand D j :=
    ae_restrict_mem (μ := freeMeasure D) (measurable_cdfBand D j)
  let tailPrice := 8 * H * L / M
  have hsplit (q : Level) (hb : q ∈ cdfBand D j) (hq : q ∈ freeSupport D) :
      momentPower D q test 4 ≤ a * momentPower D q test 3 + tailPrice := by
    let _ := replicaLaw_probability D q
    rw [momentPower_eq D test q 4, momentPower_eq D test q 3]
    apply fourth_le_cube_add_tail (replicaLaw D q) (amplitude D test q)
      (measurable_section (amplitude D test) (measurable_amplitude D test) q)
      (fun z => (amplitude_bounds D test q z).1) (fun z => (amplitude_bounds D test q z).2)
      D.N D.positiveSize ha haMin hH hM
    intro y hay hy
    rw [← momentTail_eq]
    exact hhigh D hD Δ hcomp j q hb hq test y (ha.trans_le hay) (hcut.trans hay) hy
  have h3 := integrable_momentPower D test 3 ν
  have h4 := integrable_momentPower D test 4 ν
  have hIntegrated : (∫ q, momentPower D q test 4 ∂ν) ≤
      a * (∫ q, momentPower D q test 3 ∂ν) + ν.real univ * tailPrice := by
    have hrel : ∀ᵐ q ∂ν, momentPower D q test 4 ≤ a * momentPower D q test 3 + tailPrice := by
      filter_upwards [hb, hs] with q hqb hqs using hsplit q hqb hqs
    have hi := (h3.const_mul a).add (integrable_const (μ := ν) tailPrice)
    have h := integral_mono_ae h4 hi hrel
    simpa only [Pi.add_apply, integral_add (h3.const_mul a) (integrable_const tailPrice),
      integral_const_mul, integral_const, smul_eq_mul] using h
  have hmass : ν.real univ ≤ 2 * v := by
    change ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * v
    rw [measureReal_restrict_apply_univ]
    exact freeMeasure_band_le D j
  have hcoeffCube : A * B * L ^ B ≤ C * L ^ C :=
    mul_le_mul hCAB (Real.rpow_le_rpow_of_exponent_le hL hCB) (by positivity) hC.le
  have hcoeffTail : (16 * H) * L ≤ C * L ^ C := by
    have hpow : L ≤ L ^ C := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hC₁
    exact mul_le_mul hCH hpow hLpos.le hC.le
  have hlow : a * (∫ q, momentPower D q test 3 ∂ν) ≤
      C * L ^ C * ((v + Δ) * (1 + Δ / v)) / M := by
    calc
      _ ≤ a * (B * L ^ B * (1 + Δ / v) / M) :=
        mul_le_mul_of_nonneg_left ((hcube D hD Δ hcomp test).1 j) ha.le
      _ = A * B * L ^ B * ((v + Δ) * (1 + Δ / v)) / M := by dsimp only [a]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoeffCube (by positivity)) hM.le
  have htail : ν.real univ * tailPrice ≤ C * L ^ C * v / M := by
    calc
      _ ≤ 2 * v * tailPrice := mul_le_mul_of_nonneg_right hmass (by dsimp only [tailPrice]; positivity)
      _ = (16 * H) * L * v / M := by dsimp only [tailPrice]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeffTail hv.le) hM.le
  calc
    _ ≤ _ := hIntegrated
    _ ≤ _ := add_le_add hlow htail
    _ = C * L ^ C * ((v + Δ) * (1 + Δ / v) + v) / M := by ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

public theorem main :
    SKUpper.HighTailStatement → SKUpper.IntegratedCubeStatement →
      SKUpper.IntegratedFourthBandOfDepsStatement := by
  intro high cube _ _
  exact integratedFourthBand high cube

end SKUpper.W.K_5_5c_band_c4641b78c122
