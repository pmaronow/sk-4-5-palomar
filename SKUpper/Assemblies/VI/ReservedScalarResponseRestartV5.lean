module
public import SKUpper.Native.StableScalarTailPotential
public import SKUpper.Native.StableRestTailPotential
public import SKUpper.Native.RestartLikelihood
public import SKUpper.Marked.Endpoint
public import QuantitativeFollowup.AnisotropicTailTimeResults
public import QuantitativeFollowup.ScalarFutureDiagonal
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
public import SKUpper.Statements.II.VarianceMapTransport

@[expose] public section
noncomputable section
open Filter MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology
namespace SKUpper

private def scalarResponseTrial (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : Trial where
  N := 2
  β := Real.sqrt (scalarSpeed D)
  ρ := 1
  s := D.s
  positiveSize := by decide
  positiveBeta := Real.sqrt_pos.2 clock.2.2.1
  timeRange := ⟨zero_le_one, le_rfl⟩
  floorRange := D.floorRange
  profile := ⟨imageProfile D, mass.2.1⟩

theorem responseScalarRowPotential_eq_nativeV5 (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) (x : Fin 1 → ℝ) :
    rowPotential (responseScalarRow D) 0 q x =
      Real.log 2 + Paper.parisiPotential (Real.sqrt (scalarSpeed D)) (imageProfile D) (q, x 0) := by
  let A := scalarResponseTrial D clock mass
  have hd : stableScalarSpeed A = scalarSpeed D := by
    simp [scalarResponseTrial, A, followupCavityD, followupCavityAlpha,
      followupCavityC, Real.sq_sqrt clock.2.2.1.le]
  have hβ : stableScalarBeta A = Real.sqrt (scalarSpeed D) := congrArg Real.sqrt hd
  have hrow : stableScalarRestartRow A = responseScalarRow D := by
    change (⟨imageProfile D, D.s, fun _ => 0, fun _ => 0,
      fun _ q => stableScalarSpeed A * (q : ℝ)⟩ : CascadeRow 1) = responseScalarRow D
    rw [hd]
    rfl
  let K (n : ℕ) : ℕ := 2 ^ n
  have hk (n : ℕ) : 0 < K n := by dsimp [K]; positivity
  have hK : Tendsto K atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hμ := tendsto_affineRestartScheme A.profile.val q K hK hk
  have hlim := FRSB.tendsto_parisiPotential_of_weak (stableScalarBeta A)
    A.profile.val _ hμ (q : ℝ) (x 0) q.property
  have he (n : ℕ) :
      gridPotential (stableScalarRestartRow A) 0 q (K n) (K n) x =
        Real.log 2 + Paper.parisiPotential (stableScalarBeta A)
          (Paper.parisiSchemeMeasure (affineRestartScheme A.profile.val q (K n) (hk n)))
          (q, x 0) := by
    have hnode : rowGridLevel q (K n) (K n) = q := by
      have hkn : (K n : ℝ) ≠ 0 := by exact_mod_cast (hk n).ne'
      rw [rowGridLevel, mul_div_cancel_right₀ _ hkn, sub_sub_cancel]
      exact projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) q.property
    rw [stableScalarGridPotential_eq_scheme A (show A.ρ ∈ Ioc (0 : ℝ) 1 from ⟨zero_lt_one, le_rfl⟩)
      q (K n) (hk n) (K n) le_rfl x, hnode]
  have ht : Tendsto (fun n => gridPotential (stableScalarRestartRow A) 0 q (K n) (K n) x)
      atTop (𝓝 (Real.log 2 + Paper.parisiPotential (stableScalarBeta A) A.profile.val (q, x 0))) := by
    simpa only [he] using tendsto_const_nhds.add hlim
  have h : rowPotential (stableScalarRestartRow A) 0 q x =
      Real.log 2 + Paper.parisiPotential (stableScalarBeta A) A.profile.val (q, x 0) :=
    tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, ht⟩) ht
  rw [hrow, hβ] at h
  exact h

private def responseScalarAnisotropic (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : AnisotropicSpinModel 1 :=
  stableRestRow (scalarResponseTrial D clock mass) ⟨zero_lt_one, le_rfl⟩

private theorem responseScalarAsRestRow (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) :
    stableRestRestartRow (scalarResponseTrial D clock mass) = responseScalarRow D := by
  simp [stableRestRestartRow, responseScalarRow, scalarResponseTrial, oldTime, fieldSpeed,
    Real.sq_sqrt clock.2.2.1.le]

private theorem responseScalarAnisotropic_variance (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (i : Fin 1) :
    (responseScalarAnisotropic D clock mass).variance i = scalarSpeed D := by
  simp [responseScalarAnisotropic, stableRestRow, scalarResponseTrial, followupCavityRestSpinModel,
    followupCavityC, Real.sq_sqrt clock.2.2.1.le]

private theorem responseScalarAnisotropic_noise (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (y : Field 1) (i : Fin 1) :
    anisotropicNoiseMap (responseScalarAnisotropic D clock mass) y i = Real.sqrt (scalarSpeed D) * y i := by
  rw [anisotropicNoiseMap_apply, responseScalarAnisotropic_variance]

private theorem responseScalarAnisotropic_tail (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) (y : Fin 1 → ℝ) :
    anisotropicMeasureTailPotential (responseScalarAnisotropic D clock mass) (imageProfile D) q
      (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) =
    Real.log 2 + Paper.parisiPotential (Real.sqrt (scalarSpeed D)) (imageProfile D) (q, y 0) := by
  have ha := stableRestRowPotential_eq_native (scalarResponseTrial D clock mass)
    (show Set.Ioc (0 : ℝ) 1 1 from ⟨zero_lt_one, le_rfl⟩) 0 q y
  rw [responseScalarAsRestRow D clock mass] at ha
  exact ha.symm.trans (responseScalarRowPotential_eq_nativeV5 D clock mass q y)

private theorem responseScalarAnisotropic_mag (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (q : Level) (y : Fin 1 → ℝ) :
    anisotropicMeasureTailMagnetization (responseScalarAnisotropic D clock mass) (imageProfile D) q
      (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) 0 =
    Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0) := by
  let R := responseScalarAnisotropic D clock mass
  let P := anisotropicParameterPoint (0 : AnisotropicDisorder 1) (WithLp.toLp 2 y)
  have hL := hasDerivAt_anisotropicMeasureTail_field_coordinate R (imageProfile D) q P 0
  have hR := Paper.hasDerivAt_parisiPotential_spatial ((Real.sqrt (scalarSpeed D)))
    (Real.sqrt_ne_zero'.mpr clock.2.2.1) (imageProfile D) q (y 0) q.property
  have hy : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  have hR₀ : HasDerivAt (fun v : ℝ => Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
      (imageProfile D) (q, v)) (Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0))
      (y 0 + (0 : ℝ)) := by simpa only [add_zero] using hR
  have hR' : HasDerivAt (fun t : ℝ => Real.log 2 + Paper.parisiPotential
      ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0 + t))
      (Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0)) 0 := by
    simpa only [Function.comp_def, mul_one] using (hR₀.comp 0 hy).const_add (Real.log 2)
  have he (t : ℝ) : P + t • anisotropicCoordinateDirection 1 0 =
      anisotropicParameterPoint 0 (WithLp.toLp 2 (fun i => y i + t)) := by
    ext j
    cases j with
    | inl j => simp [P, anisotropicParameterPoint, anisotropicCoordinateDirection,
        anisotropicFieldInjection]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [P, anisotropicParameterPoint, anisotropicCoordinateDirection,
        anisotropicFieldInjection]
  have hf : (fun t : ℝ => anisotropicMeasureTailPotential R (imageProfile D) q
      (P + t • anisotropicCoordinateDirection 1 0)) =
      (fun t : ℝ => Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
        (imageProfile D) (q, y 0 + t)) := by
    funext t
    rw [he, responseScalarAnisotropic_tail D clock mass q]
  rw [hf] at hL
  have hu := hL.unique hR'
  simpa [R, P, anisotropicMeasureTailFieldFirst, anisotropicMeasureTailMagnetization_apply] using hu

set_option maxHeartbeats 350000 in
private theorem responseScalarAnisotropic_restart (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D)
    (r z : Level) (hrz : r ≤ z) (entry : Field 1) (W : VectorWienerPath 1)
    (hW₀ : W 0 0 = 0) :
    let R := responseScalarAnisotropic D clock mass
    let μ := (imageProfile D)
    anisotropicNoiseMap R (anisotropicRestartNoiseStatePath R μ r ((0, entry), W)
      ((z : ℝ) - (r : ℝ))) 0 =
      parisiPhysicalRestartEndpoint ((Real.sqrt (scalarSpeed D))) μ r z hrz
        (anisotropicNoiseMap R entry 0, W 0) := by
  let R := responseScalarAnisotropic D clock mass
  let μ := (imageProfile D)
  let β := (Real.sqrt (scalarSpeed D))
  let d := vectorTimeShiftDriftData (anisotropicWhitenedDriftData R μ 0) (r : ℝ).toNNReal
  let data : VectorNoiseInitialData 1 := ((0, entry), W)
  let V := vectorNoiseStatePath d 1 (vectorRestartHorizon r) data
  let X := fun t : ℝ => β * V t 0
  let x := β * entry 0
  let w := Paper.parisiNoiseExtension (zero_le_one : (0 : ℝ) ≤ 1) (W 0)
  let ν := Paper.parisiRestartMeasure μ r r.property.1
  let G := Paper.parisiRestartGradient β μ r
  have hT : (vectorRestartHorizon r : ℝ) = 1 - (r : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr r.property.2)
  have hV : Continuous V := continuous_vectorNoiseStatePath _ _ _ _
  have hX : Continuous X := ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp hV).const_mul β
  have hw : Continuous w := Paper.continuous_parisiNoiseExtension _ _
  let input (s : ℝ) : ℝ≥0 × ((Couplings 1 × ℝ) × Field 1) := (s.toNNReal, (0, V s))
  have hinput : Measurable input :=
    continuous_real_toNNReal.measurable.prodMk
      ((measurable_const : Measurable (fun _ : ℝ => (0 : Couplings 1 × ℝ))).prodMk hV.measurable)
  have hf : Measurable (fun s : ℝ => d.drift s.toNNReal 0 (V s)) := by
    change Measurable ((fun z : ℝ≥0 × ((Couplings 1 × ℝ) × Field 1) =>
      d.drift z.1 z.2.1 z.2.2) ∘ input)
    exact d.measurable.comp hinput
  have hnoise (t : ℝ) : vectorContinuousNoise W t 0 = w t := by
    change W 0 (projIcc 0 1 zero_le_one t) - W 0 0 = _
    rw [hW₀, sub_zero]
    rfl
  have hdrift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      β * d.drift t.toNNReal 0 (V t) 0 = β ^ 2 * Paper.parisiCDF ν t * G t (X t) := by
    have hrt : (r : ℝ) + t ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg r.property.1 ht.1, by linarith [ht.2]⟩
    let q : Level := ⟨(r : ℝ) + t, hrt⟩
    have he : (↑((r : ℝ).toNNReal + t.toNNReal) : ℝ) = (r : ℝ) + t := by
      simp [Real.coe_toNNReal _ r.property.1, Real.coe_toNNReal _ ht.1]
    have hq : projIcc (0 : ℝ) 1 zero_le_one
        (((r : ℝ).toNNReal + t.toNNReal : ℝ≥0) : ℝ) = q := by
      rw [he]
      exact projIcc_of_mem zero_le_one hrt
    change β * (Paper.parisiCDF μ ((r : ℝ).toNNReal + t.toNNReal : ℝ≥0) •
      anisotropicNoiseMap R (anisotropicMeasureTailMagnetization R μ
        (projIcc 0 1 zero_le_one ((r : ℝ).toNNReal + t.toNNReal : ℝ≥0))
        (anisotropicDisorderInjection 1 0 + anisotropicFieldInjection 1
          (anisotropicNoiseMap R (V t))))) 0 = _
    have hpar (Y : Field 1) :
        anisotropicDisorderInjection 1 0 + anisotropicFieldInjection 1 Y =
          anisotropicParameterPoint 0 Y := by
      ext j
      cases j <;> simp [anisotropicParameterPoint, anisotropicFieldInjection]
    rw [hq, he, PiLp.smul_apply, smul_eq_mul, responseScalarAnisotropic_noise D clock mass, hpar]
    have hm (Y : Field 1) :
        anisotropicMeasureTailMagnetization R μ q (anisotropicParameterPoint 0 Y) 0 =
          Paper.parisiGradient β μ (q, Y 0) :=
      responseScalarAnisotropic_mag D clock mass q (fun i => Y i)
    rw [hm, responseScalarAnisotropic_noise D clock mass, Paper.parisiCDF_restart μ r r.property.1 t ht.1]
    change β * (Paper.parisiCDF μ ((r : ℝ) + t) *
      (β * Paper.parisiGradient β μ ((r : ℝ) + t, β * V t 0))) =
      β ^ 2 * Paper.parisiCDF μ ((r : ℝ) + t) *
        Paper.parisiGradient β μ ((r : ℝ) + t, β * V t 0)
    ring
  have hXe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      X t = x + β * w t + ∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (X s) := by
    have ht' : t ∈ Icc (0 : ℝ) (vectorRestartHorizon r : ℝ) := hT.symm ▸ ht
    have hInt : IntervalIntegrable (fun s : ℝ => d.drift s.toNNReal 0 (V s)) volume 0 t := by
      apply (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun' hf.aestronglyMeasurable
      exact .of_forall fun s => d.norm_le s.toNNReal 0 (V s)
    have he := congrArg (EuclideanSpace.proj (0 : Fin 1))
      (vectorNoiseStatePath_equation d 1 (vectorRestartHorizon r) data t ht')
    rw [map_add, map_add, ← (EuclideanSpace.proj (0 : Fin 1)).intervalIntegral_comp_comm hInt] at he
    simp only [one_smul] at he
    change V t 0 = entry 0 + vectorContinuousNoise W t 0 +
        ∫ s in 0..t, d.drift s.toNNReal 0 (V s) 0 at he
    calc
      X t = x + β * w t + ∫ s in 0..t, β * d.drift s.toNNReal 0 (V s) 0 := by
        dsimp only [X, x]
        rw [he, hnoise, intervalIntegral.integral_const_mul]
        ring
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact hdrift s ⟨hs.1, hs.2.trans ht.2⟩
  have hc := Paper.continuous_parisiRestartGradient β μ r
  have hb := Paper.norm_parisiRestartGradient_le_one β μ r
  have hL := Paper.lipschitzWith_parisiRestartGradient β μ r
  let Y := Paper.parisiStateReal β x ν G hc hb hL 1 zero_le_one w hw
  have hY : Continuous Y := Paper.continuous_parisiStateReal β x ν G hc hb hL 1 zero_le_one w hw
  have horizon : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.property.2
  have hu := Paper.parisiStateReal_unique β x ν G hc hb hL
    (1 - (r : ℝ)) horizon w hw X hX hXe
  have hv := Paper.parisiStateReal_unique β x ν G hc hb hL
    (1 - (r : ℝ)) horizon w hw Y hY (by
      intro t ht
      exact Paper.parisiStateReal_integral_equation β x ν G hc hb hL 1 zero_le_one w hw
        ⟨ht.1, ht.2.trans (by linarith [r.property.1])⟩)
  have hz : (z : ℝ) - (r : ℝ) ∈ Icc (0 : ℝ) (1 - (r : ℝ)) :=
    ⟨sub_nonneg.mpr hrz, sub_le_sub_right z.property.2 _⟩
  change anisotropicNoiseMap R (V ((z : ℝ) - (r : ℝ))) 0 =
    parisiPhysicalRestartEndpoint β μ r z hrz (anisotropicNoiseMap R entry 0, W 0)
  rw [responseScalarAnisotropic_noise D clock mass, responseScalarAnisotropic_noise D clock mass]
  change X ((z : ℝ) - (r : ℝ)) = _
  refine (hu hz).trans ((hv hz).symm.trans ?_)
  unfold parisiPhysicalRestartEndpoint parisiRestartNoiseStatePath
  rw [Paper.parisiStatePath_apply]
  rfl

theorem responseScalarRow_admissibleV5 (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : AdmissibleRow (responseScalarRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, mass.2.1,
    fun _ => le_rfl, fun _ => ?_⟩
  have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  refine ⟨by simp [responseScalarRow],
    fun _ _ h => mul_le_mul_of_nonneg_left h clock.2.2.1.le, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩

private theorem canonicalWiener_ae_zero : ∀ᵐ W ∂Paper.canonicalWienerMeasure, W (0 : Level) = 0 := by
  have hset : MeasurableSet {W : C(Level, ℝ) | W 0 = 0} :=
    measurableSet_eq_fun (continuous_eval_const (0 : Level)).measurable measurable_const
  unfold Paper.canonicalWienerMeasure
  exact (ae_map_iff Paper.measurable_canonicalBrownianPath.aemeasurable hset).2
    (.of_forall fun ω => Paper.canonicalBrownianPath_zero ω)

private theorem couplingsOne_zero (g : Couplings 1) : g = 0 := by
  funext e
  have a : e.val.1 = e.val.2 := Subsingleton.elim _ _
  exact (not_lt_of_ge a.ge e.property).elim

theorem responseScalarEdgeEndpoint_eq_nativeV5 (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : ℝ) :
    (edgeEndpoint (responseScalarRow D) g a b (fun _ => x)).map (fun y => y 0) =
      scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let endAt := fun W : C(Level, ℝ) => parisiPhysicalRestartEndpoint β μ a b hab (x, W)
  have βne : β ≠ 0 := Real.sqrt_ne_zero'.mpr clock.2.2.1
  have measurableEnd : Measurable endAt :=
    (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab).comp (measurable_const.prodMk measurable_id)
  have hK : scalarTransitionKernel β μ a b hab x = Paper.canonicalWienerMeasure.map endAt :=
    independentNoiseKernel_apply _ _ (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab) x
  rw [hK]
  by_cases eq : a = b
  · subst b
    rw [Marked.edgeEndpoint_self, Measure.map_dirac' (measurable_pi_apply (0 : Fin 1))]
    have h : endAt =ᵐ[Paper.canonicalWienerMeasure] fun _ => x := by
      filter_upwards [canonicalWiener_ae_zero] with W hW
      dsimp only [endAt]
      rw [scalarPhysicalRestartEndpoint_self]
      change x + β * W (0 : Level) = x
      rw [hW, mul_zero, add_zero]
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  have strict : a < b := lt_of_le_of_ne hab eq
  let R := responseScalarAnisotropic D clock mass
  let entry := anisotropicInverseNoiseMap R (WithLp.toLp 2 (fun _ => x))
  let source : AnisotropicObservationState 1 := (0, entry)
  let toPhysical := fun z : AnisotropicObservationState 1 => fun i => anisotropicNoiseMap R z.2 i
  let advance := anisotropicObservationNoiseAdvance R μ a b ∘ fun W : VectorWienerPath 1 => (source, W)
  have hclock (i : Fin 1) (q : Level) :
      (responseScalarRow D).clock i q = R.variance i * (q : ℝ) := by
    rw [responseScalarAnisotropic_variance]
    rfl
  have hU (q : Level) (y : Fin 1 → ℝ) :
      rowPotential (responseScalarRow D) 0 q y =
        anisotropicMeasureTailPotential R μ q (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) :=
    (responseScalarRowPotential_eq_nativeV5 D clock mass q y).trans
      (responseScalarAnisotropic_tail D clock mass q y).symm
  have hedge := edgeEndpoint_eq_nativeTransition_map (responseScalarRow D)
    (responseScalarRow_admissibleV5 D clock mass) R hclock 0 0 hU a b strict entry
  have hEntry : (fun i => anisotropicNoiseMap R entry i) = fun _ : Fin 1 => x := by
    dsimp only [entry]
    rw [anisotropicNoiseMap_inverseNoise]
  have hEntry₀ : anisotropicNoiseMap R entry 0 = x := congrFun hEntry 0
  rw [hEntry] at hedge
  rw [couplingsOne_zero g, hedge]
  change ((anisotropicObservationTransition R μ a b source).map toPhysical).map (fun y => y 0) = _
  have hAdv : Measurable advance := (measurable_anisotropicObservationNoiseAdvance R μ a b).comp
    (measurable_const.prodMk measurable_id)
  have hTo : Measurable toPhysical := Measurable.of_eval (fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap R).measurable.comp measurable_snd))
  have hEv : MeasurePreserving (fun W : VectorWienerPath 1 => W 0)
      (vectorWienerMeasure 1) Paper.canonicalWienerMeasure :=
    measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalWienerMeasure) (0 : Fin 1)
  have hzV : ∀ᵐ W ∂vectorWienerMeasure 1, W 0 0 = 0 := by
    have hset : MeasurableSet {W : C(Level, ℝ) | W 0 = 0} :=
      measurableSet_eq_fun (continuous_eval_const (0 : Level)).measurable measurable_const
    have h := canonicalWiener_ae_zero
    rw [← hEv.map_eq] at h
    exact (ae_map_iff hEv.measurable.aemeasurable hset).1 h
  rw [anisotropicObservationTransition_apply]
  change (((vectorWienerMeasure 1).map advance).map toPhysical).map (fun y => y 0) = _
  rw [Measure.map_map hTo hAdv, Measure.map_map (measurable_pi_apply (0 : Fin 1)) (hTo.comp hAdv),
    ← hEv.map_eq, Measure.map_map measurableEnd hEv.measurable]
  apply Measure.map_congr
  filter_upwards [hzV] with W hW
  change anisotropicNoiseMap R
    (anisotropicRestartNoiseStatePath R μ a ((0, entry), W) ((b : ℝ) - (a : ℝ))) 0 =
      parisiPhysicalRestartEndpoint β μ a b hab (x, W 0)
  rw [responseScalarAnisotropic_restart D clock mass a b hab entry W hW, hEntry₀]

end SKUpper
