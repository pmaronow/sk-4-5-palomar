module
public import SKUpper.Native.PhysicalAnisotropicRow
public import SKUpper.Native.RestartLikelihood
public import SKUpper.Native.PhysicalSourceNativeTailV3
public import SKUpper.Assemblies.III.PhysicalSourceNativeEdgeV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import SKUpper.MarkedAdapters.RowLawsV3
import QuantitativeFollowup.AnisotropicTailTimeResults
import QuantitativePaper.VectorNoiseStatePathUniqueness

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKUpper

private theorem sourceTimePositive {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem physicalAnisotropic_noise (D : Trial) (hρ : 0 < D.ρ) (x : Field D.N) :
    anisotropicNoiseMap (physicalAnisotropicRow D hρ) x =
      Real.sqrt ((1 - oldTime D) * D.β ^ 2) • x := by
  ext i
  rw [anisotropicNoiseMap_apply, physicalAnisotropicRow_variance]
  have h : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
    unfold fieldSpeed oldTime
    ring
  rw [h]
  rfl

private theorem physicalTailGradient (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (hTail : PhysicalSourceNativeTailV3Statement)
    (g : Couplings D.N) (q : Level) (x : Field D.N) :
    anisotropicMeasureTailMagnetization (physicalAnisotropicRow D (sourceTimePositive hD))
        D.profile.val q (anisotropicParameterPoint (physicalAnisotropicDisorder g) x) =
      vectorMeasureGradient D.profile.val D.β (oldTime D) q (g, 0) x := by
  let R := physicalAnisotropicRow D (sourceTimePositive hD)
  let gR := physicalAnisotropicDisorder g
  let P := anisotropicParameterPoint gR x
  let f := vectorMeasureTailPotential D.profile.val D.β (oldTime D) q (g, 0)
  have hEq (v : Field D.N) : anisotropicMeasureTailPotential R D.profile.val q
      (anisotropicParameterPoint gR v) = f v := by
    simpa only [physicalNativeTail, f, gR, R, WithLp.toLp_ofLp] using
      (physicalRowPotential_eq_anisotropic D (sourceTimePositive hD) g q (WithLp.ofLp v)).symm.trans
        (hTail D K tag hD g q (WithLp.ofLp v))
  ext i
  let e : Field D.N := EuclideanSpace.single i 1
  have hLine (t : ℝ) : P + t • anisotropicCoordinateDirection D.N i =
      anisotropicParameterPoint gR (x + t • e) := by
    dsimp only [P]
    rw [anisotropicParameterPoint_field gR x, anisotropicParameterPoint_field gR (x + t • e)]
    simp only [anisotropicCoordinateDirection, e, map_add, map_smul, add_assoc]
  have hA := hasDerivAt_anisotropicMeasureTail_field_coordinate R D.profile.val q P i
  have hf : Differentiable ℝ f := fun y =>
    (hasFDerivAt_vectorMeasureTailPotential D.profile.val D.β (oldTime D) (oldTimeBound D) q (g, 0) y).differentiableAt
  have hV := hasDerivAt_affine_line f hf x e 0
  simp only [zero_smul, add_zero] at hV
  have hFunc : (fun t : ℝ => anisotropicMeasureTailPotential R D.profile.val q
      (P + t • anisotropicCoordinateDirection D.N i)) = fun t => f (x + t • e) := by
    funext t
    rw [hLine, hEq]
  rw [hFunc] at hA
  have heq := hA.unique hV
  rw [(hasFDerivAt_vectorMeasureTailPotential D.profile.val D.β (oldTime D) (oldTimeBound D)
    q (g, 0) x).fderiv, InnerProductSpace.toDual_apply_apply] at heq
  simp only [e, EuclideanSpace.inner_single_right, one_mul] at heq
  simpa [anisotropicMeasureTailFieldFirst, anisotropicMeasureTailMagnetization_apply, R, P, gR] using heq

private theorem physicalAnisotropic_drift (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (hTail : PhysicalSourceNativeTailV3Statement)
    (g : Couplings D.N) (t : ℝ≥0) (y : Field D.N) :
    let R := physicalAnisotropicRow D (sourceTimePositive hD)
    anisotropicNoiseMap R
        (anisotropicWhitenedDrift R D.profile.val (physicalAnisotropicDisorder g) t 0 y) =
      vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D) t (g, 0)
        (anisotropicNoiseMap R y) := by
  let R := physicalAnisotropicRow D (sourceTimePositive hD)
  let L := anisotropicNoiseMap R
  let q := projIcc (0 : ℝ) 1 zero_le_one t
  let gR := physicalAnisotropicDisorder g
  let μ := D.profile.val
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let mag := anisotropicMeasureTailMagnetization R μ q (anisotropicParameterPoint gR (L y))
  have hm : mag = vectorMeasureGradient μ D.β (oldTime D) q (g, 0) (L y) :=
    physicalTailGradient D K tag hD hTail g q (L y)
  have hn (v : Field D.N) : L v = σ • v :=
    physicalAnisotropic_noise D (sourceTimePositive hD) v
  have hsigma : σ ^ 2 = (1 - oldTime D) * D.β ^ 2 :=
    Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (oldTimeBound D)) (sq_nonneg _))
  have hcomposed : L (L mag) = ((1 - oldTime D) * D.β ^ 2) • mag := by
    rw [hn (L mag), hn mag, smul_smul, ← pow_two, hsigma]
  have hparam : anisotropicDisorderInjection D.N gR + anisotropicFieldInjection D.N (L y) =
      anisotropicParameterPoint gR (L y) := by
    ext j
    cases j <;> simp [anisotropicParameterPoint, anisotropicDisorderInjection, anisotropicFieldInjection]
  change L (Paper.parisiCDF μ t • L (anisotropicMeasureTailMagnetization R μ q
      (anisotropicDisorderInjection D.N gR + anisotropicFieldInjection D.N (L y)))) =
    ((1 - oldTime D) * D.β ^ 2 * Paper.parisiCDF μ t) •
      vectorMeasureGradient μ D.β (oldTime D) q (g, 0) (L y)
  rw [hparam]
  change L (Paper.parisiCDF μ t • L mag) = _
  rw [map_smul, hcomposed, smul_smul, mul_comm (Paper.parisiCDF μ t), hm]

private theorem vectorNoiseStatePath_map {n : ℕ} (d₁ d₂ : VectorAdditiveDriftData n)
    (L : Field n →L[ℝ] Field n) (σ : ℝ) (T : ℝ≥0) (p₁ p₂ : Couplings n × ℝ)
    (x : Field n) (W : VectorWienerPath n) (hnoise : ∀ v, L v = σ • v)
    (hdrift : ∀ t v, L (d₁.drift t p₁ v) = d₂.drift t p₂ (L v))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    L (vectorNoiseStatePath d₁ 1 T ((p₁, x), W) t) =
      vectorNoiseStatePath d₂ σ T ((p₂, L x), W) t := by
  let V := vectorNoiseStatePath d₁ 1 T ((p₁, x), W)
  let Y := L ∘ V
  have hv : Continuous V := continuous_vectorNoiseStatePath _ _ _ _
  have hy : Continuous Y := L.continuous.comp hv
  let f : ℝ → Field n := fun s => d₁.drift s.toNNReal p₁ (V s)
  have hf : Measurable f :=
    d₁.measurable.comp (continuous_real_toNNReal.measurable.prodMk (measurable_const.prodMk hv.measurable))
  have hY (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (T : ℝ)) :
      Y r = L x + σ • vectorContinuousNoise W r +
        ∫ s in 0..r, d₂.drift s.toNNReal p₂ (Y s) := by
    have hI : IntervalIntegrable f volume 0 r :=
      (intervalIntegrable_const (c := (d₁.bound : ℝ))).mono_fun' hf.aestronglyMeasurable
        (.of_forall fun s => d₁.norm_le s.toNNReal p₁ (V s))
    have e := congrArg L (vectorNoiseStatePath_equation d₁ 1 T ((p₁, x), W) r hr)
    change Y r = L (x + (1 : ℝ) • vectorContinuousNoise W r + ∫ s in 0..r, f s) at e
    rw [map_add, map_add, one_smul, ← L.intervalIntegral_comp_comm hI] at e
    have hInt : (∫ s in 0..r, L (f s)) = ∫ s in 0..r, d₂.drift s.toNNReal p₂ (Y s) :=
      intervalIntegral.integral_congr (fun s _ => hdrift s.toNNReal (V s))
    change Y r = L x + L (vectorContinuousNoise W r) + ∫ s in 0..r, L (f s) at e
    rwa [hnoise (vectorContinuousNoise W r), hInt] at e
  exact vectorNoiseStatePath_unique d₂ σ T ((p₂, L x), W) Y hy hY t ht

private theorem physicalRestart_eq_anisotropic (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (hTail : PhysicalSourceNativeTailV3Statement)
    (g : Couplings D.N) (a b : Level) (hab : a ≤ b) (x : Field D.N) (W : VectorWienerPath D.N) :
    let R := physicalAnisotropicRow D (sourceTimePositive hD)
    let entry := anisotropicInverseNoiseMap R x
    anisotropicNoiseMap R (anisotropicRestartNoiseStatePath R D.profile.val a
      ((physicalAnisotropicDisorder g, entry), W) ((b : ℝ) - (a : ℝ))) =
      vectorNoiseRestartStatePath
        (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a (((g, 0), x), W)
        ((b : ℝ) - (a : ℝ)) := by
  let R := physicalAnisotropicRow D (sourceTimePositive hD)
  let L := anisotropicNoiseMap R
  let entry := anisotropicInverseNoiseMap R x
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let μ := D.profile.val
  let dA := vectorTimeShiftDriftData
    (anisotropicWhitenedDriftData R μ (physicalAnisotropicDisorder g)) (a : ℝ).toNNReal
  let dP := vectorTimeShiftDriftData
    (vectorMeasureDriftData (n := D.N) μ D.β (oldTime D) (oldTimeBound D)) (a : ℝ).toNNReal
  have hEnd : (b : ℝ) - (a : ℝ) ∈ Icc (0 : ℝ) (vectorRestartHorizon a : ℝ) := by
    rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)]
    exact ⟨sub_nonneg.mpr hab, sub_le_sub_right b.property.2 _⟩
  have hdrift (s : ℝ≥0) (v : Field D.N) : L (dA.drift s 0 v) = dP.drift s (g, 0) (L v) :=
    physicalAnisotropic_drift D K tag hD hTail g ((a : ℝ).toNNReal + s) v
  have e := vectorNoiseStatePath_map dA dP L σ (vectorRestartHorizon a) 0 (g, 0) entry W
    (physicalAnisotropic_noise D (sourceTimePositive hD)) hdrift _ hEnd
  change L (vectorNoiseStatePath dA 1 (vectorRestartHorizon a) ((0, entry), W) ((b : ℝ) - a)) =
    vectorNoiseStatePath dP σ (vectorRestartHorizon a) (((g, 0), x), W) ((b : ℝ) - a)
  rw [anisotropicNoiseMap_inverseNoise R x] at e
  exact e

theorem physicalSourceNativeActionV3_of_nativeTail
    (hTail : PhysicalSourceNativeTailV3Statement) : PhysicalSourceNativeActionV3Statement := by
  intro D K tag hD g a b x hab
  have hEq : rowPotential (physicalRow D) g = physicalNativeTail D g := by
    funext q y
    exact hTail D K tag hD g q y
  have hAct : physicalNativeActionEndpoint D g a b x = edgeEndpoint (physicalRow D) g a b x := by
    unfold edgeEndpoint freshEdge
    rw [hEq]
    rfl
  rw [hAct]
  rcases hab.lt_or_eq with hlt | he
  · let R := physicalAnisotropicRow D (sourceTimePositive hD)
    let gR := physicalAnisotropicDisorder g
    let entry := anisotropicInverseNoiseMap R (WithLp.toLp 2 x)
    let toPhysical := fun z : AnisotropicObservationState D.N => fun i => anisotropicNoiseMap R z.2 i
    let advance := anisotropicObservationNoiseAdvance R D.profile.val a b ∘
      fun W : VectorWienerPath D.N => ((gR, entry), W)
    have hclock (i : Fin D.N) (q : Level) :
        (physicalRow D).clock i q = R.variance i * (q : ℝ) := by
      rw [physicalAnisotropicRow_variance]
      rfl
    have hh := edgeEndpoint_eq_nativeTransition_map (physicalRow D) (physicalSourceRow_admissible D)
      R hclock gR g (physicalRowPotential_eq_anisotropic D (sourceTimePositive hD) g) a b hlt entry
    change edgeEndpoint (physicalRow D) g a b (fun i => anisotropicNoiseMap R entry i) =
      (anisotropicObservationTransition R D.profile.val a b (gR, entry)).map toPhysical at hh
    have hentry : (fun i => anisotropicNoiseMap R entry i) = x := by
      rw [show anisotropicNoiseMap R entry = WithLp.toLp 2 x from anisotropicNoiseMap_inverseNoise _ _]
    rw [hentry, anisotropicObservationTransition_apply] at hh
    have hAdv : Measurable advance :=
      (measurable_anisotropicObservationNoiseAdvance R D.profile.val a b).comp
        (measurable_const.prodMk measurable_id)
    have hTo : Measurable toPhysical := Measurable.of_eval fun i =>
      (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap R).measurable.comp measurable_snd)
    change edgeEndpoint (physicalRow D) g a b x =
      ((vectorWienerMeasure D.N).map advance).map toPhysical at hh
    rw [hh, Measure.map_map hTo hAdv]
    apply Measure.map_congr
    filter_upwards [] with W
    exact congrArg WithLp.ofLp
      (physicalRestart_eq_anisotropic D K tag hD hTail g a b hab (WithLp.toLp 2 x) W)
  · subst b
    rw [(Marked.normalizedRowLawsV3.2.2 D.N (physicalRow D) (physicalSourceRow_admissible D)).2
      g a a x le_rfl |>.2]
    have hf (W : VectorWienerPath D.N) : physicalNativeEdgeField D g a a x W = x := by
      let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
      let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
      have e := vectorNoiseStatePath_equation (vectorTimeShiftDriftData d (a : ℝ).toNNReal) σ
        (vectorRestartHorizon a) (((g, 0), WithLp.toLp 2 x), W) 0
        ⟨le_rfl, NNReal.zero_le_coe⟩
      simpa [physicalNativeEdgeField, d, σ, vectorNoiseRestartStatePath] using congrArg WithLp.ofLp e
    rw [funext hf, Measure.map_const]
    simp

theorem physicalSourceNativeActionV3 : PhysicalSourceNativeActionV3Statement :=
  physicalSourceNativeActionV3_of_nativeTail physicalSourceNativeTailV3

theorem physicalSourceNativeEdgeV3 : PhysicalSourceNativeEdgeV3Statement :=
  physicalSourceNativeEdgeV3_of_deps physicalSourceNativeTailV3 physicalSourceNativeActionV3

end SKUpper
