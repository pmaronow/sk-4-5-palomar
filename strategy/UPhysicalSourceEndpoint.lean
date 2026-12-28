module
public import UTrialRows
public import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
import all SKUpper.Assemblies.III.PhysicalSourceSpectatorV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import all SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
import all SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import all SKUpper.Native.PhysicalSourceNativeAction
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon FiniteTerminalGenealogy SKUpper
open scoped NNReal Topology BigOperators ENNReal

namespace SKSharp
noncomputable section

open private physicalAnisotropic_noise vectorNoiseStatePath_map from SKUpper.Native.PhysicalSourceNativeAction
open private physicalNativeForkEntrance_restart from SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
open private physicalSpinsLaw_pair bind_map_measurable measurable_tag probability_rowTailSpins
  from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
open private sourceRetained_continuation from SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
open private endpoint_root endpoint_gibbs endpoint_edge from SKUpper.Assemblies.III.PhysicalSourceSpectatorV3

set_option maxHeartbeats 1200000
private theorem physicalTailGradient (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (q : Level) (x : Field D.N) :
    anisotropicMeasureTailMagnetization (physicalAnisotropicRow D (hρ))
        D.profile.val q (anisotropicParameterPoint (physicalAnisotropicDisorder g) x) =
      vectorMeasureGradient D.profile.val D.β (oldTime D) q (g, 0) x := by
  let R := physicalAnisotropicRow D (hρ)
  let gR := physicalAnisotropicDisorder g
  let P := anisotropicParameterPoint gR x
  let f := vectorMeasureTailPotential D.profile.val D.β (oldTime D) q (g, 0)
  have hEq (v : Field D.N) : anisotropicMeasureTailPotential R D.profile.val q
      (anisotropicParameterPoint gR v) = f v := by
    simpa only [physicalNativeTail, f, gR, R, WithLp.toLp_ofLp] using
      (physicalRowPotential_eq_anisotropic D (hρ) g q (WithLp.ofLp v)).symm.trans
        (PhysicalSourceNativeTailProof.physicalRowPotential_eq_nativeTail D g q (WithLp.ofLp v))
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

private theorem physicalAnisotropic_drift (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (t : ℝ≥0) (y : Field D.N) :
    let R := physicalAnisotropicRow D (hρ)
    anisotropicNoiseMap R
        (anisotropicWhitenedDrift R D.profile.val (physicalAnisotropicDisorder g) t 0 y) =
      vectorMeasureDrift D.profile.val D.β (oldTime D) (oldTimeBound D) t (g, 0)
        (anisotropicNoiseMap R y) := by
  let R := physicalAnisotropicRow D (hρ)
  let L := anisotropicNoiseMap R
  let q := projIcc (0 : ℝ) 1 zero_le_one t
  let gR := physicalAnisotropicDisorder g
  let μ := D.profile.val
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let mag := anisotropicMeasureTailMagnetization R μ q (anisotropicParameterPoint gR (L y))
  have hm : mag = vectorMeasureGradient μ D.β (oldTime D) q (g, 0) (L y) :=
    physicalTailGradient D hρ g q (L y)
  have hn (v : Field D.N) : L v = σ • v :=
    physicalAnisotropic_noise D (hρ) v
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

private theorem physicalRestart_eq_anisotropic (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a b : Level) (hab : a ≤ b) (x : Field D.N) (W : VectorWienerPath D.N) :
    let R := physicalAnisotropicRow D (hρ)
    let entry := anisotropicInverseNoiseMap R x
    anisotropicNoiseMap R (anisotropicRestartNoiseStatePath R D.profile.val a
      ((physicalAnisotropicDisorder g, entry), W) ((b : ℝ) - (a : ℝ))) =
      vectorNoiseRestartStatePath
        (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a (((g, 0), x), W)
        ((b : ℝ) - (a : ℝ)) := by
  let R := physicalAnisotropicRow D (hρ)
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
    physicalAnisotropic_drift D hρ g ((a : ℝ).toNNReal + s) v
  have e := vectorNoiseStatePath_map dA dP L σ (vectorRestartHorizon a) 0 (g, 0) entry W
    (physicalAnisotropic_noise D (hρ)) hdrift _ hEnd
  change L (vectorNoiseStatePath dA 1 (vectorRestartHorizon a) ((0, entry), W) ((b : ℝ) - a)) =
    vectorNoiseStatePath dP σ (vectorRestartHorizon a) (((g, 0), x), W) ((b : ℝ) - a)
  rw [anisotropicNoiseMap_inverseNoise R x] at e
  exact e

theorem physicalNativeEdge (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ) (hab : a ≤ b) :
    edgeEndpoint (physicalRow D) g a b x =
      (vectorWienerMeasure D.N).map (physicalNativeEdgeField D g a b x) := by
  rcases hab.lt_or_eq with hlt | he
  · let R := physicalAnisotropicRow D (hρ)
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
      R hclock gR g (physicalRowPotential_eq_anisotropic D (hρ) g) a b hlt entry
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
      (physicalRestart_eq_anisotropic D hρ g a b hab (WithLp.toLp 2 x) W)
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

theorem physicalSourceForkState_eq_native (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    physicalSourceForkState D q = physicalNativeForkState D q := by
  let shift : VectorBrownianSample D.N → VectorWienerPath D.N :=
    fun w i => canonicalFutureBrownianPath 0 (w i)
  have hs : Measurable shift := Measurable.of_eval fun i =>
    (measurable_canonicalFutureBrownianPath 0).comp (measurable_pi_apply i)
  have hshift : (vectorBrownianMeasure D.N).map shift = vectorWienerMeasure D.N := by
    unfold vectorBrownianMeasure
    rw [Measure.pi_map_pi (f := fun _ => canonicalFutureBrownianPath 0)
      (fun _ => (measurable_canonicalFutureBrownianPath 0).aemeasurable)]
    simp only [canonicalFutureBrownianPath_law]
    rfl
  let F := fun z : Couplings D.N × VectorWienerPath D.N => physicalNativeEdgeField D z.1 0 q 0 z.2
  let f := fun z : Couplings D.N × VectorWienerPath D.N =>
    ((((z.1, (0 : ℝ)), (WithLp.toLp 2 (0 : Fin D.N → ℝ))), z.2) : VectorNoiseInitialData D.N)
  have hf : Measurable f :=
    ((measurable_fst.prodMk measurable_const).prodMk measurable_const).prodMk measurable_snd
  have hF : Measurable F := by
    let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
    let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
    have hm : Measurable (fun z : Couplings D.N × VectorWienerPath D.N =>
        ((q : ℝ) - ((0 : Level) : ℝ), f z)) := measurable_const.prodMk hf
    exact (WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp
      ((measurable_uncurry_vectorNoiseRestartStatePath d σ 0).comp hm)
  have hE : physicalNativeForkEntrance D q =
      (fun z : Couplings D.N × VectorWienerPath D.N => (z.1, F z)) ∘ Prod.map id shift := by
    funext z
    exact physicalNativeForkEntrance_restart D q z
  have : IsProbabilityMeasure (rowRoot (physicalRow D)) := by
    rw [physicalSourceRoot_eq_offDiagonal]
    exact vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsMarkovKernel (independentNoiseKernel (vectorWienerMeasure D.N) F) :=
    isMarkovKernel_independentNoiseKernel _ _ hF
  rw [physicalNativeForkState, hE, ← Measure.map_map (measurable_fst.prodMk hF)
    (measurable_id.prodMap hs), ← Measure.map_prod_map _ _ measurable_id hs,
    Measure.map_id, hshift, independentNoiseKernel_joint_law _ _ F hF,
    measure_compProd_eq_bind_record, physicalSourceForkState]
  congr 1
  funext g
  rw [physicalNativeEdge D hρ g 0 q 0 q.property.1, independentNoiseKernel_apply _ _ hF]

theorem physicalSourceForkArm_eq_native (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (z : Couplings D.N × (Fin D.N → ℝ)) :
    physicalSourceForkArm D q z = physicalNativeForkArm D q z := by
  let Y := physicalNativeEdgeField D z.1 q 1 z.2
  let μ := vectorWienerMeasure D.N
  let θ := terminalSpinKernel
    (fun p : VectorState D.N => vectorTerminalExponent D.N D.β (oldTime D) p.1 p.2)
    (measurable_vectorTerminalExponent_state D.N D.β (oldTime D))
  let next := cavityVectorEndpointAdvance (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  let entry : VectorState D.N := ((z.1, 0), WithLp.toLp 2 z.2)
  have hnext : Measurable next := measurable_cavityVectorEndpointAdvance
    D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hm : Measurable (fun W => next (entry, W)) := hnext.comp measurable_prodMk_left
  have hY : Measurable Y := by
    change Measurable (WithLp.ofLp ∘ Prod.snd ∘ (fun W => next (entry, W)))
    exact (WithLp.measurable_ofLp 2 (Fin D.N → ℝ)).comp (measurable_snd.comp hm)
  have hG : Measurable (rowGibbs (physicalRow D) z.1) := by
    have he : (⇑(rowGibbsKernel (physicalRow D))) ∘ Prod.mk z.1 =
        rowGibbs (physicalRow D) z.1 := funext fun x =>
      rowGibbsKernel_apply (physicalRow D) (z.1, x)
    rw [← he]
    exact (rowGibbsKernel (physicalRow D)).measurable.comp measurable_prodMk_left
  ext s hs
  rw [physicalSourceForkArm, physicalNativeEdge D hρ z.1 q 1 z.2 q.property.2,
    Measure.bind_apply hs hG.aemeasurable]
  change (∫⁻ x, rowGibbs (physicalRow D) z.1 x s ∂μ.map Y) = _
  have hGs : Measurable (fun x => rowGibbs (physicalRow D) z.1 x s) :=
    (Measure.measurable_coe hs).comp hG
  rw [lintegral_map hGs hY, physicalNativeForkArm, Kernel.comap_apply]
  change _ = (θ ∘ₖ independentNoiseKernel μ next) entry s
  rw [Kernel.comp_apply' _ _ _ hs, independentNoiseKernel_apply _ _ hnext,
    lintegral_map (θ.measurable_coe hs) hm]
  apply lintegral_congr
  intro W
  rw [physicalSourceGibbs_eq_native]
  rfl

private theorem physicalSpinsPair (hrow : RowKernelStatement)
    (hpath : RowSemigroupStatement) (D : Trial)
    (l : ℕ) (G : OriginalTree l) (i j : Fin l) (hij : i ≠ j) :
    (physicalSpinsLaw D G).map (fun spins => (spins i, spins j)) =
      physicalSourceForkPair D (meetLevel G.level (G.labels i) (G.labels j)) := by
  let R := physicalRow D
  let q := meetLevel G.level (G.labels i) (G.labels j)
  have hR := physicalSourceRow_admissible D
  rw [physicalSpinsLaw_pair hrow hpath D hR G i j hij]
  let z₀ : Couplings D.N → Couplings D.N × Level × Level × (Fin D.N → ℝ) :=
    fun g => (g, 0, q, 0)
  let z₁ : Couplings D.N × (Fin D.N → ℝ) →
      Couplings D.N × Level × Level × (Fin D.N → ℝ) :=
    fun p => (p.1, q, 1, p.2)
  have hz₀ : Measurable z₀ := measurable_id.prodMk measurable_const
  have hz₁ : Measurable z₁ :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
  have hE := Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.2.choose_spec.continuous.measurable)
  let K₀ := fun g => edgeEndpoint R g 0 q 0
  have hK₀ : Measurable K₀ := hE.comp hz₀
  have restart := Marked.restartKernel_of_rowKernel hrow D.N R hR
  have hK₀prob (g) : IsProbabilityMeasure (K₀ g) :=
    (restart.2 g 0 q 0 q.property.1).1
  let F := fun z => physicalSourceForkArm D q z
  have hF : Measurable F := by
    have hg : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
        rowGibbs R z.1 z.2) := (hrow D.N R hR).2.1
    have hE₁ : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
        edgeEndpoint R z.1 q 1 z.2) := hE.comp hz₁
    change Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
      (edgeEndpoint R z.1 q 1 z.2).bind (rowGibbs R z.1))
    let E : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Fin D.N → ℝ) := ⟨_, hE₁⟩
    let Gibbs : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Configuration D.N) := ⟨_, hg⟩
    have : IsMarkovKernel E := ⟨fun z => (restart.2 z.1 q 1 z.2 q.property.2).1⟩
    have : IsMarkovKernel Gibbs := ⟨fun z => (hrow D.N R hR).2.2.1 z.1 z.2⟩
    let G := (Kernel.id ×ₖ E).map (fun z =>
      (z.1.1, z.2) : (Couplings D.N × (Fin D.N → ℝ)) × (Fin D.N → ℝ) →
        Couplings D.N × (Fin D.N → ℝ))
    have hgmap : Measurable (fun z : (Couplings D.N × (Fin D.N → ℝ)) ×
        (Fin D.N → ℝ) => (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
    have hG (z) : G z = (E z).map (Prod.mk z.1) := by
      have htag : (Kernel.id ×ₖ E) z = (E z).map (Prod.mk z) := by
        ext s hs
        rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
      rw [Kernel.map_apply _ hgmap, htag, Measure.map_map hgmap measurable_prodMk_left]
      rfl
    convert Kernel.measurable (Gibbs ∘ₖ G) using 1
    funext z
    rw [Kernel.comp_apply, hG]
    change (edgeEndpoint R z.1 q 1 z.2).bind (rowGibbs R z.1) =
      ((edgeEndpoint R z.1 q 1 z.2).map (Prod.mk z.1)).bind (fun w => rowGibbs R w.1 w.2)
    exact (bind_map_measurable _ measurable_prodMk_left hg).symm
  let FProd := fun z => (F z).prod (F z)
  have hFProd : Measurable FProd := by
    let KF : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Configuration D.N) := ⟨F, hF⟩
    have : IsMarkovKernel KF := ⟨fun z => probability_rowTailSpins hrow R hR z.1 q z.2⟩
    convert Kernel.measurable (KF ×ₖ KF) using 1
    funext z
    exact (Kernel.prod_apply KF KF z).symm
  change (rowRoot R).bind (fun g => (K₀ g).bind (rowForkSpins R g q)) =
    ((rowRoot R).bind (fun g => (K₀ g).map (Prod.mk g))).bind FProd
  rw [Measure.bind_bind (measurable_tag hK₀ hK₀prob).aemeasurable hFProd.aemeasurable]
  congr 1
  funext g
  rw [bind_map_measurable _ measurable_prodMk_left hFProd]
  rfl

private theorem physicalSourceSpectator (hlimit : RowLimitStatement) (hrow : RowKernelStatement)
    (D : Trial) (hN : 2 ≤ D.N) (l : ℕ) (G : OriginalTree l) (color : Fin 2)
    (hAS : AdmissibleRow (sourceEndpointRow D color)) :
    sourcePhysicalSpinsLaw D G color = physicalSpinsLaw D G := by
  let S := sourceEndpointRow D color
  let R := physicalRow D
  let q := G.level
  let T := G.tree
  have hAR : AdmissibleRow R := physicalSourceRow_admissible D
  have hS : Marked.RecordKernelsOn S q := Marked.recordKernelsOn_of_rowKernel S q hrow hAS G.schedule.2.1 G.schedule.1
  have hR : Marked.RecordKernelsOn R q := Marked.recordKernelsOn_of_rowKernel R q hrow hAR G.schedule.2.1 G.schedule.1
  let f := sourceRetainedDisorder D color
  let g := sourceRetainedRecord D color T
  have hf := measurable_sourceRetainedDisorder D color
  have hg := measurable_sourceRetainedRecord D color T
  let F := fun u => treeContinuation S u q T 0
  let B := fun v => treeContinuation R v q T 0
  have hF : Measurable F := (hS T).1.comp (measurable_id.prodMk measurable_const)
  have hB : Measurable B := (hR T).1.comp (measurable_id.prodMk measurable_const)
  have hproj (u) : (F u).map g = B (f u) :=
    sourceRetained_continuation D color q G.schedule.1 hS hR (sourceEndpoint_retainedClock D color)
      (fun u x => endpoint_gibbs D hN color hrow u x hAS)
      (fun u x a b hab => endpoint_edge hlimit hrow D hN color hAS u a b hab x) T u 0
  have hRoot : (rowRoot S).map f = rowRoot R := endpoint_root hlimit D hN color hAS
  have hRaw : (rawLaw S q T).map (Prod.map f g) = rawLaw R q T := by
    rw [rawLaw, rawLaw, map_bind_record _ F B f g hf hg hF hB (fun _ => (hS T).2 _ _)
      (fun _ => (hR T).2 _ _) hproj, hRoot]
  let spin := fun (y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) T)
    (i : Fin l) => spinAt (E := VectorBrownianSample D.N) (G.labels i) y.2
  have hspin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin T (G.labels i)).comp measurable_snd
  change (rawLaw S q T).map _ = (rawLaw R q T).map spin
  rw [← hRaw, Measure.map_map hspin (hf.prodMap hg)]
  congr 1
  funext y i
  exact (sourceRetainedRecord_spinAt D color T (G.labels i) y.2).symm

theorem actualPhysicalSourceEndpoint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) (l : ℕ) (G : OriginalTree l) (color : Fin 2) :
    (∀ σ τ : SourceSpin D, sourceFullOverlap D color σ τ =
      overlap D.N (sourcePhysicalSpin D color σ) (sourcePhysicalSpin D color τ)) ∧
    sourcePhysicalSpinsLaw D G color = physicalSpinsLaw D G ∧
    ∀ (i j : Fin l), i ≠ j →
      let q := meetLevel G.level (G.labels i) (G.labels j)
      (sourcePhysicalSpinsLaw D G color).map (fun spins => (spins i, spins j)) =
        (replicaLaw D q).map Prod.snd := by
  let limit := (Marked.physicalNormalizationV3 Marked.trialVarianceTransportV4).1
  let row := Marked.normalizedRowLawsV3.1
  let path := Marked.rowSemigroupV3
  have hAdm : AdmissibleRow (sourceEndpointRow D color) := (rows_of_clockGeometry D hClock).1 _
  have hSpins := physicalSourceSpectator limit row D hN l G color hAdm
  refine ⟨sourcePhysicalSpin_overlap_endpoint D hN color,hSpins,?_⟩
  intro i j hij
  let q := meetLevel G.level (G.labels i) (G.labels j)
  change (sourcePhysicalSpinsLaw D G color).map (fun spins => (spins i, spins j)) =
    (replicaLaw D q).map Prod.snd
  rw [hSpins, physicalSpinsPair row path D l G i j hij, replicaLaw_pair_eq_nativeFork]
  change (physicalSourceForkState D q).bind _ = _
  rw [physicalSourceForkState_eq_native D hρ q]
  congr 1
  funext z
  rw [physicalSourceForkArm_eq_native D hρ q z]

end
end SKSharp
