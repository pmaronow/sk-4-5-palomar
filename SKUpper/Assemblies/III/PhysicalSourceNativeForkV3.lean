module
public import SKUpper.Assemblies.III.PhysicalSourceNativeArmV3
public import SKUpper.Assemblies.III.PhysicalSourceNativePairV3

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon
open scoped NNReal
namespace SKUpper
open QuantitativePaper

set_option maxHeartbeats 700000

private theorem physicalNativeForkEntrance_restart (D : Trial) (q : Level)
    (z : Couplings D.N × VectorBrownianSample D.N) :
    physicalNativeForkEntrance D q z =
      (z.1, physicalNativeEdgeField D z.1 0 q 0
        (fun i => canonicalFutureBrownianPath 0 (z.2 i))) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let sample : VectorDisorderBrownianSample D.N := ((z.1, 0), z.2)
  have hq : (q : ℝ).toNNReal ≤ vectorRestartHorizon (0 : Level) := by
    simpa [vectorRestartHorizon] using Real.toNNReal_mono q.property.2
  have h := vectorAdditiveState_restart d σ 0 (0 : Level) sample (q : ℝ).toNNReal hq
  have hz := vectorMeasureState_zero D.profile.val D.β (oldTime D) (oldTimeBound D) sample
  change vectorAdditiveState d σ 0 1 0 sample = 0 at hz
  change _ = _
  unfold physicalNativeForkEntrance physicalNativeEdgeField
  simp only [Level, show ((0 : Level) : ℝ) = 0 from rfl, Real.toNNReal_zero, zero_add, hz,
    Real.coe_toNNReal _ q.property.1] at h
  simp only [show ((0 : Level) : ℝ) = 0 from rfl, sub_zero]
  exact congrArg (fun y => (z.1, WithLp.ofLp y)) h

theorem physicalSourceForkState_eq_native_of_edge
    (h : PhysicalSourceNativeEdgeV3Statement) (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (hD : sourceTestDomain D K tag) (q : Level) :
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
  rw [h D K tag hD g 0 q 0 q.property.1, independentNoiseKernel_apply _ _ hF]

theorem physicalSourceNativeForkV3_of_edge
    (h : PhysicalSourceNativeEdgeV3Statement) : PhysicalSourceNativeForkV3Statement := by
  intro D K tag hD q
  exact ⟨physicalSourceForkState_eq_native_of_edge h D K tag hD q,
    physicalSourceForkArm_eq_native_of_edge h D K tag hD q⟩

end SKUpper
