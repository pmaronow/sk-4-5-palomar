module
public import SKUpper.Assemblies.II.RestartNativeExactGridMixed
public import SKUpper.Assemblies.II.RestartJointScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

theorem nativeGridPhysicalMixedScore_eq_joint {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (ht : t ≤ 1) (a : Level)
    (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool)
    (l : Fin n) (v : S → Configuration n → ℝ) (z : S)
    (hv : v z = fun σ => if selected σ then (1 : ℝ) else 0)
    (y : Level × VectorDisorderBrownianSample n) :
    let ν := Paper.parisiSchemeMeasure (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j))
    nativeGridPhysicalMixedScore μ j β t ht a p x selected l y =
      restartJointMixedScore ν β t ht ν (fun σ => Paper.spinSign (σ l)) v
        (z, (y.1, (p, vectorRestartState ν β t ht a p x ((y.1 : ℝ) - (a : ℝ)).toNNReal y.2))) := by
  intro ν
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let g := fun σ : Configuration n => Paper.spinSign (σ l)
  let w := fun σ : Configuration n => if selected σ then (1 : ℝ) else 0
  let ξ := vectorRestartState ν β t ht a p x ((y.1 : ℝ) - (a : ℝ)).toNNReal y.2
  have hc : restartJointCovariance ν β t ht g v (z,(y.1,(p,ξ))) =
      schemeEndpointSpinCovariance s β t ht y.1 g w (p,ξ) := by
    unfold restartJointCovariance schemeEndpointSpinCovariance
    rw [hv]
  have hJ : (∫ r in Ioi y.1, finiteSchemeRestartFreshCovariance s β t ht y.1 p ξ g w r
      ∂(ν : Measure Level)) =
    ∫ r in Ioi y.1, restartJointFreshCovariance ν β t ht g v (r, (z, (y.1, (p,ξ))))
      ∂(ν : Measure Level) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have he := restartJointFreshCovariance_eq_restart ν β t ht g v z (show y.1 < r from hr).le (p,ξ)
    refine Eq.trans ?_ he.symm
    unfold finiteSchemeRestartFreshCovariance
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    unfold restartJointCovariance schemeEndpointSpinCovariance
    dsimp only
    rw [hv]
  unfold nativeGridPhysicalMixedScore restartJointMixedScore
  dsimp only
  change Real.sqrt ((1-t)*β^2) * (Paper.parisiCDF ν y.1 *
      schemeEndpointSpinCovariance s β t ht y.1 g w (p,ξ) +
      ∫ r in Ioi y.1, finiteSchemeRestartFreshCovariance s β t ht y.1 p ξ g w r ∂(ν : Measure Level)) =
    Real.sqrt ((1-t)*β^2) * (Paper.parisiCDF ν y.1 *
      restartJointCovariance ν β t ht g v (z,(y.1,(p,ξ))) +
      ∫ r in Ioi y.1, restartJointFreshCovariance ν β t ht g v (r, (z, (y.1, (p,ξ)))) ∂(ν : Measure Level))
  rw [hc, hJ]

theorem nativeGridPhysicalMixedScore_data {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (ht : t ≤ 1) (a b : Level)
    (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool) (l : Fin n) :
    Measurable (nativeGridPhysicalMixedScore μ j β t ht a p x selected l) ∧
      Integrable (nativeGridPhysicalMixedScore μ j β t ht a p x selected l)
        ((elapsedMeasure a b).prod (vectorDisorderBrownianMeasure n)) := by
  let ν := Paper.parisiSchemeMeasure (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j))
  let g := fun σ : Configuration n => Paper.spinSign (σ l)
  let v := fun (_ : Unit) (σ : Configuration n) => if selected σ then (1 : ℝ) else 0
  let X (y : Level × VectorDisorderBrownianSample n) :=
    vectorRestartState ν β t ht a p x ((y.1 : ℝ) - (a : ℝ)).toNNReal y.2
  let Z := Level × VectorDisorderBrownianSample n
  let f (y : Z) : ℝ≥0 × VectorDisorderBrownianSample n :=
    (((y.1 : ℝ) - (a : ℝ)).toNNReal, y.2)
  have hf : Measurable f :=
    (continuous_real_toNNReal.measurable.comp
      ((continuous_subtype_val.measurable.comp measurable_fst).sub measurable_const)).prodMk measurable_snd
  have hX : Measurable X := by
    intro A hA
    exact hf ((measurable_uncurry_vectorRestartState ν β t ht a p x) hA)
  have hv (z : Unit) (σ : Configuration n) : ‖v z σ‖ ≤ 1 := by unfold v; split <;> norm_num
  have hg (σ : Configuration n) : ‖g σ‖ ≤ 1 := by
    cases h : σ l <;> simp [g, Paper.spinSign, h]
  rw [funext (nativeGridPhysicalMixedScore_eq_joint μ j β t ht a p x selected l v () rfl)]
  let G (y : Z) : Unit × (Level × VectorState n) := ((), (y.1, (p, X y)))
  have hG : Measurable G := measurable_const.prodMk
    (measurable_fst.prodMk (measurable_const.prodMk hX))
  have hm : Measurable (fun y : Z => restartJointMixedScore ν β t ht ν g v (G y)) := by
    intro A hA
    exact hG ((restartJointMixedScore_measurable ν β t ht ν g v
      (fun _ => measurable_const) hg hv) hA)
  refine ⟨hm, ?_⟩
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  exact (integrable_const _).mono' hm.aestronglyMeasurable
    (.of_forall fun y => restartJointMixedScore_bound ν β t ht ν g v hg hv ((),(y.1,(p,X y))))

end SKUpper
