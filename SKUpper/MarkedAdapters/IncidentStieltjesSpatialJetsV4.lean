module
public import SKUpper.MarkedAdapters.IncidentLogSpatialJetsV4
public import SKUpper.MarkedAdapters.EuclideanParameterJetsV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter QuantitativePaper
open scoped Topology Classical
namespace SKUpper.Marked.IncidentSpatial

theorem integral_spatialLogJets_withDerivativesV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f : Ω × EuclideanSpace ℝ I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hm : Measurable f) (h : ∀ z, SpatialLogJetsV4 (fun g => f (z,g)) K)
    (h₀ : Integrable (fun z => f (z,0)) ν) :
    SpatialLogJetsV4 (fun g => ∫ z, f (z,g) ∂ν) (K * ν.real univ) ∧
      ∀ (r : ℕ), 1 ≤ r → r ≤ 2 → ∀ g,
        Integrable (fun z => iteratedFDeriv ℝ r (fun v => f (z,v)) g) ν ∧
        iteratedFDeriv ℝ r (fun v => ∫ z, f (z,v) ∂ν) g =
          ∫ z, iteratedFDeriv ℝ r (fun v => f (z,v)) g ∂ν := by
  let F := fun (g : EuclideanSpace ℝ I) (z : Ω) => f (z,g)
  have hL (z) : LipschitzWith K.toNNReal (fun g => f (z,g)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((h z).1.differentiable (by norm_num))
    intro g
    change ‖fderiv ℝ (fun u => f (z,u)) g‖ ≤ (K.toNNReal : ℝ)
    simpa only [Real.coe_toNNReal K hK,norm_iteratedFDeriv_one] using (h z).2 1 le_rfl (by decide) g
  have hMeas (i : ℕ) (hi : i ≤ 2) (g : EuclideanSpace ℝ I) :
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ i (fun y => F y z) g) ν :=
    ((stronglyMeasurable_euclideanIteratedFDeriv_familyV4 f hm (fun z => (h z).1) i hi).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hDom (x : EuclideanSpace ℝ I) : ∃ s ∈ 𝓝 x, ∃ B : ℕ → Ω → ℝ, (∀ j, j ≤ 2 → Integrable (B j) ν) ∧
      ∀ j, j ≤ 2 → ∀ y ∈ s, ∀ z, ‖iteratedFDeriv ℝ j (fun g => F g z) y‖ ≤ B j z := by
    let C := K*(‖x‖+1) + K
    refine ⟨Metric.ball x 1,Metric.ball_mem_nhds _ zero_lt_one,fun _ z => ‖F 0 z‖ + C,
      fun _ _ => h₀.norm.add (integrable_const C),?_⟩
    intro j hj y hy z
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hdiff := (hL z).norm_sub_le y 0
      simp only [sub_zero,Real.coe_toNNReal _ hK] at hdiff
      have hb : ‖y-x‖ ≤ 1 := (mem_ball_iff_norm.mp hy).le
      have hy' : ‖y‖ ≤ ‖x‖+1 := by linarith [norm_le_norm_sub_add y x]
      have val := norm_le_norm_sub_add (F y z) (F 0 z)
      exact val.trans (by dsimp only [F,C] at *; linarith [mul_le_mul_of_nonneg_left hy' hK])
    | succ j =>
      exact ((h z).2 _ (by omega) hj y).trans (by dsimp only [C]; linarith [norm_nonneg (F 0 z),mul_nonneg hK (show 0 ≤ ‖x‖+1 by positivity)])
  have hEq (r : ℕ) (h₂ : r ≤ 2) (g : EuclideanSpace ℝ I) :=
    iteratedFDeriv_integral_of_dominated_derivatives 2 ν F (fun z => (h z).1) hMeas hDom r h₂ g
  refine ⟨⟨contDiff_integral_of_dominated_derivatives 2 ν F (fun z => (h z).1) hMeas hDom,?_⟩,?_⟩
  · intro r hr h₂ g
    rw [hEq r h₂ g]
    exact norm_integral_le_of_norm_le_const (.of_forall fun z => (h z).2 r hr h₂ g)
  · intro r hr h₂ g
    exact ⟨Integrable.of_bound (hMeas r h₂ g) K (.of_forall fun z => (h z).2 r hr h₂ g), hEq r h₂ g⟩

theorem integral_spatialLogJetsV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f : Ω × EuclideanSpace ℝ I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hm : Measurable f) (h : ∀ z, SpatialLogJetsV4 (fun g => f (z,g)) K)
    (h₀ : Integrable (fun z => f (z,0)) ν) :
    SpatialLogJetsV4 (fun g => ∫ z, f (z,g) ∂ν) (K * ν.real univ) :=
  (integral_spatialLogJets_withDerivativesV4 ν f K hK hm h h₀).1

theorem directional_integral_spatialLogJetsV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (f : Ω × EuclideanSpace ℝ I → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hm : Measurable f) (h : ∀ z, SpatialLogJetsV4 (fun g => f (z,g)) K)
    (h₀ : Integrable (fun z => f (z,0)) ν) (g b : EuclideanSpace ℝ I) :
    let F := fun v => ∫ z, f (z,v) ∂ν
    fderiv ℝ F g b = ∫ z, fderiv ℝ (fun v => f (z,v)) g b ∂ν ∧
    fderiv ℝ (fderiv ℝ F) g b b = ∫ z, fderiv ℝ (fderiv ℝ (fun v => f (z,v))) g b b ∂ν := by
  intro F
  have he := (integral_spatialLogJets_withDerivativesV4 ν f K hK hm h h₀).2
  obtain ⟨hi₁,he₁⟩ := he 1 le_rfl (by decide) g
  obtain ⟨hi₂,he₂⟩ := he 2 (by decide) le_rfl g
  constructor
  · simpa only [iteratedFDeriv_one_apply, ContinuousMultilinearMap.integral_apply hi₁] using
      congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => EuclideanSpace ℝ I) ℝ => T (fun _ => b)) he₁
  · simpa only [iteratedFDeriv_two_apply, ContinuousMultilinearMap.integral_apply hi₂] using
      congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ I) ℝ => T (fun _ => b)) he₂

end SKUpper.Marked.IncidentSpatial
