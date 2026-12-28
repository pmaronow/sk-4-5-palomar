module
public import SX.Short.Statements.Local
import SKUpper.Assemblies.II.RestartProfileKernelConvergence
import QuantitativePaper.VectorNoisePathTrajectoryStability

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology

set_option maxHeartbeats 800000

noncomputable section

private def eventOne {Ω : Type*} (A : Set Ω) : Ω → ℝ :=
  A.indicator (fun _ => 1)

private theorem eventOne_mem_Icc {Ω : Type*} (A : Set Ω) (ω : Ω) :
    eventOne A ω ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ω ∈ A <;> simp [eventOne, h]

private theorem vectorRestartHorizon_real (q : Level) :
    (vectorRestartHorizon q : ℝ) = 1 - (q : ℝ) :=
  Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)

private theorem vectorRestartHorizon_le_one (q : Level) : vectorRestartHorizon q ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [vectorRestartHorizon_real, NNReal.coe_one]
  linarith [q.property.1]

private theorem restartPath_tendsto_of_drift {N : ℕ} (D : ℕ → VectorAdditiveDriftData N)
    (D₀ : VectorAdditiveDriftData N) (c : ℝ) (g : Couplings N × ℝ) (W : VectorWienerPath N)
    (hbound : ∀ j, (D j).bound = D₀.bound) (hlip : ∀ j, (D j).spatialLip = D₀.spatialLip)
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ))
    (hdrift : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (D j).drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s))
        atTop (𝓝 (D₀.drift s.toNNReal g (vectorNoiseStatePath D₀ c 1 ((g, x), W) s)))) :
    Tendsto (fun j => vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseStatePath D₀ c 1 ((g, x), W) r)) := by
  let Y := vectorNoiseStatePath D₀ c 1 ((g, x), W)
  let A (j : ℕ) (s : ℝ) := ‖(D j).drift s.toNNReal g (Y s) - D₀.drift s.toNNReal g (Y s)‖
  have hY : Continuous Y := continuous_vectorNoiseStatePath _ _ _ _
  have hAm (j : ℕ) : Measurable (A j) :=
    (((D j).measurable.comp (continuous_real_toNNReal.measurable.prodMk
      (measurable_const.prodMk hY.measurable))).sub
      (D₀.measurable.comp (continuous_real_toNNReal.measurable.prodMk
        (measurable_const.prodMk hY.measurable)))).norm
  have hAb (j : ℕ) (s : ℝ) : ‖A j s‖ ≤ 2 * (D₀.bound : ℝ) := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      simpa only [two_mul, hbound j] using add_le_add ((D j).norm_le s.toNNReal g (Y s))
        (D₀.norm_le s.toNNReal g (Y s)))
  have hAi (j : ℕ) : IntervalIntegrable (A j) volume 0 1 :=
    (intervalIntegrable_const (c := (2 * (D₀.bound : ℝ)))).mono_fun'
      (hAm j).aestronglyMeasurable (.of_forall (hAb j))
  have hAlim : Tendsto (fun j => ∫ s in (0 : ℝ)..1, A j s) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    have he : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
        Tendsto (fun j => A j s) atTop (𝓝 0) := by
      filter_upwards [hdrift] with s hs
      exact tendsto_iff_norm_sub_tendsto_zero.mp hs
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun _ => 2 * (D₀.bound : ℝ)) (.of_forall fun j => (hAm j).aestronglyMeasurable)
        (.of_forall fun j => .of_forall (hAb j)) (integrable_const _) he)
  have hb (j : ℕ) :
      dist (vectorNoiseStatePath (D j) c 1 ((g, xj j), W) (rj j)) (Y (rj j)) ≤
        (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) * Real.exp (D₀.spatialLip : ℝ) := by
    have hF := norm_vectorNoiseStatePath_sub_le_of_trajectory_forcing
      (D j) D₀ c 1 g g (xj j) x W (A j) (by rw [NNReal.coe_one]; exact hAi j)
      (fun _ _ => norm_nonneg _) (fun u _ => by simp only [A, Real.toNNReal_coe]; rfl)
      (rj j) (hj j)
    rw [NNReal.coe_one, hlip j] at hF
    rw [dist_eq_norm]
    refine hF.trans ?_
    have hrj : rj j ≤ 1 := by simpa only [NNReal.coe_one] using (hj j).2
    apply mul_le_mul_of_nonneg_left
    · exact Real.exp_le_exp.mpr (mul_le_of_le_one_right D₀.spatialLip.coe_nonneg hrj)
    · exact add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
        (fun _ _ => norm_nonneg _))
  have hbound' : Tendsto (fun j => (‖xj j - x‖ + ∫ s in (0 : ℝ)..1, A j s) *
      Real.exp (D₀.spatialLip : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_mul] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hx).add hAlim).mul_const (Real.exp (D₀.spatialLip : ℝ))
  have hdist := squeeze_zero (fun j => dist_nonneg) hb hbound'
  exact (hY.continuousAt.tendsto.comp hr).congr_dist
    (by simpa only [Function.comp_apply, dist_comm] using hdist)

private theorem restartDrift_ae_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    (Y : ℝ → Field N) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun j => (vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht)
          ((qj j : ℝ).toNNReal)).drift s.toNNReal g (Y s)) atTop
        (𝓝 ((vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
          ((q : ℝ).toNNReal)).drift s.toNNReal g (Y s))) := by
  have hbad : {s : ℝ | ¬ ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s)}.Countable :=
    (Paper.parisiCDF_monotone μ).countable_not_continuousAt.preimage (fun _ _ h => add_left_cancel h)
  have hCae : ∀ᵐ s ∂(volume : Measure ℝ), ContinuousAt (Paper.parisiCDF μ) ((q : ℝ) + s) :=
    ae_iff.mpr (hbad.measure_zero _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hCae] with s hs hsc
  have hqn : Tendsto (fun j => (qj j : ℝ) + s) atTop (𝓝 ((q : ℝ) + s)) :=
    (tendsto_subtype_rng.mp hq).add_const _
  have hg := tendstoUniformly_vectorMeasureGradient_of_CDFDistance (n := N) μ β t ht hD
  have hpar : Tendsto (fun j => (projIcc 0 1 zero_le_one ((qj j : ℝ) + s), g, Y s))
      atTop (𝓝 (projIcc 0 1 zero_le_one ((q : ℝ) + s), g, Y s)) :=
    ((continuous_projIcc (h := zero_le_one)).continuousAt.tendsto.comp hqn).prodMk_nhds
      tendsto_const_nhds
  have hgrad := hg.tendsto_comp (continuous_vectorMeasureGradient (n := N) μ β t ht).continuousAt hpar
  have hlim := ((hCDF hsc hqn).const_mul ((1 - t) * β ^ 2)).smul hgrad
  have hstep (ξ : Paper.ParisiMeasure) (u : Level) :
      (vectorTimeShiftDriftData (vectorMeasureDriftData ξ β t ht) ((u : ℝ).toNNReal)).drift
          s.toNNReal g (Y s) =
        (((1 - t) * β ^ 2) * Paper.parisiCDF ξ ((u : ℝ) + s)) •
          vectorMeasureGradient ξ β t (projIcc 0 1 zero_le_one ((u : ℝ) + s)) g (Y s) := by
    simp only [vectorTimeShiftDriftData, vectorMeasureDriftData, vectorMeasureDrift,
      NNReal.coe_add, Real.coe_toNNReal _ u.property.1, Real.coe_toNNReal _ hs.1.le]
  simpa only [hstep] using hlim

private theorem restartPath_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (W : VectorWienerPath N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x))
    {rj : ℕ → ℝ} {r : ℝ} (hr : Tendsto rj atTop (𝓝 r))
    (hj : ∀ j, rj j ∈ Icc 0 (vectorRestartHorizon (qj j) : ℝ))
    (hrq : r ∈ Icc 0 (vectorRestartHorizon q : ℝ)) :
    Tendsto (fun j => vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (rj j)) atTop
      (𝓝 (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) r)) := by
  have hunit (u : Level) : (vectorRestartHorizon u : ℝ) ≤ 1 := by
    rw [vectorRestartHorizon_real]
    linarith [u.property.1]
  have hf := restartPath_tendsto_of_drift
    (fun j => vectorTimeShiftDriftData (vectorMeasureDriftData (ν j) β t ht) ((qj j : ℝ).toNNReal))
    (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht) ((q : ℝ).toNNReal))
    (Real.sqrt ((1 - t) * β ^ 2)) g W (fun _ => rfl) (fun _ => rfl) hx hr
    (fun j => ⟨(hj j).1, by rw [NNReal.coe_one]; exact (hj j).2.trans (hunit (qj j))⟩)
    (restartDrift_ae_tendsto β t ht hD hCDF g hq
      (vectorNoiseStatePath (vectorTimeShiftDriftData (vectorMeasureDriftData μ β t ht)
        ((q : ℝ).toNNReal)) (Real.sqrt ((1 - t) * β ^ 2)) 1 ((g, x), W)))
  have he := hf.congr (fun j =>
    (vectorNoiseStatePath_horizon_eq _ _ _ 1 (vectorRestartHorizon_le_one (qj j))
      ((g, xj j), W) (rj j) (hj j)).symm)
  unfold vectorNoiseRestartStatePath
  exact he.trans_eq (congrArg nhds (vectorNoiseStatePath_horizon_eq _ _ _ 1
    (vectorRestartHorizon_le_one q) ((g, x), W) r hrq).symm)

private theorem spinKernel_real_eq_mean {N : ℕ} (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (q : Level) (g : Couplings N × ℝ) (x : Field N) (σ : Configuration N) :
    (cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ} =
      ∫ W, terminalMean (vectorTerminalExponent N β t g
        (vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
        (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ)))) (eventOne {σ})
        ∂vectorWienerMeasure N := by
  have h := cavityVectorEndpointSpinKernel_mean μ β t ht q (eventOne {σ}) (g, x)
  rw [eventOne, integral_indicator_const 1 (measurableSet_singleton σ), smul_eq_mul, mul_one] at h
  exact h

private theorem endpointSpin_tendsto {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    {μ : Paper.ParisiMeasure} {ν : ℕ → Paper.ParisiMeasure}
    (hD : Tendsto (fun j => Paper.parisiCDFDistance (ν j) μ) atTop (𝓝 0))
    (hCDF : ∀ {s : ℝ}, ContinuousAt (Paper.parisiCDF μ) s →
      ∀ {sj : ℕ → ℝ}, Tendsto sj atTop (𝓝 s) →
        Tendsto (fun j => Paper.parisiCDF (ν j) (sj j)) atTop (𝓝 (Paper.parisiCDF μ s)))
    (g : Couplings N × ℝ) (σ : Configuration N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun j => (cavityVectorEndpointSpinKernel (ν j) β t ht (qj j) (g, xj j)).real {σ})
      atTop (𝓝 ((cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ})) := by
  simp_rw [spinKernel_real_eq_mean]
  have hG := continuous_vectorTerminalMean_joint (n := N) β t (eventOne {σ})
  have hh (u : Level) : 1 - (u : ℝ) ∈ Icc 0 (vectorRestartHorizon u : ℝ) := by
    rw [vectorRestartHorizon_real]
    exact ⟨sub_nonneg.mpr u.property.2, le_rfl⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro j
    exact (hG.measurable.comp (measurable_const.prodMk
      ((measurable_uncurry_vectorNoiseRestartStatePath _ _ _).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))).aestronglyMeasurable
  · intro j
    exact .of_forall fun W => by
      rw [Real.norm_eq_abs]
      apply terminalMean_bound
      intro τ
      rw [abs_of_nonneg (eventOne_mem_Icc {σ} τ).1]
      exact (eventOne_mem_Icc {σ} τ).2
  · apply Filter.Eventually.of_forall
    intro W
    let Xj (j : ℕ) := vectorNoiseRestartStatePath (vectorMeasureDriftData (ν j) β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) (qj j) ((g, xj j), W) (1 - (qj j : ℝ))
    let X := vectorNoiseRestartStatePath (vectorMeasureDriftData μ β t ht)
      (Real.sqrt ((1 - t) * β ^ 2)) q ((g, x), W) (1 - (q : ℝ))
    have hcoe : Tendsto (fun j => (qj j : ℝ)) atTop (𝓝 (q : ℝ)) := tendsto_subtype_rng.mp hq
    have hre : Tendsto (fun j => 1 - (qj j : ℝ)) atTop (𝓝 (1 - (q : ℝ))) :=
      tendsto_const_nhds.sub hcoe
    have hX : Tendsto Xj atTop (𝓝 X) := by
      dsimp only [Xj, X]
      exact restartPath_tendsto (N := N) β t ht (μ := μ) (ν := ν) hD hCDF g W
        (qj := qj) (q := q) hq (xj := xj) (x := x) hx
        (rj := fun j => 1 - (qj j : ℝ)) (r := 1 - (q : ℝ)) hre
        (fun j => hh (qj j)) (hh q)
    have harg : Tendsto (fun j => (g, Xj j)) atTop (𝓝 (g, X)) :=
      tendsto_const_nhds.prodMk_nhds hX
    have hcomp := (hG.tendsto (g, X)).comp harg
    simpa only [Function.comp_def, Xj, X] using hcomp

private theorem endpointSpin_tendsto_fixed {N : ℕ} (β t : ℝ) (ht : t ≤ 1)
    (μ : Paper.ParisiMeasure) (g : Couplings N × ℝ) (σ : Configuration N)
    {qj : ℕ → Level} {q : Level} (hq : Tendsto qj atTop (𝓝 q))
    {xj : ℕ → Field N} {x : Field N} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun j => (cavityVectorEndpointSpinKernel μ β t ht (qj j) (g, xj j)).real {σ})
      atTop (𝓝 ((cavityVectorEndpointSpinKernel μ β t ht q (g, x)).real {σ})) := by
  refine endpointSpin_tendsto (ν := fun _ => μ) β t ht ?_ ?_ g σ hq hx
  · have h0 : Paper.parisiCDFDistance μ μ = 0 := by
      simp [Paper.parisiCDFDistance]
    simp only [h0]
    exact tendsto_const_nhds
  · intro s hs sj hsj
    exact hs.tendsto.comp hsj

open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Heat.Placement
  SKSharp.Heat.MarkedNames

section Kernels
variable {X : Type}

private abbrev pairF (c d : X) : CompactForest X :=
  .cons (.leaf (c ::ₘ 0)) (.cons (.leaf (d ::ₘ 0)) .nil)

private def shp : List (X × X) → CompactForestShape X
  | [] => .nil
  | (c,d)::ns => .cons (.fork (forestShapeOf (pairF c d)).1)
      (.cons (.fork (forestShapeOf (.nil : CompactForest X)).1) (shp ns))

private def kk (D : Trial) : (ns : List (X × X)) → List Level →
    Kernel (Sample D) (ForestOutcome (Configuration D.N) (shp ns))
  | [], _ => Kernel.const _ (Measure.dirac ())
  | (c,d)::ns, ls =>
    trialPathForest D (ls.headD 0) (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ×ₖ
      (trialPathForest D (ls.headD 0) (forestShapeOf (.nil : CompactForest X)).1
        (forestShapeOf (.nil : CompactForest X)).2 ×ₖ kk D ns ls.tail)

private theorem kk_markov (D : Trial) : ∀ (ns : List (X × X)) (ls : List Level),
    IsMarkovKernel (kk D ns ls)
  | [], _ => by
    rw [kk]
    exact inferInstanceAs (IsMarkovKernel (Kernel.const (Sample D) (Measure.dirac ())))
  | (c,d)::ns, ls => by
    let L := trialPathForest D (ls.headD 0) (forestShapeOf (pairF c d)).1
      (forestShapeOf (pairF c d)).2
    let R := trialPathForest D (ls.headD 0) (forestShapeOf (.nil : CompactForest X)).1
      (forestShapeOf (.nil : CompactForest X)).2
    let _ : IsMarkovKernel L := trialPathForest_markov D _ _ _
    let _ : IsMarkovKernel R := trialPathForest_markov D _ _ _
    let _ : IsMarkovKernel (kk D ns ls.tail) := kk_markov D ns ls.tail
    change IsMarkovKernel (L ×ₖ (R ×ₖ kk D ns ls.tail))
    exact Kernel.IsMarkovKernel.prod L (R ×ₖ kk D ns ls.tail)

private abbrev SM (D : Trial) (X : Type) :=
  Σ sh : CompactForestShape X, Measure (ForestOutcome (Configuration D.N) sh)

private theorem comb_sigma (D : Trial) (ω : Sample D) : ∀ L : Observations X,
    (⟨(comb L).sideShape, (comb L).trialSideKernel D ω⟩ : SM D X) =
    ⟨shp (L.map Prod.snd), kk D (L.map Prod.snd) (L.map Prod.fst) ω⟩
  | [] => rfl
  | (q,c,d)::s => by
    have ih := comb_sigma D ω s
    have := kk_markov D (s.map Prod.snd) (s.map Prod.fst)
    have := (comb s).trialSideKernel_markov D
    have := trialPathForest_markov D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2
    have := trialPathForest_markov D q (forestShapeOf (.nil : CompactForest X)).1
      (forestShapeOf (.nil : CompactForest X)).2
    have h := congrArg (fun p : SM D X =>
      (⟨.cons (.fork (forestShapeOf (pairF c d)).1)
          (.cons (.fork (forestShapeOf (.nil : CompactForest X)).1) p.1),
        (trialPathForest D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ω).prod
          ((trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1
            (forestShapeOf (.nil : CompactForest X)).2 ω).prod p.2)⟩ : SM D X)) ih
    refine Eq.trans ?_ (h.trans ?_)
    · show (⟨.cons (.fork (forestShapeOf (pairF c d)).1)
          (.cons (.fork (forestShapeOf (.nil : CompactForest X)).1) (comb s).sideShape),
        (trialPathForest D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ×ₖ
          (trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1
            (forestShapeOf (.nil : CompactForest X)).2 ×ₖ (comb s).trialSideKernel D)) ω⟩ : SM D X) = _
      rw [Kernel.prod_apply, Kernel.prod_apply]
    · show _ = (⟨.cons (.fork (forestShapeOf (pairF c d)).1)
          (.cons (.fork (forestShapeOf (.nil : CompactForest X)).1) (shp (s.map Prod.snd))),
        (trialPathForest D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ×ₖ
          (trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1
            (forestShapeOf (.nil : CompactForest X)).2 ×ₖ
              kk D (s.map Prod.snd) (s.map Prod.fst))) ω⟩ : SM D X)
      rw [Kernel.prod_apply, Kernel.prod_apply]

private theorem prod3_real {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite ν] [SFinite ρ]
    (x : α) (y : β) (z : γ) :
    (μ.prod (ν.prod ρ)).real {(x, y, z)} = μ.real {x} * (ν.real {y} * ρ.real {z}) := by
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton]
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

private def E (D : Trial) (q : Level) (ω : Sample D) (σ : Configuration D.N) : ℝ :=
  (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
    (SKSharp.Thermal.vectorTrialObservation D q ω.1)).real {σ}

private theorem pair_mass (D : Trial) (q : Level) (c d : X) (ω : Sample D)
    (a : ForestOutcome (Configuration D.N) (forestShapeOf (pairF c d)).1) :
    (trialPathForest D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ω).real {a} =
      E D q ω a.1 * E D q ω a.2.1 := by
  let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hK : IsMarkovKernel K := by dsimp only [K]; infer_instance
  have hm : (trialPathForest D q (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ω) =
      (K (SKSharp.Thermal.vectorTrialObservation D q ω.1)).prod
        ((K (SKSharp.Thermal.vectorTrialObservation D q ω.1)).prod (Measure.dirac ())) := by
    unfold trialPathForest
    rw [Kernel.comap_apply]
    change (K ×ₖ (K ×ₖ Kernel.const _ (Measure.dirac ()))) _ = _
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply]
    rfl
  obtain ⟨a1, a2, a3⟩ := a
  rw [hm]
  refine (prod3_real (K (SKSharp.Thermal.vectorTrialObservation D q ω.1))
    (K (SKSharp.Thermal.vectorTrialObservation D q ω.1)) (Measure.dirac ()) a1 a2 a3).trans ?_
  have h1 : (Measure.dirac ()).real ({()} : Set Unit) = 1 := by
    simp [measureReal_def]
  exact congrArg (fun t => (K (SKSharp.Thermal.vectorTrialObservation D q ω.1)).real {a1} *
    ((K (SKSharp.Thermal.vectorTrialObservation D q ω.1)).real {a2} * t)) h1 |>.trans (by
      rw [mul_one]; rfl)

private theorem nil_mass (D : Trial) (q : Level) (ω : Sample D)
    (b : ForestOutcome (Configuration D.N) (forestShapeOf (.nil : CompactForest X)).1) :
    (trialPathForest D q (forestShapeOf (.nil : CompactForest X)).1
      (forestShapeOf (.nil : CompactForest X)).2 ω).real {b} = 1 := by
  cases b
  unfold trialPathForest
  rw [Kernel.comap_apply]
  change ((Kernel.const (VectorState D.N) (Measure.dirac ())) _).real ({()} : Set Unit) = 1
  rw [Kernel.const_apply]
  simp [measureReal_def]

private theorem kk_mass (D : Trial) (c d : X) (ns : List (X × X)) (ls : List Level)
    (ω : Sample D) (y : ForestOutcome (Configuration D.N) (shp ((c,d)::ns))) :
    (kk D ((c,d)::ns) ls ω).real {y} =
      E D (ls.headD 0) ω y.1.1 * E D (ls.headD 0) ω y.1.2.1 * (kk D ns ls.tail ω).real {y.2.2} := by
  have := kk_markov D ns ls.tail
  have := trialPathForest_markov D (ls.headD 0) (forestShapeOf (pairF c d)).1
    (forestShapeOf (pairF c d)).2
  have := trialPathForest_markov D (ls.headD 0) (forestShapeOf (.nil : CompactForest X)).1
    (forestShapeOf (.nil : CompactForest X)).2
  have hk : kk D ((c,d)::ns) ls ω =
      (trialPathForest D (ls.headD 0) (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2
        ω).prod ((trialPathForest D (ls.headD 0) (forestShapeOf (.nil : CompactForest X)).1
        (forestShapeOf (.nil : CompactForest X)).2 ω).prod (kk D ns ls.tail ω)) := by
    show (trialPathForest D (ls.headD 0) (forestShapeOf (pairF c d)).1 (forestShapeOf (pairF c d)).2 ×ₖ
      (trialPathForest D (ls.headD 0) (forestShapeOf (.nil : CompactForest X)).1
        (forestShapeOf (.nil : CompactForest X)).2 ×ₖ kk D ns ls.tail)) ω = _
    rw [Kernel.prod_apply, Kernel.prod_apply]
  obtain ⟨y1, y2, y3⟩ := y
  rw [hk]
  refine (prod3_real _ _ _ y1 y2 y3).trans ?_
  rw [pair_mass, nil_mass, one_mul]

private theorem E_tendsto (D : Trial) (ω : Sample D) (σ : Configuration D.N) {qn : ℕ → Level}
    {q : Level} (hq : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => E D (qn n) ω σ) atTop (𝓝 (E D q ω σ)) := by
  unfold E SKSharp.Thermal.vectorTrialObservation
  refine endpointSpin_tendsto_fixed D.β (oldTime D) (oldTimeBound D) D.profile.val ω.1.1 σ hq ?_
  exact ((continuous_vectorMeasureState _ _ _ _ ω.1).comp
    (continuous_real_toNNReal.comp continuous_subtype_val)).continuousAt.tendsto.comp hq

private theorem headD_getD (l : List Level) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

private theorem tail_getD (l : List Level) (i : ℕ) : l.tail.getD i 0 = l.getD (i+1) 0 := by
  cases l <;> simp

private theorem kk_tendsto (D : Trial) (ω : Sample D) : ∀ (ns : List (X × X))
    (lsn : ℕ → List Level) (ls : List Level),
    (∀ i, Tendsto (fun n => (lsn n).getD i 0) atTop (𝓝 (ls.getD i 0))) →
    ∀ y, Tendsto (fun n => (kk D ns (lsn n) ω).real {y}) atTop (𝓝 ((kk D ns ls ω).real {y}))
  | [], lsn, ls, _, y => by
    simp only [kk]
    exact tendsto_const_nhds
  | (c,d)::ns, lsn, ls, h, y => by
    simp only [kk_mass]
    have h0 : Tendsto (fun n => (lsn n).headD 0) atTop (𝓝 (ls.headD 0)) := by
      simpa only [headD_getD] using h 0
    have ht : ∀ i, Tendsto (fun n => (lsn n).tail.getD i 0) atTop (𝓝 (ls.tail.getD i 0)) :=
      fun i => by simpa only [tail_getD] using h (i+1)
    exact ((E_tendsto D ω _ h0).mul (E_tendsto D ω _ h0)).mul (kk_tendsto D ω ns _ _ ht y.2.2)

end Kernels

private def Ψ {O : Type} (D : Trial) (G : (O → Configuration D.N) → ℝ) (p : SM D (Name O)) : ℝ :=
  ∫ y, G (fun o => readName (S := Configuration D.N) (CompactShape.fork p.1) y (.inl o)) ∂p.2

private theorem names_eq {j : ℕ} (v w : Fin j → Level) :
    (jointPast v).map Prod.snd = (jointPast w).map Prod.snd := by
  simp [jointPast, List.map_ofFn, Function.comp_def]

private theorem side_eq (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N)
    (ω : Sample D) :
    jointSideAverage D x G ω = Ψ D G ⟨shp ((jointPast x.1).map Prod.snd),
      kk D ((jointPast x.1).map Prod.snd) (List.ofFn x.1) ω⟩ := by
  have h := congrArg (Ψ D G) (comb_sigma D ω (jointPast x.1))
  have hf : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    simp [jointPast, List.map_ofFn, Function.comp_def]
  rw [hf] at h
  exact h

private theorem Ψ_sum {O : Type} (D : Trial) (G : (O → Configuration D.N) → ℝ)
    (sh : CompactForestShape (Name O)) (μ : Measure (ForestOutcome (Configuration D.N) sh))
    [IsFiniteMeasure μ] :
    Ψ D G ⟨sh, μ⟩ = ∑ y, μ.real {y} •
      G (fun o => readName (S := Configuration D.N) (CompactShape.fork sh) y (.inl o)) := by
  have := forestOutcomeSingleton (S := Configuration D.N) sh
  exact integral_fintype Integrable.of_finite

private theorem side_tendsto (D : Trial) {j : ℕ} {vn : ℕ → Fin j → Level} {v : Fin j → Level}
    (hv : Tendsto vn atTop (𝓝 v)) (pn : ℕ → Level) (p : Level) (G : JointTest j D.N)
    (ω : Sample D) :
    Tendsto (fun n => jointSideAverage D (vn n, pn n) G ω) atTop
      (𝓝 (jointSideAverage D (v, p) G ω)) := by
  have e : ∀ (w : Fin j → Level) (q : Level), jointSideAverage D (w, q) G ω =
      Ψ D G ⟨shp ((jointPast v).map Prod.snd),
        kk D ((jointPast v).map Prod.snd) (List.ofFn w) ω⟩ := by
    intro w q
    rw [side_eq, names_eq w v]
  simp only [e]
  have := fun ls => kk_markov D ((jointPast v).map Prod.snd) ls
  simp only [Ψ_sum]
  have hget : ∀ i, Tendsto (fun n => (List.ofFn (vn n)).getD i 0) atTop
      (𝓝 ((List.ofFn v).getD i 0)) := by
    intro i
    by_cases hi : i < j
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
        dite_true, Option.getD_some]
      exact ((continuous_apply (⟨i, hi⟩ : Fin j)).tendsto v).comp hv
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
        dite_false, Option.getD_none]
      exact tendsto_const_nhds
  refine tendsto_finsetSum _ fun y _ => ?_
  exact (kk_tendsto D ω _ _ _ hget y).smul_const _

private theorem side_bound (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) {C : ℝ}
    (hC : ∀ y, |G y| ≤ C) (ω : Sample D) : |jointSideAverage D x G ω| ≤ C := by
  have := (comb (jointPast x.1)).trialSideKernel_markov D
  have h := norm_integral_le_of_norm_le_const
    (μ := (comb (jointPast x.1)).trialSideKernel D ω)
    (f := fun y => G (fun o => readSideName D (comb (jointPast x.1)) y (.inl o))) (C := C)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hC _)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem int_tendsto (D : Trial) {j : ℕ} {vn : ℕ → Fin j → Level} {v : Fin j → Level}
    (hv : Tendsto vn atTop (𝓝 v)) (pn : ℕ → Level) (p : Level) (G : JointTest j D.N)
    (w : Path.Point D → ℝ) (hw : MemLp w ⊤ (Path.law D)) :
    Tendsto (fun n => ∫ ω, jointSideAverage D (vn n, pn n) G ω * w ω ∂Path.law D) atTop
      (𝓝 (∫ ω, jointSideAverage D (v, p) G ω * w ω ∂Path.law D)) := by
  obtain ⟨C, _, hC⟩ := SKSharp.Heat.Sites.finite_bound G
  have hwi : Integrable w (Path.law D) := hw.integrable le_top
  have hb : ∀ y, ‖G y‖ ≤ C := fun y => by rw [Real.norm_eq_abs]; exact hC y
  refine tendsto_integral_of_dominated_convergence (fun ω => C * ‖w ω‖) ?_
    (hwi.norm.const_mul C) ?_ ?_
  · intro n
    exact ((SKSharp.Heat.Sites.rawPrefixRead_memLp_top D (comb (jointPast (vn n))) G
      hb).aestronglyMeasurable).mul hw.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun ω => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (side_bound D _ G hC ω) (norm_nonneg _)
  · exact Eventually.of_forall fun ω => (side_tendsto D hv pn p G ω).mul_const _

private def prin (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  (blend D)^2/2 * rightCurvature D (varianceMap D x.2) *
    ∫ ω, jointSideAverage D x G ω * (centeredSelf D x.2 ω)^2 ∂Path.law D

private def nois (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  ∫ ω, jointSideAverage D x (fun z => |G z|) ω *
    (Energy.V D x.2 ω + 2*Path.covarianceForm D x.2 (Path.x D x.2 ω) ω) ∂Path.law D

private theorem abs_centeredSelf_le_one (D : Trial) (q : Level) (x : Sample D) :
    |centeredSelf D q x| ≤ 1 := by
  have ⟨h₀, h₁⟩ := QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
    D.profile.val D.β (oldTime D) (oldTimeBound D) q x
  have ⟨hm₀, hm₁⟩ := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  change 0 ≤ selfOverlap D q x at h₀
  change selfOverlap D q x ≤ 1 at h₁
  change 0 ≤ expectedSelfOverlap D q at hm₀
  change expectedSelfOverlap D q ≤ 1 at hm₁
  rw [centeredSelf, abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem sq_memLp (D : Trial) (q : Level) :
    MemLp (fun ω : Path.Point D => (centeredSelf D q ω)^2) ⊤ (Path.law D) := by
  have hmeas : Measurable (fun z => centeredSelf D q z) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub_const
      (expectedSelfOverlap D q)
  have hm2 : NullMeasurable (fun z => (centeredSelf D q z)^2) (physicalLaw D) :=
    (hmeas.pow_const 2).nullMeasurable
  refine MemLp.of_bound (C := 1) (Measurable.aestronglyMeasurable hm2) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_pow]
  have := abs_centeredSelf_le_one D q ω
  nlinarith [abs_nonneg (centeredSelf D q ω)]

private theorem noise_memLp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    MemLp (fun ω : Path.Point D =>
      Energy.V D q ω + 2*Path.covarianceForm D q (Path.x D q ω) ω) ⊤ (Path.law D) :=
  (Energy.V_memLp_top D hN hρ q).add ((Energy.covarianceForm_mean_memLp_top D hN hρ q).const_mul 2)

private theorem prin_tendsto (D : Trial) {j : ℕ} {vn : ℕ → Fin j → Level} {v : Fin j → Level}
    (hv : Tendsto vn atTop (𝓝 v)) (p : Level) (G : JointTest j D.N) :
    Tendsto (fun n => prin D (vn n, p) G) atTop (𝓝 (prin D (v, p) G)) :=
  (int_tendsto D hv (fun _ => p) p G _ (sq_memLp D p)).const_mul _

private theorem nois_tendsto (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {j : ℕ}
    {vn : ℕ → Fin j → Level} {v : Fin j → Level}
    (hv : Tendsto vn atTop (𝓝 v)) (p : Level) (G : JointTest j D.N) :
    Tendsto (fun n => nois D (vn n, p) G) atTop (𝓝 (nois D (v, p) G)) :=
  int_tendsto D hv (fun _ => p) p (fun z => |G z|) _ (noise_memLp D hN hρ p)

private theorem strict_of_approx (D : Trial) {j : ℕ} {x : JointTimes j}
    (hx : x ∈ jointDomain D j (· ≤ ·)) (hlt : ∀ i, x.1 i < x.2)
    {xs : ℕ → JointTimes j} (hxs : ∀ k, xs k ∈ jointDomain D j (· < ·))
    (hlim : Tendsto xs atTop (𝓝 x)) :
    ∀ᶠ k in atTop, ((xs k).1, x.2) ∈ jointDomain D j (· < ·) := by
  have h1 : Tendsto (fun k => (xs k).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hlim
  have hev : ∀ i, ∀ᶠ k in atTop, (xs k).1 i < x.2 := by
    intro i
    have hi : Tendsto (fun k => ((xs k).1 i : ℝ)) atTop (𝓝 (x.1 i : ℝ)) :=
      (continuous_subtype_val.tendsto _).comp (((continuous_apply i).tendsto _).comp h1)
    filter_upwards [hi.eventually_lt_const (show (x.1 i : ℝ) < x.2 from hlt i)] with k hk
    exact hk
  filter_upwards [eventually_all.mpr hev] with k hk
  obtain ⟨hp, hm⟩ := hxs k
  obtain ⟨_, hm'⟩ := hx
  rw [List.pairwise_append] at hp
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.1, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hk i
  · intro p hp'
    rw [List.mem_append] at hp'
    rcases hp' with hp' | hp'
    · exact hm p (List.mem_append_left _ hp')
    · exact hm' p (List.mem_append_right _ hp')

private theorem weak_bound (D : Trial) (m : ℕ) (hm : 0 < m) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D) (hN2 : 2 ≤ D.N) (T : ShortTieCharts D) (hT : ShortTieReady D m hm ht hc T)
    (n : ℕ) (c : ℝ) (G : JointTest (n+1) D.N)
    (hstrict : ∀ y ∈ jointDomain D (n+1) (· < ·),
      |jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc) shortTiePool 4 y G 5 - prin D y G| ≤
        c * nois D y G)
    (x : JointTimes (n+1)) (hx : x ∈ jointDomain D (n+1) (· ≤ ·)) (hlt : ∀ i, x.1 i < x.2) :
    |T.terms (n+1) (x, G) 5 - prin D x G| ≤ c * nois D x G := by
  obtain ⟨hVU, hcont, -, -, -, hU, -⟩ := hT n
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.mp (hVU hx)
  have hev := strict_of_approx D hx hlt hxs hlim
  have h1 : Tendsto (fun k => (xs k).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hlim
  have hy : Tendsto (fun k => (((xs k).1, x.2) : JointTimes (n+1))) atTop (𝓝 x) := by
    have := h1.prodMk_nhds (tendsto_const_nhds (x := x.2))
    simpa using this
  have hterm : Tendsto (fun k => T.terms (n+1) (((xs k).1, x.2), G) 5) atTop
      (𝓝 (T.terms (n+1) (x, G) 5)) := by
    have hw : Tendsto (fun k => ((((xs k).1, x.2) : JointTimes (n+1)), G)) atTop
        (𝓝[jointDomain D (n+1) (· ≤ ·) ×ˢ univ] (x, G)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds tendsto_const_nhds, ?_⟩
      filter_upwards [hev] with k hk
      exact ⟨⟨hk.1.imp fun h => le_of_lt h, hk.2⟩, mem_univ _⟩
    have := (hcont (x, G) ⟨hx, mem_univ _⟩).tendsto.comp hw
    exact ((continuous_apply 5).tendsto _).comp this
  have hl := (hterm.sub (prin_tendsto D h1 x.2 G)).abs
  have hr := (nois_tendsto D hN2 ht.1 h1 x.2 G).const_mul c
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hev] with k hk
  have he := (hU _ hk G).1
  rw [he]
  exact hstrict _ hk

private theorem dom_eq (D : Trial) (j : ℕ) :
    jointDomain D j (· ≤ ·) =
      {x : JointTimes j | (∀ i k : Fin j, i < k → x.1 i ≤ x.1 k) ∧ (∀ i, x.1 i ≤ x.2) ∧
        (∀ i, x.1 i ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧ x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D} := by
  ext x
  simp only [jointDomain, Set.mem_ofPred_eq, List.pairwise_append, List.pairwise_ofFn,
    List.pairwise_singleton, List.mem_ofFn, List.mem_singleton, List.mem_append, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i => h2 _ ⟨i, rfl⟩ _ rfl, fun i => h3 _ (Or.inl ⟨i, rfl⟩), h3 _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · rintro a ⟨i, rfl⟩ b rfl
      exact h2 i
    · rintro p (⟨i, rfl⟩ | rfl)
      · exact h3 i
      · exact h4

private theorem dom_meas (D : Trial) (j : ℕ) : MeasurableSet (jointDomain D j (· ≤ ·)) := by
  have hS : MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
    measurableSet_Ioo.inter (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
  rw [dom_eq]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_fst)
  · refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
  · refine MeasurableSet.iInter fun i => ?_
    exact ((measurable_pi_apply i).comp measurable_fst) hS
  · exact measurable_snd hS

private theorem terms_meas {Z : Type} [MeasurableSpace Z] (χ : Measure Z) (D : Trial)
    (T : ShortTieCharts D) (j : ℕ)
    (hcont : ContinuousOn (T.terms j) (jointDomain D j (· ≤ ·) ×ˢ univ))
    (Φ : Z → JointTimes j × JointTest j D.N) (hΦ : AEMeasurable Φ χ)
    (hin : ∀ᵐ z ∂χ, (Φ z).1 ∈ jointDomain D j (· ≤ ·)) :
    AEStronglyMeasurable (fun z => T.terms j (Φ z) 5) χ := by
  have hS : MeasurableSet (jointDomain D j (· ≤ ·) ×ˢ (univ : Set (JointTest j D.N))) :=
    (dom_meas D j).prod MeasurableSet.univ
  have hg : AEStronglyMeasurable (fun y => T.terms j y 5)
      ((χ.map Φ).restrict (jointDomain D j (· ≤ ·) ×ˢ univ)) :=
    (((continuous_apply 5).comp_continuousOn hcont)).aestronglyMeasurable hS
  have hr : (χ.map Φ).restrict (jointDomain D j (· ≤ ·) ×ˢ univ) = χ.map Φ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    refine (ae_map_iff hΦ hS).mpr ?_
    filter_upwards [hin] with z hz
    exact ⟨hz, mem_univ _⟩
  rw [hr] at hg
  exact hg.comp_aemeasurable hΦ

private theorem exponent_le {C k L s : ℕ} (hk : 9*C ≤ k) (hs : s ≤ 2) :
    C*(L+s+1)^2 ≤ k*(L+1)^2 := by
  have h1 : L+s+1 ≤ 3*(L+1) := by omega
  calc C*(L+s+1)^2 ≤ C*(3*(L+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = 9*C*(L+1)^2 := by ring
    _ ≤ k*(L+1)^2 := Nat.mul_le_mul_right _ hk

end

public theorem ShortSecondLimit : SKSharp.ShortSecondLimitStatement := by
  intro inputs Z _ s a
  obtain ⟨C, hC⟩ := inputs.err.2.2.2.1 s.β s.beta
  filter_upwards [eventually_ge_atTop (9*C)] with k hk
  refine Eventually.of_forall fun n x _ u _ f w _ hloc => ?_
  obtain ⟨hMarks, hStage, hHist, hmeas, -, -⟩ := hloc
  have hN2 : 2 ≤ x.D.N := by have := f.size; have := f.hm; omega
  have hβ : x.D.β = s.β := x.time.2.1
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have key : ∀ j : ℕ, 0 < j → ∀ (y : JointTimes j) (G : JointTest j x.D.N),
      shortTieIgnores x.D G → y ∈ jointDomain x.D j (· ≤ ·) → (∀ i, y.1 i < y.2) →
      |f.T.terms j (y, G) 5 - prin x.D y G| ≤ (2:ℝ)^(C*(j+1)^2) * nois x.D y G := by
    intro j hj y G hG hy hlt
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    refine weak_bound x.D f.m f.hm f.ht f.hc hN2 f.T f.ready n' _ G ?_ y hy hlt
    intro y' hy'
    have h := hC x.D f.m f.hm f.size hβ f.ht f.hc hmass (n'+1) trivial shortTiePool
      (by decide) y' hy' G hG
    dsimp only at h
    rw [mul_one] at h
    exact h
  have hcont : ∀ j : ℕ, 0 < j →
      ContinuousOn (f.T.terms j) (jointDomain x.D j (· ≤ ·) ×ˢ univ) := by
    intro j hj
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (f.ready n').2.1
  have hs : u.seed ≤ 2 := by
    unfold ShortRun.seed
    split <;> omega
  have hj : 0 < u.len w := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  intro b
  refine ⟨?_, ?_⟩
  · have hΦ : AEMeasurable (fun z => (u.upper w b z, u.centered f w z)) u.χ := by
      refine AEMeasurable.prodMk ?_ ?_
      · exact (Measurable.prodMk (Measurable.of_eval hMarks.2.2.1)
          (hStage.1 b).1).aemeasurable
      · exact AEMeasurable.of_eval fun y => (hmeas y).aemeasurable
    have hin : ∀ᵐ z ∂u.χ, (u.upper w b z) ∈ jointDomain x.D (u.len w) (· ≤ ·) := by
      filter_upwards [hStage.2.2] with z hz
      obtain ⟨-, -, -, -, -, -, -, hdom⟩ := hz
      exact hdom b
    exact terms_meas u.χ x.D f.T _ (hcont _ hj) _ hΦ hin
  · filter_upwards [hMarks.2.2.2.2, hStage.2.2, hHist] with z hzM hzS hzH
    obtain ⟨-, hbase, hpv, -, -, -, -, hdom⟩ := hzS
    obtain ⟨-, -, hle⟩ := hzM
    have hlt : ∀ i, (u.upper w b z).1 i < (u.upper w b z).2 := by
      intro i
      have h1 : u.past w z i < u.p w.length false z := lt_of_le_of_lt (hle i) hbase
      cases b
      · exact h1
      · exact h1.trans hpv
    have hb := key _ hj (u.upper w b z) (u.centered f w z) (hzH.2 b).1 (hdom b) hlt
    have hpos : (0:ℝ) < 2^(C*(u.len w+1)^2) := by positivity
    have hnn : 0 ≤ nois x.D (u.upper w b z) (u.centered f w z) := by
      refine le_of_not_gt fun hneg => ?_
      have := (abs_nonneg _).trans hb
      nlinarith
    have hc : (2:ℝ)^(C*(u.len w+1)^2) ≤ Sides.price w.length k := by
      unfold Sides.price
      exact pow_le_pow_right₀ (by norm_num) (exponent_le hk hs)
    exact hb.trans (mul_le_mul_of_nonneg_right hc hnn)

end SKSharp.Short.Proofs
