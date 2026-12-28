module
public import SKUpper.Assemblies.II.RestartJointEndpointMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1200000

def restartJointCovariance {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (z : S × (Level × VectorState n)) : ℝ :=
  let K := cavityVectorEndpointSpinKernel μ β t ht z.2.1 z.2.2
  (∫ σ, v σ * w z.1 σ ∂K) - (∫ σ, v σ ∂K) * (∫ σ, w z.1 σ ∂K)

theorem restartJointCovariance_measurable {n : ℕ} {S : Type} [MeasurableSpace S]
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hw : ∀ σ, Measurable (fun z => w z σ))
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1) :
    Measurable (restartJointCovariance μ β t ht v w) := by
  have hprod (z : S) (σ : Configuration n) : ‖v σ * w z σ‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hv σ) (norm_nonneg _) (hwB z σ)
  have hm₁ := measurable_cavityVectorEndpointSpinMean_of_param μ β t ht
    (fun z σ => v σ * w z σ) (fun σ => (hw σ).const_mul _) 1 hprod
  have hm₂ := (measurable_cavityVectorEndpointSpinMean_joint μ β t ht v).comp
    (measurable_snd : Measurable (Prod.snd : S × (Level × VectorState n) → _))
  have hm₃ := measurable_cavityVectorEndpointSpinMean_of_param μ β t ht w hw 1 hwB
  exact hm₁.sub (hm₂.mul hm₃)

theorem restartJointCovariance_bound {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1)
    (z : S × (Level × VectorState n)) :
    ‖restartJointCovariance μ β t ht v w z‖ ≤ 2 := by
  let K := cavityVectorEndpointSpinKernel μ β t ht z.2.1 z.2.2
  have hIn (f : Configuration n → ℝ) (hf : ∀ σ, ‖f σ‖ ≤ 1) : ‖∫ σ, f σ ∂K‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K) (.of_forall hf)
  have hProd (σ : Configuration n) : ‖v σ * w z.1 σ‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (hv σ) (norm_nonneg _) (hwB z.1 σ)
  have ha := hIn _ hProd
  have hv' := hIn _ hv
  have hw' := hIn _ (hwB z.1)
  change ‖(∫ σ, v σ * w z.1 σ ∂K) - (∫ σ, v σ ∂K) * ∫ σ, w z.1 σ ∂K‖ ≤ 2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hm := mul_le_one₀ hv' (norm_nonneg _) hw'
  linarith

def restartJointFreshCovariance {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (z : Level × (S × (Level × VectorState n))) : ℝ :=
  let a := z.2.2.1
  let x := z.2.2.2
  ∫ V, restartJointCovariance μ β t ht v w (z.2.1, (z.1,
    (x.1, jointRestartNoiseState (vectorMeasureDriftData μ β t ht) (Real.sqrt ((1-t)*β^2))
      a (x,V) ((z.1 : ℝ) - (a : ℝ))))) ∂vectorWienerMeasure n

theorem restartJointFreshCovariance_measurable {n : ℕ} {S : Type} [MeasurableSpace S]
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hw : ∀ σ, Measurable (fun z => w z σ))
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1) :
    Measurable (restartJointFreshCovariance μ β t ht v w) := by
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let c := Real.sqrt ((1-t)*β^2)
  let Z := Level × (S × (Level × VectorState n))
  let Ω := Z × VectorWienerPath n
  let param (u : Ω) : ℝ × (Level × VectorNoiseInitialData n) :=
    (((u.1.1 : ℝ) - (u.1.2.2.1 : ℝ)), (u.1.2.2.1, (u.1.2.2.2, u.2)))
  let Y₀ (u : ℝ × (Level × VectorNoiseInitialData n)) :=
    jointRestartNoiseState d c u.2.1 u.2.2 u.1
  let Y := Y₀ ∘ param
  have hq : Measurable (fun u : Ω => u.1.2.2.1) := measurable_fst.snd.snd.fst
  have hr : Measurable (fun u : Ω => u.1.1) := measurable_fst.fst
  have hξ : Measurable (fun u : Ω => u.1.2.2.2) := measurable_fst.snd.snd.snd
  have hV : Measurable (fun u : Ω => u.2) := measurable_snd
  have hparam : Measurable param :=
    ((continuous_subtype_val.measurable.comp hr).sub (continuous_subtype_val.measurable.comp hq)).prodMk
      (hq.prodMk (hξ.prodMk hV))
  have hY₀ : Measurable Y₀ := measurable_jointRestartNoiseState d c
  have hY : Measurable Y := by
    intro A hA
    exact hparam (hY₀ hA)
  let G (u : Ω) : S × (Level × VectorState n) := (u.1.2.1, (u.1.1,(u.1.2.2.2.1, Y u)))
  have hG : Measurable G :=
    measurable_fst.snd.fst.prodMk (hr.prodMk (hξ.fst.prodMk hY))
  let H := restartJointCovariance μ β t ht v w ∘ G
  have hm : Measurable H := by
    intro A hA
    exact hG (restartJointCovariance_measurable μ β t ht v w hw hv hwB hA)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem restartJointFreshCovariance_eq_restart {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (z : S) {q r : Level} (hqr : q ≤ r) (x : VectorState n) :
    restartJointFreshCovariance μ β t ht v w (r, (z, (q,x))) =
      ∫ W, restartJointCovariance μ β t ht v w (z, (r,
        (x.1, vectorRestartState μ β t ht q x.1 x.2 ((r : ℝ) - (q : ℝ)).toNNReal W)))
          ∂vectorDisorderBrownianMeasure n := by
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let c := Real.sqrt ((1-t)*β^2)
  let f (y : Field n) := restartJointCovariance μ β t ht v w (z, (r, (x.1,y)))
  have hm (g : Configuration n → ℝ) :
      Measurable (fun y : Field n => ∫ σ, g σ ∂cavityVectorEndpointSpinKernel μ β t ht r (x.1,y)) :=
    ((measurable_of_finite g).stronglyMeasurable.integral_kernel.measurable).comp
      (measurable_const.prodMk measurable_id)
  have hf : Measurable f := (hm (fun σ => v σ * w z σ)).sub ((hm v).mul (hm (w z)))
  let U := ((r : ℝ) - (q : ℝ)).toNNReal
  have hU : (U : ℝ) = (r : ℝ) - (q : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hqr)
  have hUr : U ≤ vectorRestartHorizon q := Real.toNNReal_le_toNNReal (sub_le_sub_right r.property.2 _)
  change (∫ V, f (jointRestartNoiseState d c q (x,V) ((r : ℝ) - (q : ℝ)))
    ∂vectorWienerMeasure n) = _
  rw [← hU, Real.toNNReal_coe]
  refine (integral_congr_ae (.of_forall fun V => ?_)).trans
    (integral_vectorNoiseRestartStatePath_eq_fresh d c q x.1 x.2 U hUr f hf)
  exact congrArg f (jointRestartNoiseState_eq d c q (x,V) U ⟨U.coe_nonneg, hUr⟩)

theorem restartJointFreshCovariance_bound {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1)
    (z : Level × (S × (Level × VectorState n))) :
    ‖restartJointFreshCovariance μ β t ht v w z‖ ≤ 2 := by
  unfold restartJointFreshCovariance
  dsimp only
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := vectorWienerMeasure n)
      (.of_forall fun _ => restartJointCovariance_bound μ β t ht v w hv hwB _)

def restartJointMixedScore {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (ν : Measure Level)
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (z : S × (Level × VectorState n)) : ℝ :=
  Real.sqrt ((1-t)*β^2) * (Paper.parisiCDF μ z.2.1 * restartJointCovariance μ β t ht v w z +
    ∫ r in Ioi z.2.1, restartJointFreshCovariance μ β t ht v w (r,z) ∂ν)

theorem restartJointMixedScore_measurable {n : ℕ} {S : Type} [MeasurableSpace S]
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (ν : Measure Level) [SFinite ν]
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hw : ∀ σ, Measurable (fun z => w z σ))
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1) :
    Measurable (restartJointMixedScore μ β t ht ν v w) := by
  let Z := S × (Level × VectorState n)
  let f (x : Z × Level) := if x.1.2.1 < x.2 then
    restartJointFreshCovariance μ β t ht v w (x.2,x.1) else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_lt measurable_fst.snd.fst measurable_snd)
    ((restartJointFreshCovariance_measurable μ β t ht v w hw hv hwB).comp measurable_swap)
    measurable_const
  have he (z : Z) : (∫ r in Ioi z.2.1, restartJointFreshCovariance μ β t ht v w (r,z) ∂ν) =
        ∫ r, f (z,r) ∂ν := by
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  unfold restartJointMixedScore
  simp_rw [he]
  exact measurable_const.mul
    ((((Paper.parisiCDF_monotone μ).measurable.comp (measurable_subtype_coe.comp measurable_snd.fst)).mul
      (restartJointCovariance_measurable μ β t ht v w hw hv hwB)).add
        hf.stronglyMeasurable.integral_prod_right'.measurable)

theorem restartJointMixedScore_bound {n : ℕ} {S : Type}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (ν : Measure Level) [IsFiniteMeasure ν]
    (v : Configuration n → ℝ) (w : S → Configuration n → ℝ)
    (hv : ∀ σ, ‖v σ‖ ≤ 1) (hwB : ∀ z σ, ‖w z σ‖ ≤ 1)
    (z : S × (Level × VectorState n)) :
    ‖restartJointMixedScore μ β t ht ν v w z‖ ≤
      Real.sqrt ((1-t)*β^2) * (2 + 2 * ν.real univ) := by
  have htail : ‖∫ r in Ioi z.2.1, restartJointFreshCovariance μ β t ht v w (r,z) ∂ν‖ ≤
      2 * ν.real univ := by
    have h := norm_integral_le_of_norm_le_const (μ := ν.restrict (Ioi z.2.1))
      (.of_forall fun r => restartJointFreshCovariance_bound μ β t ht v w hv hwB (r,z))
    rw [measureReal_restrict_apply_univ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by norm_num))
  have hnow : ‖Paper.parisiCDF μ z.2.1 * restartJointCovariance μ β t ht v w z‖ ≤ 2 := by
    rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using restartJointCovariance_bound μ β t ht v w hv hwB z)
  unfold restartJointMixedScore
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hnow htail)) (Real.sqrt_nonneg _)

end SKUpper
