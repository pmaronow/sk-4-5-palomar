module
public import SKUpper.Assemblies.II.RestartJointNativeState
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open scoped ENNReal NNReal BigOperators Topology

namespace SKUpper

set_option maxHeartbeats 900000

theorem measurable_cavityVectorEndpointSpinMean_joint {n : ℕ}
    (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (f : Configuration n → ℝ) :
    Measurable (fun u : Level × VectorState n =>
      ∫ σ, f σ ∂cavityVectorEndpointSpinKernel μ β t ht u.1 u.2) := by
  let d := vectorMeasureDriftData (n := n) μ β t ht
  let c := Real.sqrt ((1-t)*β^2)
  let Z := (Level × VectorState n) × VectorWienerPath n
  let F (u : Z) : ℝ × (Level × VectorNoiseInitialData n) :=
    (1 - (u.1.1 : ℝ), (u.1.1, (u.1.2, u.2)))
  let G₀ (u : ℝ × (Level × VectorNoiseInitialData n)) : Field n :=
    jointRestartNoiseState d c u.2.1 u.2.2 u.1
  let G := G₀ ∘ F
  let H (u : Z) :=
    terminalMean (vectorTerminalExponent n β t u.1.2.1 (G u)) f
  have hq : Measurable (fun u : Z => u.1.1) := measurable_fst.fst
  have hqR : Measurable (fun u : Z => (u.1.1 : ℝ)) := continuous_subtype_val.measurable.comp hq
  have hξ : Measurable (fun u : Z => u.1.2) := measurable_fst.snd
  have hV : Measurable (fun u : Z => u.2) := measurable_snd
  have hArg : Measurable F :=
    (measurable_const.sub hqR).prodMk (hq.prodMk (hξ.prodMk hV))
  have hG₀ : Measurable G₀ := measurable_jointRestartNoiseState d c
  have hG : Measurable G := by
    intro A hA
    exact hArg (hG₀ hA)
  let HArg (u : Z) : VectorState n := (u.1.2.1, G u)
  have hHArg : Measurable HArg := measurable_fst.snd.fst.prodMk hG
  have hH : Measurable H := by
    intro A hA
    exact hHArg ((continuous_vectorTerminalMean_joint β t f).measurable hA)
  have hJ (u : Level × VectorState n) :
      (∫ σ, f σ ∂cavityVectorEndpointSpinKernel μ β t ht u.1 u.2) =
      ∫ w, H (u,w) ∂vectorWienerMeasure n := by
    rw [cavityVectorEndpointSpinKernel_mean]
    apply integral_congr_ae
    refine .of_forall fun w => ?_
    have hh : ((vectorRestartHorizon u.1 : ℝ≥0) : ℝ) = 1 - (u.1 : ℝ) :=
      Real.coe_toNNReal _ (sub_nonneg.mpr u.1.property.2)
    have hmem : 1 - (u.1 : ℝ) ∈ Icc (0 : ℝ) (vectorRestartHorizon u.1 : ℝ) :=
      ⟨sub_nonneg.mpr u.1.property.2, hh.ge⟩
    dsimp only [H, G, G₀, F, Function.comp_def, d, c]
    rw [jointRestartNoiseState_eq _ _ _ _ _ hmem]
  rw [funext hJ]
  exact hH.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_cavityVectorEndpointSpinMean_of_param {n : ℕ} {S : Type}
    [MeasurableSpace S] (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (f : S → Configuration n → ℝ) (hf : ∀ σ, Measurable (fun z => f z σ))
    (B : ℝ) (hB : ∀ z σ, ‖f z σ‖ ≤ B) :
    Measurable (fun z : S × (Level × VectorState n) =>
      ∫ σ, f z.1 σ ∂cavityVectorEndpointSpinKernel μ β t ht z.2.1 z.2.2) := by
  let K (u : Level × VectorState n) := cavityVectorEndpointSpinKernel μ β t ht u.1 u.2
  have he (z : S × (Level × VectorState n)) :
      (∫ σ, f z.1 σ ∂K z.2) = ∑ σ : Configuration n, f z.1 σ * (K z.2).real {σ} := by
    have hi : Integrable (f z.1) (K z.2) :=
      (integrable_const B).mono' (measurable_of_finite _).aestronglyMeasurable (.of_forall (hB z.1))
    rw [integral_fintype hi]
    simp only [smul_eq_mul, mul_comm]
  change Measurable (fun z : S × (Level × VectorState n) => ∫ σ, f z.1 σ ∂K z.2)
  rw [funext he]
  apply Finset.measurable_sum
  intro σ _
  have hk : Measurable (fun u : Level × VectorState n => (K u).real {σ}) := by
    have h := measurable_cavityVectorEndpointSpinMean_joint μ β t ht
      (({σ} : Set (Configuration n)).indicator (fun _ => (1 : ℝ)))
    convert h using 1
    funext u
    change (K u).real {σ} = _
    rw [integral_indicator (measurableSet_singleton σ)]
    simp [K, Measure.real]
  exact ((hf σ).comp measurable_fst).mul (hk.comp measurable_snd)

end SKUpper
