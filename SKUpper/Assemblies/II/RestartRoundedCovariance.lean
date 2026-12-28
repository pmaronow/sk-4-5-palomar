module
public import SKUpper.Assemblies.II.RestartTestedCovarianceConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup Set
open scoped NNReal ENNReal BigOperators

namespace SKUpper

theorem normalizedSpinEventCovariance_eq_positiveSpinProbabilities {n : ℕ}
    (K : Measure (Configuration n)) [IsProbabilityMeasure K]
    (selected : Configuration n → Bool) (i : Fin n) :
    let S (σ : Configuration n) := Paper.spinSign (σ i) / Real.sqrt n
    let U (σ : Configuration n) : ℝ := if selected σ then 1 else 0
    let V (σ : Configuration n) : ℝ := if σ i then 1 else 0
    let W (σ : Configuration n) : ℝ := if selected σ && σ i then 1 else 0
    (∫ σ, S σ * U σ ∂K) - (∫ σ, S σ ∂K) * (∫ σ, U σ ∂K) =
      (2 / Real.sqrt n) * ((∫ σ, W σ ∂K) - (∫ σ, U σ ∂K) * (∫ σ, V σ ∂K)) := by
  intro S U V W
  let c := (Real.sqrt n)⁻¹
  have hS : S = fun σ => (2*c) * V σ - c := by
    funext σ
    cases h : σ i
    · simp [S, V, c, Paper.spinSign, h, div_eq_mul_inv]
    · simp [S, V, c, Paper.spinSign, h, div_eq_mul_inv]
      ring
  have hSU : (fun σ => S σ * U σ) = fun σ => (2*c) * W σ - c * U σ := by
    funext σ
    rw [hS]
    cases h : σ i <;> cases he : selected σ <;> simp [U, V, W, h, he]
  have hMean : (∫ σ, S σ ∂K) = (2*c) * (∫ σ, V σ ∂K) - c := by
    rw [hS, integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hCross : (∫ σ, S σ * U σ ∂K) =
      (2*c) * (∫ σ, W σ ∂K) - c * (∫ σ, U σ ∂K) := by
    rw [hSU, integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul]
  rw [hMean, hCross, div_eq_mul_inv]
  change (2*c) * (∫ σ, W σ ∂K) - c * (∫ σ, U σ ∂K) -
      ((2*c) * (∫ σ, V σ ∂K) - c) * (∫ σ, U σ ∂K) =
    (2*c) * ((∫ σ, W σ ∂K) - (∫ σ, U σ ∂K) * (∫ σ, V σ ∂K))
  ring

def pinRestartSpinCoordinateCovariance (G : Trial) (g : Couplings G.N × ℝ)
    (q : Level) (y : Field G.N) (selected : Configuration G.N → Bool) (i : Fin G.N) : ℝ :=
  let K := pinRestartSpin G g q y
  let S (σ : Configuration G.N) := Paper.spinSign (σ i) / Real.sqrt G.N
  let U (σ : Configuration G.N) : ℝ := if selected σ then 1 else 0
  (∫ σ, S σ * U σ ∂K) - (∫ σ, S σ ∂K) * (∫ σ, U σ ∂K)

theorem integral_pinRestartSpin_eq_restartedEventProbability_atProfile
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (μ : Profile D.s) (a q : Level) (E : Ω → Configuration D.N → Bool) (ω : Ω) :
    let G := atProfile D μ
    let g := (X.sample ω).1.1
    let x : Field D.N := WithLp.toLp 2 (elapsedField D a (X.sample ω))
    let y := pinRestartField G g a q x (X.sample ω).1.2
    (∫ σ, (if E ω σ then (1 : ℝ) else 0) ∂pinRestartSpin G g q y) =
      X.restartedEventProbability G rfl a q E ω := by
  intro G g x y
  let K := cavityVectorEndpointSpinKernel G.profile.val G.β (oldTime G) (oldTimeBound G) q (g,y)
  change (∫ σ, (if E ω σ then (1 : ℝ) else 0) ∂K) =
    ∑ σ : Configuration D.N, if E ω σ then K.real {σ} else 0
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : E ω σ <;> simp [h]

theorem pinRestartSpinCoordinateCovariance_eq_restartedEventProbability_atProfile
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (μ : Profile D.s) (a q : Level) (E : Ω → Configuration D.N → Bool) (i : Fin D.N) (ω : Ω) :
    let G := atProfile D μ
    let g := (X.sample ω).1.1
    let x : Field D.N := WithLp.toLp 2 (elapsedField D a (X.sample ω))
    let y := pinRestartField G g a q x (X.sample ω).1.2
    pinRestartSpinCoordinateCovariance G g q y (E ω) i =
      (2 / Real.sqrt D.N) *
        (X.restartedEventProbability G rfl a q (restartSelectedPositiveSpin E i) ω -
          X.restartedEventProbability G rfl a q E ω *
            X.restartedEventProbability G rfl a q (restartPositiveSpin i) ω) := by
  intro G g x y
  let K := cavityVectorEndpointSpinKernel G.profile.val G.β (oldTime G) (oldTimeBound G) q (g,y)
  have h := normalizedSpinEventCovariance_eq_positiveSpinProbabilities K (E ω) i
  change pinRestartSpinCoordinateCovariance G g q y (E ω) i =
    (2 / Real.sqrt D.N) * _
  rw [← integral_pinRestartSpin_eq_restartedEventProbability_atProfile X μ a q (restartSelectedPositiveSpin E i) ω,
    ← integral_pinRestartSpin_eq_restartedEventProbability_atProfile X μ a q E ω,
    ← integral_pinRestartSpin_eq_restartedEventProbability_atProfile X μ a q (restartPositiveSpin i) ω]
  exact h

theorem pinRestartSpinCoordinateCovariance_eq_roundedEventProbability
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (a q : Level) (E : Ω → Configuration D.N → Bool) (i : Fin D.N) (ω : Ω) :
    let G := pinRoundedTrial D M j
    let g := (X.sample ω).1.1
    let x : Field D.N := WithLp.toLp 2 (elapsedField D a (X.sample ω))
    let y := pinRestartField G g a q x (X.sample ω).1.2
    pinRestartSpinCoordinateCovariance G g q y (E ω) i =
      (2 / Real.sqrt D.N) *
        (X.restartedEventProbability G rfl a q (restartSelectedPositiveSpin E i) ω -
          X.restartedEventProbability G rfl a q E ω *
            X.restartedEventProbability G rfl a q (restartPositiveSpin i) ω) :=
  pinRestartSpinCoordinateCovariance_eq_restartedEventProbability_atProfile
    X (pinRoundedTrial D M j).profile a q E i ω

end SKUpper
