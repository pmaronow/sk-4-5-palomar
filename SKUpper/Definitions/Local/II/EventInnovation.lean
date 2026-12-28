module
public import SKUpper.Definitions.Local.II.Elapsed
public import SKUpper.Definitions.Local.II.PinMarkedLimit
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Martingale.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped NNReal ENNReal BigOperators Topology Classical
namespace SKUpper

def ElapsedExperiment.Event {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (E : Ω → Configuration D.N → Bool) : Prop :=
  ∀ σ, Measurable[X.entry] (fun ω => E ω σ)

def ElapsedExperiment.eventIndicator {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (E : Ω → Configuration D.N → Bool) : Ω → ℝ :=
  fun ω => if E ω (X.sample ω).2 then 1 else 0

def ElapsedExperiment.spinCoordinate {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (i : Fin D.N) : Ω → ℝ :=
  fun ω => Paper.spinSign ((X.sample ω).2 i) / Real.sqrt D.N

def ElapsedExperiment.eventCovariance {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (E : Ω → Configuration D.N → Bool)
    (i : Fin D.N) : Ω → ℝ :=
  fun ω =>
    X.project a q (fun u => X.eventIndicator E u * X.spinCoordinate i u) ω -
      X.project a q (X.eventIndicator E) ω * X.project a q (X.spinCoordinate i) ω

def ElapsedExperiment.innovation {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (ω : Ω) : Field D.N :=
  disorderVectorBrownian ((max a q : Level) : ℝ).toNNReal (X.sample ω).1 -
    disorderVectorBrownian (a : ℝ).toNNReal (X.sample ω).1

def elapsedMeasure (a b : Level) : Measure Level :=
  (volume.restrict (Icc (a : ℝ) (b : ℝ))).map (projIcc 0 1 zero_le_one)

def ElapsedExperiment.HasEventInnovation {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (E : Ω → Configuration D.N → Bool)
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N) : Prop :=
  (∀ q : Level, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator E)) ∧
  (∀ᵐ ω ∂(X.law : Measure Ω), Continuous (fun q => p q ω)) ∧
  ∃ F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))),
    let μ := (X.law : Measure Ω).completion
    let W := X.innovation a
    (∀ q : Level, F q = X.past a (max a q)) ∧
    StronglyAdapted F W ∧
    (∀ q r : Level, a ≤ q → q ≤ r →
      HasLaw (fun ω => W r ω - W q ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal)) μ ∧
      Indep (MeasurableSpace.comap (fun ω => W r ω - W q ω) inferInstance) (F q) μ) ∧
    IsStronglyPredictable F ζ ∧
    MemLp (α := Level × NullMeasurableSpace Ω (X.law : Measure Ω))
      (Function.uncurry ζ) 2 ((elapsedMeasure a 1).prod μ) ∧
    Martingale p F μ ∧
    Martingale (fun q ω => (p q ω)^2 -
      ∫ r in (a : ℝ)..(max a q : Level),
        ‖ζ (projIcc 0 1 zero_le_one r) ω‖^2) F μ ∧
    ∀ i : Fin D.N,
      Martingale (fun q ω => p q ω * W q ω i -
        ∫ r in (a : ℝ)..(max a q : Level),
          ζ (projIcc 0 1 zero_le_one r) ω i) F μ

def ElapsedExperiment.HasStrictFutureScore {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (E : Ω → Configuration D.N → Bool)
    (p : Level → Ω → ℝ) (ζ : Level → Ω → Field D.N) : Prop :=
  ∃ (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N),
    Measurable C ∧ Measurable J ∧
    (∀ z : Level, a ≤ z → ∀ i : Fin D.N,
      (fun ω => C (z,ω) i) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a z E i) ∧
    (∀ z r : Level, a ≤ z → z < r → ∀ i : Fin D.N,
      (fun ω => J (z,r,ω) i) =ᵐ[(X.law : Measure Ω)]
        X.project a z (X.eventCovariance a r E i)) ∧
    (∀ᵐ u ∂(elapsedMeasure a b).prod (X.law : Measure Ω),
      (∀ i : Fin D.N,
        ζ u.1 u.2 i = Real.sqrt (clockMass D.N D.β D.ρ) *
          (cdf D u.1 * C (u.1,u.2) i +
            ∫ r in Ioi u.1, J (u.1,r,u.2) i ∂freeMeasure D)) ∧
      ‖ζ u.1 u.2‖ ≤ 2 * Real.sqrt (clockMass D.N D.β D.ρ) * p u.1 u.2)

def ElapsedExperiment.restartedEventProbability {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (G : Trial) (hN : G.N = D.N)
    (a q : Level) (E : Ω → Configuration D.N → Bool) (ω : Ω) : ℝ := by
  let old : Couplings G.N × ℝ := hN.symm ▸ (X.sample ω).1.1
  let brownian : VectorBrownianSample G.N := hN.symm ▸ (X.sample ω).1.2
  let x : Field G.N := hN.symm ▸ WithLp.toLp 2 (elapsedField D a (X.sample ω))
  let w := pinRestartField G old a q x brownian
  exact ∑ σ : Configuration G.N,
    if E ω (hN ▸ σ) then (pinRestartSpin G old q w).real {σ} else 0

end SKUpper
