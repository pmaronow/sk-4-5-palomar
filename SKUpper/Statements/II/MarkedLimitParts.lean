module
public import SKUpper.Definitions.Local.II.PinMarkedLimit
public import SKUpper.Definitions.Local.II.FiniteContinuation

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal BigOperators Topology
namespace SKUpper

def MarkedLimitMovingMarkedGridStatement : Prop :=
  (∀ fixed : Set Level, fixed.Finite → ∃ M : RetainedMesh fixed, NestedRightRounding M) ∧
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
  let Dn := pinRoundedTrial D M
  (∀ n, freeMeasure (Dn n) = (freeMeasure D).map (M.round n)) ∧
  (∀ n q, cdf (Dn n) (M.round n q) = cdf D (M.round n q)) ∧
  Tendsto (fun n => ∫ r in (0 : ℝ)..1, |cdf (Dn n) r - cdf D r|) atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ w, |pinOldDensity (Dn n) w - pinOldDensity D w| ∂pinReferenceLaw D.N)
    atTop (𝓝 0) ∧
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
      δ < dist (pinObservables (Dn n) q w.1) (pinObservables D q w.1)})
      atTop (𝓝 0) ∧
    Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
      δ < dist (pinObservables (Dn n) (M.round n q) w.1) (pinObservables D q w.1)})
      atTop (𝓝 0)

def MarkedLimitShiftedStartingStateStatement : Prop :=
  MarkedLimitFiniteTransitionsStatement ∧
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  (Measurable (fun p : (Couplings D.N × ℝ) × Level × Level × Field D.N ×
    VectorBrownianSample D.N => pinRestartField D p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) ∧
  (Measurable (fun p : (Couplings D.N × ℝ) × Level × Level × Field D.N =>
    pinRestartTransition D p.1 p.2.1 p.2.2.1 p.2.2.2)) ∧
  (Measurable (fun p : (Couplings D.N × ℝ) × Level × Field D.N =>
    pinRestartSpin D p.1 p.2.1 p.2.2)) ∧
  (∀ g a x, pinRestartTransition D g a a x = Measure.dirac x ∧
    IsProbabilityMeasure (pinRestartSpin D g a x)) ∧
  (∀ g x (σ : Configuration D.N),
    (pinRestartSpin D g 1 x).real {σ} = pinGibbsWeight D g x σ) ∧
  ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
  ∀ g (a : Level) (x : Field D.N) (xn : ℕ → Field D.N), Tendsto xn atTop (𝓝 x) →
  (∀ w r, a ≤ r →
    Tendsto (fun n => pinRestartField (pinRoundedTrial D M n) g
      (M.round n a) (M.round n r) (xn n) w) atTop
        (𝓝 (pinRestartField D g a r x w))) ∧
  ∀ σ : Configuration D.N,
    Tendsto (fun n => (pinRestartSpin (pinRoundedTrial D M n) g
      (M.round n a) (xn n)).real {σ}) atTop (𝓝 ((pinRestartSpin D g a x).real {σ}))

def MarkedLimitPinnedPosteriorLimitStatement : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
  (Measure.map (pinMarkedSample D)
    ((pinReferenceLaw D.N).withDensity (fun w => ENNReal.ofReal (pinOldDensity D w))) =
      physicalLaw D) ∧
  ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
  let Dn := pinRoundedTrial D M
  Tendsto (fun n => pinReferenceLaw D.N
    {w | (pinMarkedSample (Dn n) w).2 ≠ (pinMarkedSample D w).2}) atTop (𝓝 0) ∧
  ∀ (k : ℕ) (mark : Fin k → Level)
    (F : Configuration D.N × (Fin k → PinObservables D.N) → ℝ),
    Measurable F → (∀ σ, Continuous (fun u => F (σ,u))) →
    (∃ C : ℝ, ∀ u, |F u| ≤ C) →
    Tendsto (fun n => ∫ w, pinOldDensity (Dn n) w *
      F ((pinMarkedSample (Dn n) w).2, fun i => pinObservables (Dn n) (M.round n (mark i)) w.1)
      ∂pinReferenceLaw D.N) atTop
      (𝓝 (∫ w, pinOldDensity D w *
        F ((pinMarkedSample D w).2, fun i => pinObservables D (mark i) w.1) ∂pinReferenceLaw D.N))

end SKUpper
