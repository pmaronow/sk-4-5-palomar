module
public import SKUpper.Definitions.MarkedHistory
public import SKUpper.Definitions.Response

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper
open scoped ENNReal NNReal BigOperators Topology Classical
namespace SKUpper

def NestedRightRounding {fixed : Set Level} (M : RetainedMesh fixed) : Prop :=
  (∀ n q, q ≤ M.round n q) ∧
  (∀ n q, M.round n (M.round n q) = M.round n q) ∧
  ∀ n q, M.round (n+1) (M.round n q) = M.round n q

def pinRoundedTrial (D : Trial) {fixed : Set Level} (M : RetainedMesh fixed) (n : ℕ) : Trial :=
  atProfile D ⟨D.profile.val.map (M.round n), by
    have hfloor := D.profile.property
    change ENNReal.ofReal D.s ≤ (D.profile.val : Measure Level) {(0 : Level)} at hfloor
    change ENNReal.ofReal D.s ≤ (D.profile.val.map (M.round n) : Measure Level) {(0 : Level)}
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable n) (measurableSet_singleton _)]
    refine hfloor.trans (measure_mono ?_)
    intro q hq
    have hq' : q = (0 : Level) := hq
    subst q
    exact M.zero n⟩

abbrev PinReference (N : ℕ) := VectorDisorderBrownianSample N × ℝ

def pinReferenceLaw (N : ℕ) : Measure (PinReference N) :=
  (vectorDisorderBrownianMeasure N).prod (volume.restrict (Icc (0 : ℝ) 1))

def pinOldDensity (D : Trial) (w : PinReference D.N) : ℝ :=
  vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s w.1.1

def pinSpinFromUniform (N : ℕ) (weight : Configuration N → ℝ) (u : ℝ) : Configuration N :=
  let e := Fintype.equivFin (Configuration N)
  let good := Finset.univ.filter (fun j : Fin (Fintype.card (Configuration N)) =>
    u < ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), weight (e.symm i))
  if h : good.Nonempty then e.symm (good.min' h) else fun _ => false

def pinGibbsWeight (D : Trial) (g : Couplings D.N × ℝ) (x : Field D.N)
    (σ : Configuration D.N) : ℝ :=
  terminalWeight (vectorTerminalExponent D.N D.β (oldTime D) g x) σ

def pinMarkedSample (D : Trial) (w : PinReference D.N) : Sample D :=
  (w.1, pinSpinFromUniform D.N
    (pinGibbsWeight D w.1.1 (vectorMeasureState D.profile.val D.β (oldTime D)
      (oldTimeBound D) 1 w.1)) w.2)

abbrev PinObservables (N : ℕ) :=
  Field N × (Fin N → ℝ) × (Fin N → Fin N → ℝ) × (Fin N → Fin N → ℝ)

def pinObservables (D : Trial) (q : Level) (w : VectorDisorderBrownianSample D.N) :
    PinObservables D.N :=
  (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w,
    spinMean D q w, spinHessian D q w, spinCovariance D q w)

def pinRestartField (D : Trial) (g : Couplings D.N × ℝ) (a r : Level) (x : Field D.N)
    (w : VectorBrownianSample D.N) : Field D.N :=
  if r ≤ a then x else
    vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
      (Real.sqrt (fieldSpeed D.β D.ρ)) a
      ((g, x), vectorFutureBrownianPath (a : ℝ).toNNReal (g, w)) ((r : ℝ) - (a : ℝ))

def pinRestartSpin (D : Trial) (g : Couplings D.N × ℝ) (a : Level) (x : Field D.N) :
    Measure (Configuration D.N) :=
  QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D)
    (oldTimeBound D) a (g, x)

def pinRestartTransition (D : Trial) (g : Couplings D.N × ℝ) (a r : Level)
    (x : Field D.N) : Measure (Field D.N) :=
  (vectorBrownianMeasure D.N).map (pinRestartField D g a r x)

end SKUpper
