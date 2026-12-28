module
public import SX.Errors.Statements.Checks
public import SX.Errors.Statements.Slots
public import EnergySpineNamedPlacement
public import HeatNamedContinuity
public import ShortMixedForkMean
public import EnergyThermalConditional
public import ImageClock
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import SKUpper.W.K_IV_3_3_5f5b64f6ef10.Main

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section

open Heat Heat.CompactShape Heat.Spine Heat.Sites Heat.Placement Heat.MarkedNames Thermal

def errTraceSide (j : ℕ) : Finset (Name (JointName j)) :=
  Finset.univ.image (fun a : Fin j × Bool => Sum.inl (some a.1,a.2))

def errTraceFour (j : ℕ) : Fin 4 → Name (JointName j) :=
  ![mark 0 false, mark 0 true, mark 1 false, mark 1 true]

def errTraceActive (j : ℕ) : Finset (Name (JointName j)) :=
  Finset.univ.image (errTraceFour j)

def errTraceTree {j : ℕ} (x : JointTimes j) : CompactTree (Name (JointName j)) :=
  (comb (jointPast x.1)).plug (.fork x.2 (four (errTraceFour j)))

def errTraceFill (D : Trial) {j : ℕ} (l : Assignment (Configuration D.N) (errTraceSide j)) :
    JointName j → Configuration D.N
  | (none, _) => default
  | (some i, b) => l ⟨.inl (some i,b), Finset.mem_image.mpr ⟨(i,b), Finset.mem_univ _, rfl⟩⟩

def errTraceGroup (D : Trial) {j : ℕ} (r : Assignment (Configuration D.N) (errTraceActive j)) :
    FourSpins D :=
  groupFour (fun i => r ⟨errTraceFour j i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

def errTracePayoff (D : Trial) {j : ℕ} (G : JointTest j D.N) (H : FourSpins D → ℝ)
    (z : Assignment (Configuration D.N) (errTraceSide j ∪ errTraceActive j)) : ℝ :=
  G (errTraceFill D (j := j) (fun a => z ⟨a.val, Finset.mem_union_left _ a.property⟩)) *
    H (errTraceGroup D (j := j) (fun a => z ⟨a.val, Finset.mem_union_right _ a.property⟩))

def errTraceEndpoint (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) (H : FourSpins D → ℝ) : ℝ :=
  namedTrialEndpoint D ht _ (errTracePayoff D G H) (errTraceTree x)

def errTraceForestRead (D : Trial) (j : ℕ) (p : Level) (H : FourSpins D → ℝ)
    (ω : Sample D) : ℝ :=
  let F := forestShapeOf (four (errTraceFour j))
  ∫ r, H (errTraceGroup D (readNames (errTraceActive j) (.fork F.1) r))
    ∂trialPathForest D p F.1 F.2 ω

def errTraceDrawRead (D : Trial) (p : Level) (H : FourSpins D → ℝ) (ω : Path.Point D) : ℝ :=
  let μ := (Path.draw D p ω).prod (Path.draw D p ω)
  ∫ z, H z ∂μ.prod μ

def errTraceXY (D : Trial) (p : Level) (z : FourSpins D) : ℝ :=
  centeredDrawOverlap D p z.1 * centeredDrawOverlap D p z.2

def errTraceDiff (D : Trial) (z : FourSpins D) : ℝ :=
  (overlap D.N z.1.1 z.1.2 - overlap D.N z.2.1 z.2.2)^2 / 2

def ErrTraceOrderStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· ≤ ·),
    let T := shapeOf (errTraceTree x)
    clockOrdered 0 T.1 T.2

def ErrTraceNamesStatement : Prop :=
  ∀ (j : ℕ) (x : JointTimes j),
    let S := comb (jointPast x.1)
    let L := errSlotNames (jointPast x.1)
    forestShapeLabels S.sideShape = (↑L : Multiset _) → L.Nodup →
    (errTraceTree x).labels.Nodup ∧
    (∀ a ∈ errTraceSide j, a ∈ forestShapeLabels S.sideShape) ∧
    (∀ a ∈ errTraceActive j, a ∈ forestShapeLabels (forestShapeOf (four (errTraceFour j))).1)

def ErrTraceShapeStatement : Prop :=
  ∀ j : ℕ, ∃ (s : CompactShape (Name (JointName j))) (q : JointTimes j → clocks s),
    Continuous q ∧ ∀ x, errTraceTree x = CompactShape.realize s (q x)

def ErrTraceMeasureStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (x : JointTimes j) (G : JointTest j D.N) (H : FourSpins D → ℝ),
    let f := fun ω : Sample D => jointSideAverage D x G ω * errTraceForestRead D j x.2 H ω
    Measurable f ∧ Integrable (fun ω : Path.Point D => f ω) (Path.law D)

def ErrTraceDrawStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → ∀ (j : ℕ) (p : Level) (H : FourSpins D → ℝ),
    (fun ω : Path.Point D => errTraceForestRead D j p H ω) =ᵐ[Path.law D]
      errTraceDrawRead D p H

def ErrTraceVarianceStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (b : ℝ),
    (∫ x, f x - b ∂μ) = 0 →
    (∫ z : X × X, (f z.1 - f z.2)^2 / 2 ∂μ.prod μ) = ∫ x, (f x - b)^2 ∂μ

def ErrTraceSplitStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ), ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ (G : JointTest j D.N), IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ H : FourSpins D → ℝ, errTraceEndpoint D ht x G H =
      ∫ ω : Sample D, jointSideAverage D x G ω * errTraceForestRead D j x.2 H ω ∂physicalLaw D

def ErrTraceKernelStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ), ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ (G : JointTest j D.N), IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ H : FourSpins D → ℝ,
    let f := fun ω => jointSideAverage D x G ω * errTraceDrawRead D x.2 H ω
    Integrable f (Path.law D) ∧ errTraceEndpoint D ht x G H = ∫ ω, f ω ∂Path.law D

def ErrTraceMomentsStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → 2 ≤ D.N → ∀ p : Level,
    (errTraceDrawRead D p (errTraceXY D p) =ᵐ[Path.law D]
      fun ω => (centeredSelf D p ω)^2) ∧
    (errTraceDrawRead D p (errTraceDiff D) =ᵐ[Path.law D]
      fun ω => Energy.V D p ω + 2 * Path.covarianceForm D p (Path.x D p ω) ω)

def ErrTraceReadoutStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), 2 ≤ D.N → ∀ j : ℕ, ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ (G : JointTest j D.N), IgnoresMovingPair (D := D) G (none,false) (none,true) →
    errPredictor D x G = errTraceEndpoint D ht x G (errTraceXY D x.2) ∧
    errThermal D x G = errTraceEndpoint D ht x (fun z => |G z|) (errTraceDiff D)

def ErrTraceEndpointStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (G : JointTest j D.N)
    (H : Level → FourSpins D → ℝ), (∀ z, Continuous (fun p => H p z)) →
    Continuous (fun x : JointTimes j => errTraceEndpoint D ht x G (H x.2))

def ErrTraceCurvatureStatement : Prop :=
  ∀ D : Trial, 1 < D.β → 2 ≤ D.N → WeakClock D → VarianceClockMassTransport D →
    Continuous (fun p => rightCurvature D (varianceMap D p)) ∧ Continuous (errGain D)

def ErrTraceContinuousStatement : Prop :=
  ∀ D : Trial, 0 < D.ρ → 1 < D.β → 2 ≤ D.N → WeakClock D → VarianceClockMassTransport D →
    ∀ (j : ℕ) (G : JointTest j D.N), IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let V := jointDomain D j (· ≤ ·)
    ContinuousOn (fun x => errMain D x G) V ∧ ContinuousOn (fun x => errThermal D x G) V

def ErrTraceClosureStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (U V : Set X), U ⊆ V → V ⊆ closure U →
    ∀ f g : X → ℝ, ContinuousOn f V → ContinuousOn g V →
    (∀ x ∈ U, f x ≤ g x) → ∀ x ∈ V, f x ≤ g x

end
end SKSharp
