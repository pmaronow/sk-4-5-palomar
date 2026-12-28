module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SKUpper
open scoped Classical
open QuantitativePaper

def elapsedField (D : Trial) (q : Level) (z : Sample D) : Fin D.N → ℝ :=
  vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1

structure ElapsedExperiment (D : Trial) (Ω : Type) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  sample : Ω → Sample D
  entry : MeasurableSpace Ω

def ElapsedExperiment.futureRecord {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) :
    Ω → ({q : Level // a ≤ q} → Fin D.N → ℝ) × Configuration D.N :=
  fun ω => (fun q => elapsedField D q.val (X.sample ω), (X.sample ω).2)

def elapsedIndicator {Ω : Type} (E : Set Ω) : Ω → ℝ :=
  fun ω => if ω ∈ E then 1 else 0

@[instance_reducible] def ElapsedExperiment.entryPast {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : MeasurableSpace Ω :=
  (observedPast D a).comap X.sample

def ElapsedExperiment.IsCompatible {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) : Prop :=
  let P := (X.law : Measure Ω)
  Measurable X.sample ∧ P.map X.sample = physicalLaw D ∧
  X.entryPast a ≤ X.entry ∧ X.entry ≤ ‹MeasurableSpace Ω› ∧ Measurable (X.futureRecord a) ∧
  ∀ E : Set (({q : Level // a ≤ q} → Fin D.N → ℝ) × Configuration D.N), MeasurableSet E →
    condExp (m₀ := ‹MeasurableSpace Ω›) X.entry P (elapsedIndicator (X.futureRecord a ⁻¹' E)) =ᵐ[P]
      condExp (m₀ := ‹MeasurableSpace Ω›) (X.entryPast a) P (elapsedIndicator (X.futureRecord a ⁻¹' E))

@[instance_reducible] def ElapsedExperiment.past {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) : MeasurableSpace Ω :=
  augmentedPast (X.law : Measure Ω)
    (fun r => X.entry ⊔
      ⨆ u : {u : Level // a ≤ u ∧ u ≤ r},
        MeasurableSpace.comap (fun ω => elapsedField D u.val (X.sample ω)) inferInstance) q

def ElapsedExperiment.project {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (f : Ω → ℝ) : Ω → ℝ :=
  condExp
    (α := NullMeasurableSpace Ω (X.law : Measure Ω))
    (m₀ := NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))
    (X.past a q) (X.law : Measure Ω).completion f

def ElapsedExperiment.spinDot {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (V : Ω → EuclideanSpace ℝ (Fin D.N)) (ω : Ω) : ℝ :=
  (∑ i : Fin D.N, V ω i * Paper.spinSign ((X.sample ω).2 i)) / Real.sqrt D.N

def ElapsedExperiment.Direction {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (V : Ω → EuclideanSpace ℝ (Fin D.N)) : Prop :=
  Measurable[X.entry] V ∧ ∀ᵐ ω ∂(X.law : Measure Ω), ‖V ω‖ ≤ 1

def ElapsedExperiment.hellinger {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a q : Level) (f : Ω → ℝ) (lo hi : ℝ) : Ω → ℝ :=
  fun ω => Real.sqrt
    (X.project a q (elapsedIndicator {u | hi ≤ f u}) ω *
      X.project a q (elapsedIndicator {u | f u ≤ lo}) ω)

def ElapsedExperiment.rawSquare {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => elapsedClock D a b * (f ω - X.project a b f ω)^2

def ElapsedExperiment.projectedSquare {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (f : Ω → ℝ) : Ω → ℝ :=
  fun ω => elapsedClock D a b * X.project a b (fun u => (f u - X.project a b f u)^2) ω

end SKUpper
