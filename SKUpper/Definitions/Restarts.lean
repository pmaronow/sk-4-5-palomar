module
public import SKUpper.Definitions.Addresses

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper
open scoped Classical

def CompatibleContinuation {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    (P : ProbabilityMeasure Ω) (past enlarged : MeasurableSpace Ω)
    (future : Ω → Y) (K : Ω → Measure Y) : Prop :=
  past ≤ enlarged ∧ enlarged ≤ mΩ ∧ Measurable[mΩ] future ∧ Measurable[past] K ∧
  (∀ x, IsProbabilityMeasure (K x)) ∧
  ∀ A : Set Y, MeasurableSet A →
    let μ : Measure[mΩ] Ω := @ProbabilityMeasure.toMeasure Ω mΩ P
    let X := fun z => if future z ∈ A then (1:ℝ) else 0
    MeasureTheory.condExp (m₀ := mΩ) past μ X =ᵐ[μ]
      (fun x => (K x).real A) ∧
    MeasureTheory.condExp (m₀ := mΩ) enlarged μ X =ᵐ[μ]
      (fun x => (K x).real A)

def PruningStatement : Prop := ∀ (m j : ℕ) (R : CascadeRow m) (q : ℕ → Level)
  (S T : FourPapersCommon.FiniteTerminalGenealogy j), AdmissibleRow R → q 0 = 1 →
  Antitone q → ∀ g x,
    let joint := treeContinuation R g q (.fork S T) x
    joint.map Prod.fst = treeContinuation R g q S x ∧
      joint.map Prod.snd = treeContinuation R g q T x

def RestartKernelStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    Measurable (fun z : QuantitativePaper.Couplings m × Level × Level × (Fin m → ℝ) =>
      edgeEndpoint R z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
    ∀ g a b x, a ≤ b → IsProbabilityMeasure (edgeEndpoint R g a b x) ∧
      edgeEndpoint R g a a x = Measure.dirac x

def observedSegment {m : ℕ} (R : CascadeRow m) (a b : Level) (x : Fin m → ℝ)
    (w : QuantitativePaper.VectorBrownianSample m) (r : Level) :=
  edgeField R a x w (max a (min b r))

def RowPathCompositionStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R → ∀ g a b c x, a ≤ b → b ≤ c →
    (∀ w, Continuous (observedSegment R a c x w)) ∧
    ∀ (k : ℕ) (mark : Fin k → Level),
      (freshEdge R g a c x).map (fun w (i : Fin k) => observedSegment R a c x w (mark i)) =
      (freshEdge R g a b x).bind (fun u =>
        let y := edgeField R a x u b
        (freshEdge R g b c y).map (fun v (i : Fin k) =>
          if mark i ≤ b then observedSegment R a b x u (mark i)
          else observedSegment R b c y v (mark i)))

end SKUpper
