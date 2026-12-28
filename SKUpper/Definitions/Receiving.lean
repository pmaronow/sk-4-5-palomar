module
public import SKUpper.Definitions.Selection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

structure RetainedData (I Ω Γ A : Type) [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace A] where
  pay : Measure I
  actual : ProbabilityMeasure Ω
  model : ProbabilityMeasure Γ
  observe : I → Ω → A
  represent : I → Γ → A
  observedMeasurable : Measurable (fun z : I × Ω => observe z.1 z.2)
  representedMeasurable : Measurable (fun z : I × Γ => represent z.1 z.2)
  jointLaw : ∀ᵐ i ∂pay, (actual : Measure Ω).map (observe i) = (model : Measure Γ).map (represent i)
  actualField : I → MeasurableSpace Ω
  modelPrefix : Level → MeasurableSpace Γ
  actualSub : ∀ i, actualField i ≤ ‹MeasurableSpace Ω›
  prefixSub : ∀ q, modelPrefix q ≤ ‹MeasurableSpace Γ›
  departure : I → Level
  departureMeasurable : Measurable departure
  actualComplete : (actual : Measure Ω).IsComplete
  modelComplete : (model : Measure Γ).IsComplete
  modelRawPrefix : Level → MeasurableSpace Γ
  rawPrefixMono : Monotone modelRawPrefix
  rawPrefixSub : ∀ q, modelRawPrefix q ≤ ‹MeasurableSpace Γ›
  usualPrefix : ∀ q, modelPrefix q = augmentedPast (model : Measure Γ) modelRawPrefix q
  actualDataField : ∀ i, actualField i = MeasurableSpace.comap (observe i) ‹MeasurableSpace A› ⊔
    MeasurableSpace.generateFrom {U : Set Ω | (actual : Measure Ω) U = 0}
  separatorField : I → MeasurableSpace A
  separatorSub : ∀ i, separatorField i ≤ ‹MeasurableSpace A›
  usualSeparator : ∀ i, modelPrefix (departure i) =
    MeasurableSpace.comap (represent i) (separatorField i) ⊔
      MeasurableSpace.generateFrom {U : Set Γ | (model : Measure Γ) U = 0}

def FixedReceiver {I Ω Γ A : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace A] (R : RetainedData I Ω Γ A)
    (Y : I → Ω → ℝ) (Z : Γ → ℝ) (v : I → A → ℝ) : Prop :=
  let P := (R.actual : Measure Ω)
  let Q := (R.model : Measure Γ)
  Measurable (Function.uncurry v) ∧ Integrable Z Q ∧ ∀ᵐ i ∂ R.pay,
    Integrable (Y i) P ∧
    P[Y i | R.actualField i] =ᵐ[P] (fun x => v i (R.observe i x)) ∧
    Q[Z | R.modelPrefix (R.departure i)] =ᵐ[Q] (fun x => v i (R.represent i x))

def FamilyReceiver {I J Ω Γ A : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace A]
    (R : RetainedData (I × J) Ω Γ A) (p : Measure I) (q : Measure J) (S : Set (I × J))
    (d : I → Level) (Y : I × J → Ω → ℝ) (V : J → Γ → ℝ) (v : I × J → A → ℝ) : Prop :=
  MeasurableSet S ∧ R.pay = (p.prod q).restrict S ∧ Measurable d ∧
  Measurable (Function.uncurry Y) ∧ Measurable (Function.uncurry V) ∧
  Measurable (Function.uncurry v) ∧
  ∀ ij ∈ S,
    R.departure ij = d ij.1 ∧
    (R.actual : Measure Ω).map (R.observe ij) = (R.model : Measure Γ).map (R.represent ij) ∧
    Integrable (Y ij) (R.actual : Measure Ω) ∧ Integrable (V ij.2) (R.model : Measure Γ) ∧
    (R.actual : Measure Ω)[Y ij | R.actualField ij] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v ij (R.observe ij x)) ∧
    (R.model : Measure Γ)[V ij.2 | R.modelPrefix (d ij.1)] =ᵐ[(R.model : Measure Γ)]
      (fun x => v ij (R.represent ij x))

def FixedReceiverOn {I Ω Γ A : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace A] (R : RetainedData I Ω Γ A)
    (S : Set I) (Y : I → Ω → ℝ) (Z : Γ → ℝ) (v : I → A → ℝ) : Prop :=
  MeasurableSet S ∧ (∀ᵐ i ∂ R.pay, i ∈ S) ∧ Measurable (Function.uncurry Y) ∧
  Measurable (Function.uncurry v) ∧ Integrable Z (R.model : Measure Γ) ∧
  ∀ i ∈ S,
    (R.actual : Measure Ω).map (R.observe i) = (R.model : Measure Γ).map (R.represent i) ∧
    Integrable (Y i) (R.actual : Measure Ω) ∧
    (R.actual : Measure Ω)[Y i | R.actualField i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x)) ∧
    (R.model : Measure Γ)[Z | R.modelPrefix (R.departure i)] =ᵐ[(R.model : Measure Γ)]
      (fun x => v i (R.represent i x))

def FixedOutsideMultiplier {I Ω Γ A : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace A] (R : RetainedData I Ω Γ A)
    (S : Set I) (w : I → A → ℝ) (W : Γ → ℝ) (b : ℝ) : Prop :=
  Measurable W ∧ (∀ x, |W x| ≤ b) ∧ Measurable (Function.uncurry w) ∧
  ∀ i ∈ S,
    Measurable[R.actualField i] (fun x => w i (R.observe i x)) ∧
    (fun x => w i (R.represent i x)) =ᵐ[(R.model : Measure Γ)] W

def FamilyRetainedFactor {I J Ω Γ A : Type} [MeasurableSpace I] [MeasurableSpace J]
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace A]
    (R : RetainedData (I × J) Ω Γ A) (S : Set (I × J))
    (a : I × J → A → ℝ) (U : I → Γ → ℝ) : Prop :=
  Measurable (Function.uncurry a) ∧ Measurable (Function.uncurry U) ∧
  ∀ ij ∈ S,
    Measurable[R.actualField ij] (fun x => a ij (R.observe ij x)) ∧
    (fun x => a ij (R.represent ij x)) =ᵐ[(R.model : Measure Γ)] U ij.1

def RetainedTransferStatement : Prop :=
  ∀ (I Ω Γ A : Type) [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace A]
    (R : RetainedData I Ω Γ A) (Y : I → Ω → ℝ) (Z : Γ → ℝ) (v w : I → A → ℝ),
    FixedReceiver R Y Z v → Measurable (Function.uncurry w) → (∀ i a, |w i a| ≤ 1) →
    ∀ᵐ i ∂ R.pay,
      (∫ x, w i (R.observe i x) * v i (R.observe i x) ∂(R.actual : Measure Ω)) =
      (∫ x, w i (R.represent i x) * v i (R.represent i x) ∂(R.model : Measure Γ)) ∧
      (Measurable[R.actualField i] (fun x => w i (R.observe i x)) →
        (∫ x, w i (R.observe i x) * Y i x ∂(R.actual : Measure Ω)) =
        (∫ x, w i (R.represent i x) * v i (R.represent i x) ∂(R.model : Measure Γ)))

def RowLimitStatement : Prop :=
  (∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    let P := QuantitativePaper.couplingLaw m
    let f := fun (k : ℕ) g => Real.exp (R.s * gridPotential R g 0 (2^k) (2^k) 0)
    let h := fun g => Real.exp (R.s * rowPotential R g 0 0)
    (∀ g a x, Tendsto (fun k : ℕ => gridPotential R g a (2^k) (2^k) x)
      atTop (𝓝 (rowPotential R g a x))) ∧
    Measurable (fun z : QuantitativePaper.Couplings m × Level × (Fin m → ℝ) =>
      rowPotential R z.1 z.2.1 z.2.2) ∧
    Integrable h P ∧ 0 < (∫ g, h g ∂P) ∧
    (∀ k, Integrable (f k) P ∧ 0 < (∫ g, f k g ∂P)) ∧
    Tendsto (fun k => ∫ g, |f k g / (∫ w, f k w ∂P) - h g / (∫ w, h w ∂P)| ∂P)
      atTop (𝓝 0)) ∧
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ))

def edgeEndpoint {m : ℕ} (R : CascadeRow m) (g : QuantitativePaper.Couplings m)
    (a b : Level) (x : Fin m → ℝ) :=
  (freshEdge R g a b x).map (fun w => edgeField R a x w b)

def RowSemigroupStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R → ∀ g a b c x, a ≤ b → b ≤ c →
    edgeEndpoint R g a a x = Measure.dirac x ∧
    (edgeEndpoint R g a b x).bind (edgeEndpoint R g b c) = edgeEndpoint R g a c x

end SKUpper
