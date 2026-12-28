module
public import SKUpper.Statements.III.RetainedStemLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper Set
open scoped Classical
namespace SKUpper

def retainedStemRowSpin (D : Trial) (q : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    Measure (Configuration D.N) :=
  (freshEdge (physicalRow D) g q 1 x).bind fun w =>
    rowGibbs (physicalRow D) g (edgeField (physicalRow D) q x w 1)

def RetainedStemRestartIdentificationV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ q : Level, q < 1 →
    ∀ (g : Couplings D.N) (x : Fin D.N → ℝ),
      retainedStemRowSpin D q g x = receivingSpinKernel D q g x

def RetainedStemRestartContinuityV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ → ∀ (g : Couplings D.N) (A : Set (Configuration D.N)),
    MeasurableSet A → Continuous (fun qx : Level × (Fin D.N → ℝ) =>
      (receivingSpinKernel D qx.1 g qx.2).real A)

def RepresentativeHistory.retainedStemField {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (q : Level) (ω : Γ) :
    Fin D.N → ℝ :=
  fieldAlong (physicalRow D) H.tree.level H.tree.tree (H.tree.labels H.stem) 0 (H.main ω).2 q

def RepresentativeHistory.retainedStemTerminal {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (ω : Γ) : Configuration D.N :=
  spinAt (E := VectorBrownianSample D.N) (S := Configuration D.N)
    (H.tree.labels H.stem) (H.main ω).2

def RepresentativeHistory.retainedStemBarePrefix {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) : Level → MeasurableSpace Γ :=
  revealedRawPrefix (fun ω => (H.main ω).1) H.retainedStemField 0 Fin.elim0
    (fun i (_ : Γ) => Fin.elim0 (α := Unit) i)

def RepresentativeHistory.retainedStemNativeKernel {Γ E : Type} [MeasurableSpace Γ]
    [MeasurableSpace E] {D : Trial} {Q : ProbabilityMeasure Γ}
    (H : RepresentativeHistory Q (physicalRow D) E) (q : Level) (ω : Γ) :
    Measure (Configuration D.N) :=
  receivingSpinKernel D q (H.main ω).1 (H.retainedStemField q ω)

def RetainedStemRawIntegrationV2Statement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    ∀ (Γ E : Type) [MeasurableSpace Γ] [MeasurableSpace E]
      (Q : ProbabilityMeasure Γ) (H : RepresentativeHistory Q (physicalRow D) E)
      (q : Level) (A : Set (Configuration D.N)), MeasurableSet A →
        ∀ S : Set Γ, MeasurableSet[H.rawPrefix q] S →
          (∫ ω in S, (retainedStemRowSpin D q (H.main ω).1 (H.retainedStemField q ω)).real A
            ∂(Q : Measure Γ)) =
          ∫ ω in S, (if H.retainedStemTerminal ω ∈ A then (1 : ℝ) else 0) ∂(Q : Measure Γ)

end SKUpper
