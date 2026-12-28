module
public import SKUpper.Definitions.Local.III.ProjectionReceivers

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open FourPapersCommon QuantitativePaper
namespace SKUpper

def RetainedStemContinuationStatement : Prop :=
  ∀ (D : Trial), 0 < D.ρ →
    ∀ (Γ E : Type) [MeasurableSpace Γ] [MeasurableSpace E]
      (Q : ProbabilityMeasure Γ), (Q : Measure Γ).IsComplete →
      ∀ (H : RepresentativeHistory Q (physicalRow D) E) (q : Level),
        let x := fun (t : Level) (ω : Γ) =>
          fieldAlong (physicalRow D) H.tree.level H.tree.tree (H.tree.labels H.stem)
            0 (H.main ω).2 t
        let g := fun ω => (H.main ω).1
        let bare := fun t =>
          revealedRawPrefix g x 0 (fun i : Fin 0 => Fin.elim0 i)
            (fun (i : Fin 0) (_ : Γ) => Fin.elim0 (α := Unit) i) t
        let y := fun ω => spinAt (E := VectorBrownianSample D.N) (S := Configuration D.N)
          (H.tree.labels H.stem) (H.main ω).2
        CompatibleContinuation Q (augmentedPast (Q : Measure Γ) bare q)
          (augmentedPast (Q : Measure Γ) H.rawPrefix q) y
          (fun ω => receivingSpinKernel D q (g ω) (x q ω))

end SKUpper
