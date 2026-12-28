module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
open QuantitativePaper

def PruneToLabelSpanStatement : Prop :=
  ∀ (k : ℕ) (A : Graft k), 0 < k → ∃ G : OriginalTree k,
    (∀ i j, meetLevel G.level (G.labels i) (G.labels j) = meetLevel A.level (A.original i) (A.original j)) ∧
    ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
      (rawLaw R G.level G.tree).map (fun z i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2) =
      (rawLaw R A.level A.tree).map (fun z i => spinAt (E := VectorBrownianSample m) (A.original i) z.2)

end SKUpper
