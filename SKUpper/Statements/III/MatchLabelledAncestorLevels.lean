module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
open QuantitativePaper

def MatchLabelledAncestorLevelsStatement : Prop :=
  ∀ (m k : ℕ) (R : CascadeRow m), AdmissibleRow R → 0 < k →
  ∀ G H : OriginalTree k,
    (∀ i j, meetLevel G.level (G.labels i) (G.labels j) = meetLevel H.level (H.labels i) (H.labels j)) →
    (rawLaw R G.level G.tree).map (fun z i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2) =
    (rawLaw R H.level H.tree).map (fun z i => spinAt (E := VectorBrownianSample m) (H.labels i) z.2)

end SKUpper
