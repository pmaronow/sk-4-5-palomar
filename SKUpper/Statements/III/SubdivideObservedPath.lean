module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def SubdivideObservedPathStatement : Prop :=
  ∀ (m k l r : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (H : HistoryTree k) (J : HistoryTree l) (keep : KeepsHistory H J), Function.Surjective keep.spin →
  ∀ (path : Fin r → Fin k) (mark : Fin r → Level),
    (observedTreeLaw R J.original (keep.spin ∘ path) mark).map
      (fun z : ObservedTreeSample m l r => (z.1, z.2.1 ∘ keep.spin, z.2.2)) =
    observedTreeLaw R H.original path mark

end SKUpper
