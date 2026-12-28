module
public import SKUpper.Statements.III.PruneJointObservedRecord
public import SKUpper.Definitions.Restarts

@[expose] public section
noncomputable section
open MeasureTheory

namespace SKUpper

def FixedScheduleObservedPruningV2Statement : Prop :=
  ∀ (m k n : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (G : OriginalTree n) (select : Fin k → Fin n), Function.Injective select → 0 < k →
    ∃ J : OriginalTree k, J.depth = G.depth ∧ J.level = G.level ∧
      (∀ i j, meetLevel J.level (J.labels i) (J.labels j) =
        meetLevel G.level (G.labels (select i)) (G.labels (select j))) ∧
      ∀ (l : ℕ) (path : Fin l → Fin k) (mark : Fin l → Level),
        (observedTreeLaw R G (select ∘ path) mark).map
          (fun z : ObservedTreeSample m n l => (z.1, z.2.1 ∘ select, z.2.2)) =
          observedTreeLaw R J path mark

def ObservedRecordSubdivisionV2Statement : Prop :=
  ∀ (m k l : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (G J : OriginalTree k),
    (∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel J.level (J.labels i) (J.labels j)) →
  ∀ (path : Fin l → Fin k) (mark : Fin l → Level),
    observedTreeLaw R G path mark = observedTreeLaw R J path mark

end SKUpper
