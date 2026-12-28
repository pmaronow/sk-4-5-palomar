module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper
namespace SourceConstruction

def AtVertex {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (b : AddressChoice v) : Prop :=
  ∃ i, choiceAddress D T b = (i,T.level i)

structure Promotion {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices) where
  after : HistoryTree k
  keep : KeepsHistory H after
  inserted : Fin (after.vertices+1)
  position : keep.point a = (inserted,after.skeleton.level inserted)
  insertedFresh : ∀ j, inserted ≠ keep.vertex j
  parents : after.skeleton.parent inserted = keep.vertex (H.skeleton.parent a.1) ∧
    after.skeleton.parent (keep.vertex a.1) = inserted
  otherParents : ∀ j, j ≠ a.1 → after.skeleton.parent (keep.vertex j) = keep.vertex (H.skeleton.parent j)
  vertices : ∀ j, (∃ i, keep.vertex i = j) ∨ j = inserted
  degree : outgoingCount after.skeleton inserted = 1
  oldDegrees : ∀ j, outgoingCount after.skeleton (keep.vertex j) = outgoingCount H.skeleton j
  spin : ∀ j, keep.spin j = j
  nextMark : after.nextMark = H.nextMark
  marks : after.marks = H.marks.map (fun m => ⟨m.name,m.rank,keep.vertex m.vertex⟩)

def MarkedSubdivisionOn {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices}
    (P : Promotion H a) : Prop :=
  RowPathCompositionStatement →
  ∀ (m l : ℕ) (R : CascadeRow m), AdmissibleRow R →
    ∀ (path : Fin l → Fin k) (mark : Fin l → Level),
      (observedTreeLaw R P.after.original (P.keep.spin ∘ path) mark).map
        (fun z : ObservedTreeSample m k l => (z.1,z.2.1 ∘ P.keep.spin,z.2.2)) =
        observedTreeLaw R H.original path mark

def StrictInteriorPromotionStatement : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k) (a : TreeAddress H.vertices),
    H.skeleton.level (H.skeleton.parent a.1) < a.2 → a.2 < H.skeleton.level a.1 →
    ∃ P : Promotion H a, MarkedSubdivisionOn P

def OldFreshGeometry {k : ℕ} (D : Trial) (H : HistoryTree k) (a : Fin k)
    (b : AddressChoice H.vertices) (B : AddressedAppend H) : Prop :=
  let addr := choiceAddress D H.skeleton b
  ∃ v, Located B addr v ∧ B.first = B.keep.spin a ∧ FreshExit B v B.second ∧
    OnlyAppendVertices B [addr] [B.after.skeleton.terminal B.second] ∧
    AppendMarks B (newChoiceMark H.nextMark v b)

def SeparateGeometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (B : AddressedAppend H) : Prop :=
  let addr := choiceAddress D H.skeleton
  ∃ v w, Located B (addr b) v ∧ Located B (addr c) w ∧
    FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
    OnlyAppendVertices B [addr b,addr c] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
    AppendMarks B (newChoiceMark H.nextMark v b ++ newChoiceMark (H.nextMark+1) w c)

def SameGeometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (B : AddressedAppend H) : Prop :=
  let addr := choiceAddress D H.skeleton b
  ∃ v, Located B addr v ∧ FreshExit B v B.first ∧ FreshExit B v B.second ∧
    DistinctExitFields B v v ∧
    OnlyAppendVertices B [addr] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
    AppendMarks B (newChoiceMark H.nextMark v b)

def FutureGeometry {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b : AddressChoice H.vertices) (w : ℝ) (B : AddressedAppend H) : Prop :=
  let addr := choiceAddress D H.skeleton b
  ∃ v z, Located B addr v ∧ OutsideOld B z ∧ B.after.skeleton.level z = freeQuantile D w ∧
    z ≠ 0 ∧ B.after.skeleton.parent z = v ∧
    FreshExit B z B.first ∧ FreshExit B z B.second ∧ DistinctExitFields B z z ∧
    OnlyAppendVertices B [addr] [z,B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] ∧
    AppendMarks B (newChoiceMark H.nextMark v b ++ [⟨H.nextMark+1,some w,z⟩])

def OldFreshInteriorStatement : Prop :=
  ∀ (D : Trial) (k : ℕ) (H : HistoryTree k) (a : Fin k) (b : AddressChoice H.vertices),
    legalChoice D H.skeleton b → ¬ AtVertex D H.skeleton b →
    ∃ B, OldFreshGeometry D H a b B

def SeparateInteriorStatement : Prop :=
  ∀ (D : Trial) (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ b c : AddressChoice H.vertices,
    legalChoice D H.skeleton b → legalChoice D H.skeleton c →
    ¬ (AtVertex D H.skeleton b ∧ AtVertex D H.skeleton c) →
    ∃ B, SeparateGeometry D H b c B

def SameInteriorStatement : Prop :=
  ∀ (D : Trial) (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ b : AddressChoice H.vertices, legalChoice D H.skeleton b → ¬ AtVertex D H.skeleton b →
    ∃ B, SameGeometry D H b B

def StrictFutureStatement : Prop :=
  ∀ (D : Trial) (k : ℕ) (H : HistoryTree k), 0 < k →
  ∀ (b : AddressChoice H.vertices) (w : ℝ),
    legalChoice D H.skeleton b → w ∈ Set.Ioo 0 (1-D.s) →
    (choiceAddress D H.skeleton b).2 < freeQuantile D w →
    ∃ B, FutureGeometry D H b w B

end SourceConstruction
end SKUpper
