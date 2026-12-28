module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

set_option maxHeartbeats 1300000

namespace SKUpper.Marked

def continuationGraftLabelsV4 (U : (d : ℕ) → FiniteTerminalGenealogy d) :
    {d : ℕ} → {T : FiniteTerminalGenealogy d} → (v : FiniteCascadeRecordVertex T) →
      (SpinAddress T ⊕ SpinAddress (U v.depth)) ≃ SpinAddress (finiteCascadeContinuationGraft U v)
  | _, _, .root _ => Equiv.refl _
  | _, _, .child v => continuationGraftLabelsV4 U v
  | _, _, @FiniteCascadeRecordVertex.left d T S v =>
    (Equiv.sumAssoc (SpinAddress T) (SpinAddress S) (SpinAddress (U v.depth))).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr (continuationGraftLabelsV4 U v) (Equiv.refl _))))
  | _, _, @FiniteCascadeRecordVertex.right d T S v =>
    (Equiv.sumAssoc (SpinAddress T) (SpinAddress S) (SpinAddress (U v.depth))).trans
      (Equiv.sumCongr (Equiv.refl _) (continuationGraftLabelsV4 U v))

private theorem continuationGraftLabel_old_spin {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) {A : Type}
    (read : (j : ℕ) → RowRecords m (U j) → A) (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress T) (z : RowRecords m (finiteCascadeContinuationGraft U v)) :
    spinAt (continuationGraftLabelsV4 U v (.inl i)) z =
      spinAt i (finiteCascadeContinuationExtract U read v z).1 := by
  induction v with
  | root T => rfl
  | child v ih => exact ih i z.2
  | left v ih =>
    cases i with
    | inl i => exact ih i z.1
    | inr i => rfl
  | right v ih =>
    cases i with
    | inl i => rfl
    | inr i => exact ih i z.2

theorem continuationGraftLabel_old_spinV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) {A : Type}
    (read : (j : ℕ) → RowRecords m (U j) → A) (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress T) (z : RowRecords m (finiteCascadeContinuationGraft U v)) :
    spinAt (continuationGraftLabelsV4 U v (.inl i)) z =
      spinAt i (finiteCascadeContinuationExtract U read v z).1 :=
  continuationGraftLabel_old_spin U read v i z

theorem continuationGraftLabel_new_spinV4 {m d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) {A : Type}
    (read : (j : ℕ) → RowRecords m (U j) → A) (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress (U v.depth)) (f : A → Configuration m)
    (hf : ∀ z, spinAt i z = f (read v.depth z))
    (z : RowRecords m (finiteCascadeContinuationGraft U v)) :
    spinAt (continuationGraftLabelsV4 U v (.inr i)) z =
      f (finiteCascadeContinuationExtract U read v z).2 := by
  induction v with
  | root T => exact hf z.2
  | child v ih => exact ih i hf z.2
  | left v ih => exact ih i hf z.1
  | right v ih => exact ih i hf z.2

theorem continuationGraftLabel_old_meetV4 {d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) (v : FiniteCascadeRecordVertex T)
    (i j : SpinAddress T) :
    observationCommonLevel _ (continuationGraftLabelsV4 U v (.inl i))
      (continuationGraftLabelsV4 U v (.inl j)) = observationCommonLevel T i j := by
  induction v with
  | root T => rfl
  | child v ih => exact ih i j
  | left v ih =>
    rcases i with i | i <;> rcases j with j | j
    · exact ih i j
    · rfl
    · rfl
    · rfl
  | right v ih =>
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · rfl
    · exact ih i j

theorem continuationGraftLabel_cross_meetV4 {d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress T) (j : SpinAddress (U v.depth)) :
    observationCommonLevel _ (continuationGraftLabelsV4 U v (.inl i))
      (continuationGraftLabelsV4 U v (.inr j)) =
    observationCommonLevel _ (finiteCascadeVertexGraftOldLeaf v i) (finiteCascadeVertexGraftNewLeaf v) := by
  induction v with
  | root T => rfl
  | child v ih => exact ih i j
  | left v ih =>
    cases i with
    | inl i => exact ih i j
    | inr i => rfl
  | right v ih =>
    cases i with
    | inl i => rfl
    | inr i => exact ih i j

theorem continuationGraftLabel_fresh_meetV4 {d : ℕ} {T : FiniteTerminalGenealogy d}
    (U : (j : ℕ) → FiniteTerminalGenealogy j) (v : FiniteCascadeRecordVertex T)
    (i j : SpinAddress (U v.depth)) :
    observationCommonLevel _ (continuationGraftLabelsV4 U v (.inr i))
      (continuationGraftLabelsV4 U v (.inr j)) = observationCommonLevel _ i j := by
  induction v with
  | root T => rfl
  | child v ih => exact ih i j
  | left v ih => exact ih i j
  | right v ih => exact ih i j

end SKUpper.Marked
