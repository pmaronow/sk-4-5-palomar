module
public import SKUpper.Definitions.MarkedHistory
public import FourPapersCommon.FiniteCascadeVertexGraftLeafGeometry

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

private theorem linearLeaf_unique (d : ℕ) (i : ObservationLeaf (finiteCascadeLinearTerminalTree d)) :
    i = finiteCascadeLinearLeaf d := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih => exact ih i

def extendedAddress {d : ℕ} {T : FiniteTerminalGenealogy d}
    (v : FiniteCascadeRecordVertex T) : Option (SpinAddress T) → SpinAddress (finiteCascadeVertexGraft v)
  | none => finiteCascadeVertexGraftNewLeaf v
  | some i => finiteCascadeVertexGraftOldLeaf v i

private theorem oldLeaf_inj {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) :
    Function.Injective (finiteCascadeVertexGraftOldLeaf v) := by
  induction v with
  | root T => exact Sum.inl_injective
  | child v ih => exact ih
  | left v ih => exact Sum.map_injective.mpr ⟨ih, Function.injective_id⟩
  | right v ih => exact Sum.map_injective.mpr ⟨Function.injective_id, ih⟩

private theorem fresh_ne_old {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress T) : finiteCascadeVertexGraftNewLeaf v ≠ finiteCascadeVertexGraftOldLeaf v i := by
  induction v with
  | root T => exact Sum.inr_ne_inl
  | child v ih => exact ih i
  | left v ih => cases i <;> simp [finiteCascadeVertexGraftNewLeaf, finiteCascadeVertexGraftOldLeaf, ih]
  | right v ih => cases i <;> simp [finiteCascadeVertexGraftNewLeaf, finiteCascadeVertexGraftOldLeaf, ih]

private theorem covers {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (i : SpinAddress (finiteCascadeVertexGraft v)) :
    i = finiteCascadeVertexGraftNewLeaf v ∨ ∃ j, i = finiteCascadeVertexGraftOldLeaf v j := by
  induction v with
  | root T =>
    cases i with
    | inl i => exact Or.inr ⟨i, rfl⟩
    | inr i => exact Or.inl (congrArg Sum.inr (linearLeaf_unique _ i))
  | child v ih => exact ih i
  | left v ih =>
    cases i with
    | inl i =>
      rcases ih i with e | ⟨j,e⟩
      · exact Or.inl (congrArg Sum.inl e)
      · exact Or.inr ⟨.inl j, congrArg Sum.inl e⟩
    | inr i => exact Or.inr ⟨.inr i, rfl⟩
  | right v ih =>
    cases i with
    | inr i =>
      rcases ih i with e | ⟨j,e⟩
      · exact Or.inl (congrArg Sum.inr e)
      · exact Or.inr ⟨.inr j, congrArg Sum.inr e⟩
    | inl i => exact Or.inr ⟨.inl i, rfl⟩

def appendEquiv {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) :
    Option (SpinAddress T) ≃ SpinAddress (finiteCascadeVertexGraft v) :=
  Equiv.ofBijective (extendedAddress v) ⟨by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (fresh_ne_old v _ h).elim
    · exact (fresh_ne_old v _ h.symm).elim
    · exact congrArg some (oldLeaf_inj v h), by
    intro a
    rcases covers v a with h | ⟨j,h⟩
    · exact ⟨none, h.symm⟩
    · exact ⟨some j, h.symm⟩⟩

def appendTerminal {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree) :
    OriginalTree (k+1) where
  depth := G.depth
  tree := finiteCascadeVertexGraft v
  level := G.level
  schedule := G.schedule
  labels := ((finSuccEquiv' (Fin.last k)).trans (Equiv.optionCongr G.labels)).trans (appendEquiv v)

theorem appendTerminal_old {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree)
    (i : Fin k) : (appendTerminal G v).labels i.castSucc = finiteCascadeVertexGraftOldLeaf v (G.labels i) := by
  change extendedAddress v (Option.map G.labels ((finSuccEquiv' (Fin.last k)) i.castSucc)) = _
  rw [finSuccEquiv'_last_apply_castSucc]
  rfl

theorem appendTerminal_new {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree) :
    (appendTerminal G v).labels (Fin.last k) = finiteCascadeVertexGraftNewLeaf v := by
  change extendedAddress v (Option.map G.labels ((finSuccEquiv' (Fin.last k)) (Fin.last k))) = _
  rw [finSuccEquiv'_at]
  rfl

theorem appendTerminal_read {E S : Type} {k : ℕ} (G : OriginalTree k)
    (v : FiniteCascadeRecordVertex G.tree) (i : Fin k)
    (r : Records E S (appendTerminal G v).tree) :
    spinAt ((appendTerminal G v).labels i.castSucc) r =
      spinAt (G.labels i) (finiteCascadeGraftRecordExtract v r).1 ∧
    spinAt ((appendTerminal G v).labels (Fin.last k)) r = (finiteCascadeGraftRecordExtract v r).2 := by
  rw [appendTerminal_old, appendTerminal_new]
  exact ⟨finiteCascadeVertexGraftOldLeaf_spin v _ _, finiteCascadeVertexGraftNewLeaf_spin v _⟩

theorem appendTerminal_meets {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree)
    (i j : Fin k) :
    meetLevel (appendTerminal G v).level ((appendTerminal G v).labels i.castSucc)
      ((appendTerminal G v).labels j.castSucc) = meetLevel G.level (G.labels i) (G.labels j) := by
  rw [appendTerminal_old, appendTerminal_old]
  exact congrArg G.level (finiteCascadeVertexGraftOldLeaf_commonLevel v _ _)

end SKUpper.Marked
