module
public import SKUpper.Marked.SourceBinding

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace SKUpper.Marked

structure CreationPartition {Y : Type} [MeasurableSpace Y] (occupied : Set Y) (n : ℕ) where
  assign : Y → Option (Fin n)
  measurable_fiber : ∀ i : Fin n, MeasurableSet {y | assign y = some i}
  covers : ∀ y, (∃ i, assign y = some i) ↔ y ∈ occupied

namespace CreationPartition
variable {Y : Type} [MeasurableSpace Y] {S : Set Y} {n : ℕ} (C : CreationPartition S n)

def piece (i : Fin n) := {y | C.assign y = some i}

theorem measurable_piece (i : Fin n) : MeasurableSet (C.piece i) :=
  C.measurable_fiber i

theorem disjoint_piece {i j : Fin n} (h : i ≠ j) : Disjoint (C.piece i) (C.piece j) :=
  Set.disjoint_left.mpr (fun _ hi hj => h (Option.some.inj (hi.symm.trans hj)))

theorem covers_set : (⋃ i, C.piece i) = S := by
  ext y
  exact Set.mem_iUnion.trans (C.covers y)

theorem pieces_integral (μ : Measure Y) (F : Y → ℝ) (hF : IntegrableOn F S μ) :
    (∫ y in S, F y ∂μ) = ∑ i, ∫ y in C.piece i, F y ∂μ := by
  calc
    _ = ∫ y in ⋃ i, C.piece i, F y ∂μ := congrArg (fun s => ∫ y in s, F y ∂μ) C.covers_set.symm
    _ = _ := integral_iUnion_fintype C.measurable_piece (fun _ _ h => C.disjoint_piece h)
      (fun i => hF.mono_set (fun y hy => (C.covers y).1 ⟨i,hy⟩))

theorem empty_cover (C : CreationPartition S 0) : S = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨i,_⟩ := (C.covers y).2 hy
  exact i.elim0
end CreationPartition

end SKUpper.Marked
