module
public import SKUpper.Definitions.MarkedHistory

@[expose] public section
noncomputable section
namespace SKUpper.Marked
open SKUpper

def reusePair {k : ℕ} (H : HistoryTree k) (i j : Fin k) (h : i ≠ j) : AddressedAppend H where
  arity := k
  after := { H with nextMark := H.nextMark + 2
                    marksBelow := fun m hm => Nat.lt_trans (H.marksBelow m hm) (by omega) }
  keep := {
    spin := id
    spin_injective := Function.injective_id
    vertex := id
    vertex_key := fun _ => rfl
    point := id
    point_injective := fun _ _ _ _ e => e
    keep_vertex := fun _ => rfl
    same_time := fun _ _ => rfl
    legality := fun _ h => h
    ancestry := fun _ _ _ _ => rfl
    terminals := fun _ => rfl }
  first := i
  second := j
  distinct := h
  exhaustive := fun a => Or.inl ⟨a,rfl⟩

theorem reusePair_geometry {k : ℕ} (H : HistoryTree k) (i j : Fin k) (h : i ≠ j) :
    let B := reusePair H i j h
    B.first = B.keep.spin i ∧ B.second = B.keep.spin j ∧
    OnlyAppendVertices B [] [] ∧ AppendMarks B [] := by
  refine ⟨rfl, rfl, fun a => Or.inl ⟨a,rfl⟩, rfl, ?_⟩
  simp [reusePair]
  exact (List.append_nil _).symm

def keepTwice {i j k : ℕ} {H : HistoryTree i} {J : HistoryTree j} {K : HistoryTree k}
    (A : KeepsHistory H J) (B : KeepsHistory J K) : KeepsHistory H K where
  spin := B.spin ∘ A.spin
  spin_injective := B.spin_injective.comp A.spin_injective
  vertex := B.vertex ∘ A.vertex
  vertex_key := fun i => (B.vertex_key _).trans (A.vertex_key i)
  point := B.point ∘ A.point
  point_injective := fun a b ha hb eq => A.point_injective a b ha hb
    (B.point_injective _ _ (A.legality a ha) (A.legality b hb) eq)
  keep_vertex := fun i => by simp [Function.comp_apply, A.keep_vertex, B.keep_vertex]
  same_time := fun a ha => (B.same_time _ (A.legality a ha)).trans (A.same_time a ha)
  legality := fun a ha => B.legality _ (A.legality a ha)
  ancestry := fun a b ha hb => (B.ancestry _ _ (A.legality a ha) (A.legality b hb)).trans
    (A.ancestry a b ha hb)
  terminals := fun i => by simp [Function.comp_apply, A.terminals, B.terminals]

end SKUpper.Marked
