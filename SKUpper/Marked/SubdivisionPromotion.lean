module
public import SKUpper.Marked.SubdivisionMeets
public import SKUpper.Marked.SubdivisionSchedule

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open SourceConstruction
variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)

def key : Fin (H.vertices+2) → ℕ := (pivot a.1).insertNth (Finset.univ.sup H.vertexKey + 1) H.vertexKey

theorem key_injective : Function.Injective (key H a) := by
  intro x y e
  by_cases hx : x = pivot a.1 <;> by_cases hy : y = pivot a.1
  · exact hx.trans hy.symm
  · subst x
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hy
    simp only [key,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at e
    have h := Finset.le_sup (f:=H.vertexKey) (Finset.mem_univ j)
    omega
  · subst y
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hx
    simp only [key,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at e
    have h := Finset.le_sup (f:=H.vertexKey) (Finset.mem_univ j)
    omega
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hx
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hy
    simp only [key,Fin.insertNth_apply_succAbove] at e
    exact congrArg (keep a.1) (H.vertexKeyInjective e)

def carry {v : ℕ} (i : Fin (v+1)) (m : HistoryMark v) : HistoryMark (v+1) :=
  ⟨m.name,m.rank,keep i m.vertex⟩

theorem carry_injective {v : ℕ} (i : Fin (v+1)) : Function.Injective (carry i) := by
  intro a b e
  cases a; cases b
  simp only [carry,HistoryMark.mk.injEq] at e ⊢
  exact ⟨e.1,e.2.1,Fin.succAbove_right_injective e.2.2⟩

local notation "S" => skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi

def history {G : OriginalTree k} (C : FieldContraction S G) : HistoryTree k where
  original := G
  vertices := H.vertices+1
  skeleton := S
  contraction := C
  vertexKey := key H a
  vertexKeyInjective := key_injective H a
  marks := H.marks.map (carry a.1)
  nextMark := H.nextMark
  marksNodup := H.marksNodup.map (carry_injective a.1)
  marksBelow := by
    rintro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact H.marksBelow p hp
  marksNamed := by
    rintro m hm n hn e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
    exact congrArg _ (H.marksNamed p hp z hz e)

def promotion {G : OriginalTree k} (C : FieldContraction S G) : Promotion H a where
  after := history H a lo hi C
  keep := {
    spin := id
    spin_injective := Function.injective_id
    vertex := keep a.1
    vertex_key := fun j => by
      change key H a (keep a.1 j) = H.vertexKey j
      simp only [key,keep,Fin.insertNth_apply_succAbove]
    point := point a.1 a.2
    point_injective := fun _ _ _ _ e => point_injective a.1 a.2 e
    keep_vertex := fun j => (point_vertex H.skeleton a.1 a.2 hi j).trans
      (Prod.ext rfl (level_keep H.skeleton a.1 a.2 j).symm)
    same_time := fun _ _ => rfl
    legality := fun _ => point_legal H.skeleton a.1 a.2 lo hi
    ancestry := fun b c _ _ => point_meet H.skeleton a.1 a.2 lo hi b c
    terminals := fun _ => rfl }
  inserted := pivot a.1
  position := (point_pivot a.1 a.2).trans (Prod.ext rfl (level_pivot H.skeleton a.1 a.2).symm)
  insertedFresh := Fin.ne_succAbove _
  parents := ⟨parent_pivot H.skeleton a.1,by
    change parent H.skeleton a.1 (keep a.1 a.1) = pivot a.1
    rw [parent_keep,ite_eq_left rfl]⟩
  otherParents := fun j hj => (parent_keep H.skeleton a.1 j).trans (ite_eq_right hj)
  vertices := fun j => (eq_or_ne j (pivot a.1)).elim Or.inr (fun h => Or.inl (Fin.exists_succAbove_eq h))
  degree := outgoing_pivot H.skeleton a.1 a.2 lo hi
  oldDegrees := outgoing_keep H.skeleton a.1 a.2 lo hi
  spin := fun _ => rfl
  nextMark := rfl
  marks := rfl

def NativeSplitContractionStatement : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val),
    Nonempty (FieldContraction (skeleton H.skeleton a.1 a.2 lo hi) (original H.original n a.2 l.le u))

def NativeSplitObservationsStatement : Prop :=
  RowPathCompositionStatement → ∀ (m k : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (G : OriginalTree k) (n : Fin G.depth) (q : Level) (l : G.level (n.val+1) < q) (u : q ≤ G.level n.val)
    (s : ℕ) (path : Fin s → Fin k) (mark : Fin s → Level),
    observedTreeLaw R (original G n q l.le u) path mark = observedTreeLaw R G path mark

set_option maxHeartbeats 2000000 in
theorem strictInteriorPromotion_of_nativeSplit (contract : NativeSplitContractionStatement)
    (obs : NativeSplitObservationsStatement) : StrictInteriorPromotionStatement := by
  intro k H a lo hi
  obtain ⟨n,l,u⟩ := exists_cut H.original.level (q:=a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from (H.skeleton.level _).property.1) lo)
  obtain ⟨C⟩ := contract k H a lo hi n l u
  refine ⟨promotion H a lo hi C,?_⟩
  intro glue m s R hR path mark
  change (observedTreeLaw R (original H.original n a.2 l.le u) (id ∘ path) mark).map id = _
  rw [MeasureTheory.Measure.map_id]
  exact obs glue m k R hR H.original n a.2 l u s path mark

end SKUpper.Subdivision
