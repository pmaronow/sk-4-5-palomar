module
public import SKUpper.Marked.GenealogySourceAssembly

@[expose] public section
noncomputable section
namespace SKUpper.SourceConstruction

def StructuralInteriorPromotionStatement : Prop :=
  ∀ (k : ℕ) (H : HistoryTree k) (a : TreeAddress H.vertices),
    H.skeleton.level (H.skeleton.parent a.1) < a.2 → a.2 < H.skeleton.level a.1 →
    Nonempty (Promotion H a)

theorem structuralInterior_of_marked (f : StrictInteriorPromotionStatement) : StructuralInteriorPromotionStatement :=
  fun k H a lo hi => (f k H a lo hi).elim fun P _ => ⟨P⟩

namespace Promotion

variable {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices}
    (P : Promotion H a) (B : AddressedAppend P.after)

def append : AddressedAppend H where
  arity := B.arity
  after := B.after
  first := B.first
  second := B.second
  distinct := B.distinct
  keep := {
    spin := B.keep.spin ∘ P.keep.spin
    spin_injective := B.keep.spin_injective.comp P.keep.spin_injective
    vertex := B.keep.vertex ∘ P.keep.vertex
    vertex_key := fun i => (B.keep.vertex_key _).trans (P.keep.vertex_key i)
    point := B.keep.point ∘ P.keep.point
    point_injective := fun u v hu hv he => P.keep.point_injective _ _ hu hv
      (B.keep.point_injective _ _ (P.keep.legality u hu) (P.keep.legality v hv) he)
    keep_vertex := fun i => (congrArg B.keep.point (P.keep.keep_vertex i)).trans (B.keep.keep_vertex _)
    same_time := fun u hu => (B.keep.same_time _ (P.keep.legality _ hu)).trans (P.keep.same_time u hu)
    legality := fun u hu => B.keep.legality _ (P.keep.legality u hu)
    ancestry := fun u v hu hv => (B.keep.ancestry _ _ (P.keep.legality _ hu) (P.keep.legality _ hv)).trans
      (P.keep.ancestry u v hu hv)
    terminals := fun i => (congrArg B.keep.vertex (P.keep.terminals i)).trans (B.keep.terminals _) }
  exhaustive := by
    intro i
    rcases B.exhaustive i with ⟨j,e⟩ | h | h
    · exact Or.inl ⟨j, (congrArg B.keep.spin (P.spin j)).trans e⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem freshExit {v t} (h : FreshExit B v t) : FreshExit (P.append B) v t := by
  refine ⟨fun j => h.1 (P.keep.spin j),?_⟩
  by_cases he : B.after.skeleton.level v = 1
  · simpa only [append,he,if_true] using h.2
  · have h' := h.2
    simp only [he,if_false] at h'
    change (if B.after.skeleton.level v = 1 then _ else _)
    rw [if_neg he]
    exact ⟨h'.1,h'.2.1,fun b hb => h'.2.2 _ (P.keep.legality b hb)⟩

theorem appendMarks {extra} (h : AppendMarks B extra) : AppendMarks (P.append B) extra := by
  refine ⟨h.1.trans (congrArg (· + 2) P.nextMark),?_⟩
  change B.after.marks = _
  rw [h.2,P.marks,List.map_map]
  rfl

theorem only {points : List (TreeAddress H.vertices)} {extra : List (Fin (B.after.vertices+1))}
    (ha : a ∈ points) (h : OnlyAppendVertices B (points.map P.keep.point) extra) :
    OnlyAppendVertices (P.append B) points extra := by
  intro v
  rcases h v with ⟨j,hj⟩ | ⟨b,hb,hl⟩ | ht
  · rcases P.vertices j with ⟨i,hi⟩ | hi
    · exact Or.inl ⟨i,(congrArg B.keep.vertex hi).trans hj⟩
    · subst j
      refine Or.inr (Or.inl ⟨a,ha,?_⟩)
      change B.keep.point (P.keep.point a) = _
      rw [P.position,B.keep.keep_vertex,hj]
      rfl
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact Or.inr (Or.inl ⟨c,hc,hl⟩)
  · exact Or.inr (Or.inr ht)

end Promotion

def choiceAt {v u : ℕ} (i : Fin (u+1)) : AddressChoice v → AddressChoice u
  | .inl _ => .inl i
  | .inr (_,w) => .inr (i,w)

theorem choiceAt_mark {u v n : ℕ} (i : Fin (u+1)) (b : AddressChoice v) (m : ℕ) (j : Fin (n+1)) :
    newChoiceMark m j (choiceAt i b) = newChoiceMark m j b := by
  cases b <;> rfl

theorem promoted_choice {k : ℕ} (D : Trial) (H : HistoryTree k) (b : AddressChoice H.vertices)
    (P : Promotion H (choiceAddress D H.skeleton b)) (hb : legalChoice D H.skeleton b) :
    choiceAddress D P.after.skeleton (choiceAt P.inserted b) = P.keep.point (choiceAddress D H.skeleton b) := by
  rw [P.position]
  cases b with
  | inl i => rfl
  | inr p =>
    obtain ⟨i,w⟩ := p
    have he := P.keep.same_time (choiceAddress D H.skeleton (.inr (i,w))) hb.2
    rw [P.position] at he
    exact Prod.ext rfl he.symm

theorem oldFreshInterior_of_structuralPromotion (promote : StructuralInteriorPromotionStatement) : OldFreshInteriorStatement := by
  intro D k H i b legal hn
  obtain ⟨hl,hr⟩ := strictInterior_of_legal_not_atVertex D H.skeleton b legal hn
  obtain ⟨P⟩ := promote k H _ hl hr
  let b' := choiceAt P.inserted b
  have eqp := promoted_choice D H b P legal
  let B := StructuralGraft.oldFreshAtVertex P.after P.inserted i b'
  obtain ⟨v,hv,first,exit,only,marks⟩ := StructuralGraft.oldFreshAtVertex_geometry
    P.after P.inserted D i b' (eqp.trans P.position)
  refine ⟨P.append B,v,?_,?_,P.freshExit B exit,?_,?_⟩
  · change B.keep.point (P.keep.point (choiceAddress D H.skeleton b)) = _
    exact (congrArg B.keep.point eqp.symm).trans hv
  · change B.first = B.keep.spin (P.keep.spin i)
    rw [P.spin i]
    exact first
  · apply P.only B (List.mem_singleton_self _)
    simpa only [List.map_cons,List.map_nil,← eqp, Promotion.append, B, b'] using only
  · apply P.appendMarks B
    simpa only [b',P.nextMark,choiceAt_mark, Promotion.append, B] using marks

theorem sameInterior_of_structuralPromotion (promote : StructuralInteriorPromotionStatement) : SameInteriorStatement := by
  intro D k H _ b legal hn
  obtain ⟨hl,hr⟩ := strictInterior_of_legal_not_atVertex D H.skeleton b legal hn
  obtain ⟨P⟩ := promote k H _ hl hr
  let b' := choiceAt P.inserted b
  have eqp := promoted_choice D H b P legal
  let B := StructuralGraft.sameAtVertex P.after P.inserted b'
  obtain ⟨v,hv,e₁,e₂,distinct,only,marks⟩ := StructuralGraft.sameAtVertex_geometry
    P.after P.inserted D b' (eqp.trans P.position)
  refine ⟨P.append B,v,?_,P.freshExit B e₁,P.freshExit B e₂,distinct,?_,?_⟩
  · exact (congrArg B.keep.point eqp.symm).trans hv
  · apply P.only B (List.mem_singleton_self _)
    simpa only [List.map_cons,List.map_nil,← eqp, Promotion.append, B, b'] using only
  · apply P.appendMarks B
    simpa only [b',P.nextMark,choiceAt_mark, Promotion.append, B] using marks

theorem oldFreshInterior_of_promotion (promote : StrictInteriorPromotionStatement) : OldFreshInteriorStatement :=
  oldFreshInterior_of_structuralPromotion (structuralInterior_of_marked promote)

theorem sameInterior_of_promotion (promote : StrictInteriorPromotionStatement) : SameInteriorStatement :=
  sameInterior_of_structuralPromotion (structuralInterior_of_marked promote)

end SKUpper.SourceConstruction
