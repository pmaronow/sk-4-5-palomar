module
public import SKUpper.Marked.PromotionAppend

@[expose] public section
noncomputable section
namespace SKUpper.SourceConstruction

namespace Promotion
variable {k : ℕ} {H : HistoryTree k} {a : TreeAddress H.vertices} (P : Promotion H a)

def imageChoice (D : Trial) : AddressChoice H.vertices → AddressChoice P.after.vertices
  | .inl i => .inl (P.keep.vertex i)
  | .inr (i,w) => .inr ((P.keep.point (i,freeQuantile D w)).1,w)

theorem imageChoice_address (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    choiceAddress D P.after.skeleton (P.imageChoice D b) = P.keep.point (choiceAddress D H.skeleton b) := by
  cases b with
  | inl i => exact (P.keep.keep_vertex i).symm
  | inr b =>
    obtain ⟨i,w⟩ := b
    exact Prod.ext rfl (P.keep.same_time _ hb.2).symm

theorem imageChoice_legal (D : Trial) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    legalChoice D P.after.skeleton (P.imageChoice D b) := by
  cases b with
  | inl i => trivial
  | inr b =>
    obtain ⟨i,w⟩ := b
    refine ⟨hb.1,?_⟩
    have h := P.keep.legality (choiceAddress D H.skeleton (.inr (i,w))) hb.2
    rw [← P.imageChoice_address D _ hb] at h
    exact h

theorem imageChoice_mark (D : Trial) {u : ℕ} (b : AddressChoice H.vertices) (n : ℕ) (v : Fin (u+1)) :
    newChoiceMark n v (P.imageChoice D b) = newChoiceMark n v b := by
  cases b <;> rfl

theorem imageChoice_atVertex (D : Trial) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hv : AtVertex D H.skeleton b) :
    AtVertex D P.after.skeleton (P.imageChoice D b) := by
  obtain ⟨v,hv⟩ := hv
  exact ⟨P.keep.vertex v, (P.imageChoice_address D b hb).trans
    ((congrArg P.keep.point hv).trans (P.keep.keep_vertex v))⟩

theorem separate_of_after (D : Trial) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c)
    (ha : a ∈ [choiceAddress D H.skeleton b, choiceAddress D H.skeleton c])
    {B : AddressedAppend P.after}
    (h : SeparateGeometry D P.after (P.imageChoice D b) (P.imageChoice D c) B) :
    SeparateGeometry D H b c (P.append B) := by
  obtain ⟨v,w,hv,hw,ef,es,ds,ho,hm⟩ := h
  have eb := P.imageChoice_address D b hb
  have ec := P.imageChoice_address D c hc
  refine ⟨v,w,(congrArg B.keep.point eb.symm).trans hv,(congrArg B.keep.point ec.symm).trans hw,
    P.freshExit B ef,P.freshExit B es,ds,P.only B ha ?_,P.appendMarks B ?_⟩
  · simpa only [List.map_cons,List.map_nil, ← eb, ← ec, Promotion.append] using ho
  · rw [P.nextMark, P.imageChoice_mark, P.imageChoice_mark] at hm
    exact hm
end Promotion

private theorem separate_at_vertices {k : ℕ} (D : Trial) (H : HistoryTree k)
    (b c : AddressChoice H.vertices) (hb : AtVertex D H.skeleton b) (hc : AtVertex D H.skeleton c) :
    ∃ B, SeparateGeometry D H b c B := by
  obtain ⟨i,ei⟩ := hb
  obtain ⟨j,ej⟩ := hc
  exact ⟨_,StructuralGraft.separateAtVertices_geometry H i D j b c ei ej⟩

private theorem separate_first_at_vertex (promote : StructuralInteriorPromotionStatement)
    {k : ℕ} (D : Trial) (H : HistoryTree k) (b c : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) (hv : AtVertex D H.skeleton b) :
    ∃ B, SeparateGeometry D H b c B := by
  by_cases hv' : AtVertex D H.skeleton c
  · exact separate_at_vertices D H b c hv hv'
  obtain ⟨hl,hr⟩ := strictInterior_of_legal_not_atVertex D H.skeleton c hc hv'
  obtain ⟨P⟩ := promote k H _ hl hr
  obtain ⟨B,hB⟩ := separate_at_vertices D P.after (P.imageChoice D b) (P.imageChoice D c)
    (P.imageChoice_atVertex D b hb hv) ⟨P.inserted,(P.imageChoice_address D c hc).trans P.position⟩
  exact ⟨_,P.separate_of_after D b c hb hc (by simp) hB⟩

theorem separateInterior_of_structuralPromotion (promote : StructuralInteriorPromotionStatement) : SeparateInteriorStatement := by
  intro D k H _ b c hb hc _
  by_cases hv : AtVertex D H.skeleton b
  · exact separate_first_at_vertex promote D H b c hb hc hv
  obtain ⟨hl,hr⟩ := strictInterior_of_legal_not_atVertex D H.skeleton b hb hv
  obtain ⟨P⟩ := promote k H _ hl hr
  obtain ⟨B,hB⟩ := separate_first_at_vertex promote D P.after (P.imageChoice D b) (P.imageChoice D c)
    (P.imageChoice_legal D b hb) (P.imageChoice_legal D c hc)
    ⟨P.inserted,(P.imageChoice_address D b hb).trans P.position⟩
  exact ⟨_,P.separate_of_after D b c hb hc (by simp) hB⟩

theorem separateInterior_of_promotion (promote : StrictInteriorPromotionStatement) : SeparateInteriorStatement :=
  separateInterior_of_structuralPromotion (structuralInterior_of_marked promote)

theorem sourceGeometry_of_promotion_future (promote : StrictInteriorPromotionStatement)
    (future : StrictFutureStatement) (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A :=
  sourceGeometry_of_remaining (oldFreshInterior_of_promotion promote) (separateInterior_of_promotion promote)
    (sameInterior_of_promotion promote) future D H hk

end SKUpper.SourceConstruction
