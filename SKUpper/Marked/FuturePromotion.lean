module
public import SKUpper.Marked.FutureExit

@[expose] public section
noncomputable section
namespace SKUpper.SourceConstruction

theorem Promotion.future_of_after {k : ℕ} {H : HistoryTree k} (D : Trial)
    (b : AddressChoice H.vertices) (w : ℝ) (hb : legalChoice D H.skeleton b)
    (P : Promotion H (choiceAddress D H.skeleton b)) {B : AddressedAppend P.after}
    (h : FutureGeometry D P.after (P.imageChoice D b) w B) : FutureGeometry D H b w (P.append B) := by
  obtain ⟨v,z,hv,ho,ht,hn,hp,e₁,e₂,ed,only,hm⟩ := h
  have eb := P.imageChoice_address D b hb
  refine ⟨v,z,(congrArg B.keep.point eb.symm).trans hv,fun a ha => ho _ (P.keep.legality _ ha),ht,hn,hp,
    P.freshExit B e₁,P.freshExit B e₂,ed,P.only B (List.mem_singleton_self _) ?_,P.appendMarks B ?_⟩
  · simpa only [List.map_cons,List.map_nil, ← eb, Promotion.append] using only
  · rw [P.nextMark,P.imageChoice_mark] at hm
    exact hm

theorem strictFuture_of_structuralPromotion (promote : StructuralInteriorPromotionStatement) : StrictFutureStatement := by
  intro D k H _ b w hb _ ht
  by_cases hv : AtVertex D H.skeleton b
  · obtain ⟨i,hi⟩ := hv
    rw [hi] at ht
    obtain ⟨S⟩ := futureStem_of_structuralPromotion promote H i (freeQuantile D w) ht
    exact S.geometry D b w hi rfl
  obtain ⟨hl,hr⟩ := strictInterior_of_legal_not_atVertex D H.skeleton b hb hv
  obtain ⟨P⟩ := promote k H _ hl hr
  have hlaw : legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
    cases b with
    | inl i => exact Or.inl rfl
    | inr p => exact hb.2
  have he := P.keep.same_time _ hlaw
  rw [P.position] at he
  obtain ⟨S⟩ := futureStem_of_structuralPromotion promote P.after P.inserted (freeQuantile D w) (lt_of_eq_of_lt he ht)
  obtain ⟨B,hB⟩ := S.geometry D (P.imageChoice D b) w ((P.imageChoice_address D b hb).trans P.position) rfl
  exact ⟨_,P.future_of_after D b w hb hB⟩

theorem strictFuture_of_promotion (promote : StrictInteriorPromotionStatement) : StrictFutureStatement :=
  strictFuture_of_structuralPromotion (structuralInterior_of_marked promote)

theorem sourceGeometry_of_promotion (promote : StrictInteriorPromotionStatement)
    (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A :=
  sourceGeometry_of_promotion_future promote (strictFuture_of_promotion promote) D H hk

end SKUpper.SourceConstruction
