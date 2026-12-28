module
public import SKUpper.Marked.GenealogySourceLeaves
public import SKUpper.Marked.GenealogyIndependent
public import SKUpper.Marked.GenealogyRankMarks
public import SKUpper.Marked.Reuse

public section
noncomputable section
namespace SKUpper
namespace SourceConstruction

theorem strictInterior_of_legal_not_atVertex {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (b : AddressChoice v) (h : legalChoice D T b) (hn : ¬ AtVertex D T b) :
    let a := choiceAddress D T b
    T.level (T.parent a.1) < a.2 ∧ a.2 < T.level a.1 := by
  cases b with
  | inl i => exact (hn ⟨i,rfl⟩).elim
  | inr b =>
    obtain ⟨i,w⟩ := b
    have h' : legalAddress T (i, freeQuantile D w) := h.2
    rcases h' with he | hp
    · exact (hn ⟨i, Prod.ext rfl he⟩).elim
    · exact hp

theorem sourceGeometry_of_remaining (hOld : OldFreshInteriorStatement)
    (hSep : SeparateInteriorStatement) (hSame : SameInteriorStatement) (hFuture : StrictFutureStatement)
    (D : Trial) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ∃ A : AddressedSource D H, CanonicalAppendGeometry A := by
  classical
  let legal := legalChoice D H.skeleton
  let fallback := StructuralGraft.oldFresh H 0 ⟨0,hk⟩
  let F : (a : Fin k) → (b : AddressChoice H.vertices) →
      {B : AddressedAppend H // legal b → OldFreshGeometry D H a b B} := by
    intro a b
    by_cases h : legal b
    · have hex : ∃ B, OldFreshGeometry D H a b B := by
        by_cases hv : AtVertex D H.skeleton b
        · obtain ⟨i, hi⟩ := hv
          exact ⟨StructuralGraft.oldFreshAtVertex H i a b,
            StructuralGraft.oldFreshAtVertex_geometry H i D a b hi⟩
        · exact hOld D k H a b h hv
      exact ⟨hex.choose,fun _ => hex.choose_spec⟩
    · exact ⟨fallback,fun hb => (h hb).elim⟩
  let S : (b c : AddressChoice H.vertices) →
      {B : AddressedAppend H // legal b → legal c → SeparateGeometry D H b c B} := by
    intro b c
    by_cases h : legal b ∧ legal c
    · have hex : ∃ B, SeparateGeometry D H b c B := by
        by_cases hv : AtVertex D H.skeleton b ∧ AtVertex D H.skeleton c
        · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hv
          exact ⟨StructuralGraft.separateAtVertices H i j b c,
            StructuralGraft.separateAtVertices_geometry H i D j b c hi hj⟩
        · exact hSep D k H hk b c h.1 h.2 hv
      exact ⟨hex.choose,fun _ _ => hex.choose_spec⟩
    · exact ⟨fallback,fun hb hc => (h ⟨hb,hc⟩).elim⟩
  let C : (b : AddressChoice H.vertices) →
      {B : AddressedAppend H // legal b → SameGeometry D H b B} := by
    intro b
    by_cases h : legal b
    · have hex : ∃ B, SameGeometry D H b B := by
        by_cases hv : AtVertex D H.skeleton b
        · obtain ⟨i,hi⟩ := hv
          exact ⟨StructuralGraft.sameAtVertex H i b,StructuralGraft.sameAtVertex_geometry H i D b hi⟩
        · exact hSame D k H hk b h hv
      exact ⟨hex.choose,fun _ => hex.choose_spec⟩
    · exact ⟨fallback,fun hb => (h hb).elim⟩
  let B : (b : AddressChoice H.vertices) → (w : ℝ) →
      {B : AddressedAppend H // legal b → w ∈ Set.Ioo 0 (1-D.s) →
        (choiceAddress D H.skeleton b).2 < freeQuantile D w → FutureGeometry D H b w B} := by
    intro b w
    by_cases h : legal b ∧ w ∈ Set.Ioo 0 (1-D.s) ∧
        (choiceAddress D H.skeleton b).2 < freeQuantile D w
    · have hex := hFuture D k H hk b w h.1 h.2.1 h.2.2
      exact ⟨hex.choose,fun _ _ _ => hex.choose_spec⟩
    · exact ⟨fallback,fun hb hw ht => (h ⟨hb,hw,ht⟩).elim⟩
  exact ⟨{
    oldPair := Marked.reusePair H
    oldFresh := fun a b => (F a b).val
    separate := fun b c => (S b c).val
    same := fun b => (C b).val
    branch := fun b w => (B b w).val
    independent := independentPairHistory D
  }, Marked.reusePair_geometry H, (fun a b => (F a b).property), (fun b c => (S b c).property),
    (fun b => (C b).property), (fun b w => (B b w).property), (fun w _ => independentPairGeometry D w)⟩

end SourceConstruction
end SKUpper
