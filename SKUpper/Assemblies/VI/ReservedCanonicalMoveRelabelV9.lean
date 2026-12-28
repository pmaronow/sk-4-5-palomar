module
public import SKUpper.Assemblies.VI.ReservedAppendTwoOnOldRelabelV9
public import SKUpper.Assemblies.VI.ReservedAppendFutureRelabelV9

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem reservedLegalChoice_addressV9 {u k : ℕ} (D : Trial) (T : MarkedSkeleton u k)
    (b : AddressChoice u) (h : legalChoice D T b) : legalAddress T (choiceAddress D T b) := by
  rcases b with i|⟨i,w⟩
  · exact Or.inl rfl
  · exact h.2

theorem onlyAppendVertices_repeatSiteV9 {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {a : TreeAddress H.vertices} {extra : List (Fin (A.after.vertices+1))}
    (h : OnlyAppendVertices A [a] extra) : OnlyAppendVertices A [a,a] extra := by
  intro i
  rcases h i with hl | ⟨b,hb,hl⟩ | hh
  · exact Or.inl hl
  · exact Or.inr (Or.inl ⟨b,List.mem_cons_of_mem _ hb,hl⟩)
  · exact Or.inr (Or.inr hh)

def reservedCanonicalSeparateRelabelV9 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (b c : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) (hc : legalChoice D H.skeleton c) :
    ReservedAppendRelabelV8 R (F.separate b c) (G.separate (R.rankEquiv b) (R.rankEquiv c)) := by
  let A := F.separate b c
  let B := G.separate (R.rankEquiv b) (R.rankEquiv c)
  let a := choiceAddress D H.skeleton b
  let d := choiceAddress D H.skeleton c
  have left := hF.2.2.1 b c hb hc
  have right := hG.2.2.1 (R.rankEquiv b) (R.rankEquiv c) ((R.legal_rank_iff D b).2 hb) ((R.legal_rank_iff D c).2 hc)
  let u := left.choose
  let v := left.choose_spec.choose
  let u' := right.choose
  let v' := right.choose_spec.choose
  obtain ⟨hu,hv,firstA,secondA,distinctA,coverA,_⟩ := left.choose_spec.choose_spec
  obtain ⟨hu',hv',firstB,secondB,distinctB,coverB,_⟩ := right.choose_spec.choose_spec
  have atB₀ := R.address_choice D b
  have atB₁ := R.address_choice D c
  change R.address a = choiceAddress D J.skeleton (R.rankEquiv b) at atB₀
  change R.address d = choiceAddress D J.skeleton (R.rankEquiv c) at atB₁
  exact reservedTwoOldSiteRelabelV9 R A B a d (reservedLegalChoice_addressV9 D H.skeleton b hb)
    (reservedLegalChoice_addressV9 D H.skeleton c hc) u v u' v' hu hv
    (by rw [atB₀]; exact hu') (by rw [atB₁]; exact hv')
    firstA secondA firstB secondB distinctA distinctB coverA
    (by rw [atB₀,atB₁]; exact coverB)

def reservedCanonicalSameRelabelV9 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    ReservedAppendRelabelV8 R (F.same b) (G.same (R.rankEquiv b)) := by
  let A := F.same b
  let B := G.same (R.rankEquiv b)
  let a := choiceAddress D H.skeleton b
  have ha := reservedLegalChoice_addressV9 D H.skeleton b hb
  have left := hF.2.2.2.1 b hb
  have right := hG.2.2.2.1 (R.rankEquiv b) ((R.legal_rank_iff D b).2 hb)
  let u := left.choose
  let v := right.choose
  obtain ⟨hu,firstA,secondA,distinctA,coverA,_⟩ := left.choose_spec
  obtain ⟨hv,firstB,secondB,distinctB,coverB,_⟩ := right.choose_spec
  have atB := R.address_choice D b
  change R.address a = choiceAddress D J.skeleton (R.rankEquiv b) at atB
  have hv' : Located B (R.address a) v := by rw [atB]; exact hv
  exact reservedTwoOldSiteRelabelV9 R A B a a ha ha u u v v hu hu hv' hv' firstA secondA firstB secondB
    distinctA distinctB (onlyAppendVertices_repeatSiteV9 coverA)
    (by rw [atB]; exact onlyAppendVertices_repeatSiteV9 coverB)

def reservedCanonicalMoveRelabelV9 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (u : WithinMove H.vertices k) (hu : ReservedMoveLegalV4 D H u) :
    ReservedAppendRelabelV8 R (u.apply F) ((u.mapNamesV6 R.spin R.rankEquiv).apply G) := by
  cases u with
  | oldPair i j ne => exact reservedCanonicalOldPairRelabelV8 R F G hF hG i j ne
  | oldFresh i b => exact reservedCanonicalOldFreshRelabelV8 R F G hF hG i b hu
  | separate b c => exact reservedCanonicalSeparateRelabelV9 R F G hF hG b c hu.1 hu.2
  | same b => exact reservedCanonicalSameRelabelV9 R F G hF hG b hu
  | branch b w => exact reservedCanonicalFutureRelabelV9 R F G hF hG b w hu.1 hu.2.1 hu.2.2

end SKUpper
