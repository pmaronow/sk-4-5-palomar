module
public import SKUpper.Assemblies.VI.ReservedAppendOldPairRelabelV8

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

namespace ReservedSkeletonRelabelV7

variable {u v k l : ℕ} {T : MarkedSkeleton u k} {U : MarkedSkeleton v l}
  (R : ReservedSkeletonRelabelV7 T U)

theorem address_choice (D : Trial) (b : AddressChoice u) :
    R.address (choiceAddress D T b) = choiceAddress D U (R.rankEquiv b) := by
  rcases b with i | ⟨i,w⟩
  · exact R.address_vertex_eq i
  · rfl

theorem legal_rank_iff (D : Trial) (b : AddressChoice u) :
    legalChoice D U (R.rankEquiv b) ↔ legalChoice D T b := by
  rcases b with i | ⟨i,w⟩
  · exact Iff.rfl
  · change (_ ∧ legalAddress U (R.address (i,freeQuantile D w))) ↔
      (_ ∧ legalAddress T (i,freeQuantile D w))
    rw [R.legal_address_iff, Equiv.refl_apply]

end ReservedSkeletonRelabelV7

theorem reservedLocated_levelV8 {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {a : TreeAddress H.vertices} {i : Fin (A.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hi : Located A a i) : A.after.skeleton.level i = a.2 := by
  have h := A.keep.same_time a ha
  rw [show A.keep.point a = (i,A.after.skeleton.level i) from hi] at h
  exact h

def reservedAppendOneFreshLabelsV8 {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {i : Fin k} (hi : A.first = A.keep.spin i) (fresh : ∀ j, A.keep.spin j ≠ A.second) :
    Fin k ⊕ Unit ≃ Fin A.arity :=
  Equiv.ofBijective (Sum.elim A.keep.spin (fun _ => A.second)) ⟨by
    intro x y same
    rcases x with x|⟨⟩ <;> rcases y with y|⟨⟩
    · exact congrArg Sum.inl (A.keep.spin_injective same)
    · exact (fresh x same).elim
    · exact (fresh y same.symm).elim
    · rfl, by
    intro j
    rcases A.exhaustive j with ⟨x,h⟩ | h | h
    · exact ⟨.inl x,h⟩
    · exact ⟨.inl i,hi.symm.trans h.symm⟩
    · exact ⟨.inr (),h.symm⟩⟩

def reservedCanonicalOldFreshRelabelV8 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (i : Fin k) (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b) :
    ReservedAppendRelabelV8 R (F.oldFresh i b) (G.oldFresh (R.spin i) (R.rankEquiv b)) := by
  let A := F.oldFresh i b
  let B := G.oldFresh (R.spin i) (R.rankEquiv b)
  let a := choiceAddress D H.skeleton b
  have ha : legalAddress H.skeleton a := by
    rcases b with j | ⟨j,w⟩
    · exact Or.inl rfl
    · exact hb.2
  have attA := hF.2.1 i b hb
  let u := attA.choose
  obtain ⟨hu,a0,hexA,aCover,_⟩ := attA.choose_spec
  have attB := hG.2.1 (R.spin i) (R.rankEquiv b) ((R.legal_rank_iff D b).2 hb)
  let v := attB.choose
  obtain ⟨hv,b0,hexB,bCover,_⟩ := attB.choose_spec
  change Located A a u at hu
  change A.first = A.keep.spin i at a0
  change FreshExit A u A.second at hexA
  change Located B (choiceAddress D J.skeleton (R.rankEquiv b)) v at hv
  rw [← R.address_choice D b] at hv
  change B.first = B.keep.spin (R.spin i) at b0
  change FreshExit B v B.second at hexB
  let eA := reservedAppendOneFreshLabelsV8 A a0 hexA.1
  let eB := reservedAppendOneFreshLabelsV8 B b0 hexB.1
  let spin := eA.symm.trans ((R.spin.sumCongr (Equiv.refl Unit)).trans eB)
  have old (j : Fin k) : spin (A.keep.spin j) = B.keep.spin (R.spin j) := by
    change spin (eA (.inl j)) = eB (.inl (R.spin j))
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have new : spin A.second = B.second := by
    change spin (eA (.inr ())) = eB (.inr ())
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have slot {L : ReservedAppendVertexCoverV8 R A B}
      (outsideLevel : ∀ n, A.after.skeleton.level (L.leftOutside n) = B.after.skeleton.level (L.rightOutside n))
      (outsideParent : ∀ n, L.Rel (A.after.skeleton.parent (L.leftOutside n))
        (B.after.skeleton.parent (L.rightOutside n)))
      (last : L.Rel (A.after.skeleton.terminal A.second) (B.after.skeleton.terminal B.second)) :
      ReservedAppendRelabelV8 R A B := by
    have terms (t : Fin A.arity) :
        L.Rel (A.after.skeleton.terminal t) (B.after.skeleton.terminal (spin t)) := by
      obtain ⟨j,rfl⟩ := eA.surjective t
      rcases j with j | ⟨⟩
      · change L.Rel (A.after.skeleton.terminal (A.keep.spin j))
          (B.after.skeleton.terminal (spin (A.keep.spin j)))
        rw [old, ← A.keep.terminals, ← B.keep.terminals]
        simpa only [R.terminal] using L.kept (H.skeleton.terminal j)
      · change L.Rel (A.after.skeleton.terminal A.second) (B.after.skeleton.terminal (spin A.second))
        rw [new]
        exact last
    refine ⟨L.relabel spin outsideLevel outsideParent terms, ?_, old, ?_, new⟩
    · exact fun j => L.vertices_of_rel (L.kept j)
    · change spin A.first = B.first
      rw [a0,b0,old]
  have htimeA := reservedLocated_levelV8 ha hu
  have htimeB := reservedLocated_levelV8 ((R.legal_address_iff a).2 ha) hv
  have sitesLegal : ∀ c ∈ [a], legalAddress H.skeleton c := by simpa using ha
  have sitesLeft : ∀ c ∈ [a], ∃ j, Located A c j := by simpa using ⟨u, hu⟩
  have sitesRight : ∀ c ∈ [a], ∃ j, Located B (R.address c) j := by simpa using ⟨v, hv⟩
  have leftCover : OnlyAppendVertices A [a] [A.after.skeleton.terminal A.second] := aCover
  have rightCover : OnlyAppendVertices B [R.address a] [B.after.skeleton.terminal B.second] := by
    rw [R.address_choice]
    exact bCover
  by_cases endField : a.2 = 1
  · have ha1 : A.after.skeleton.level u = 1 := htimeA.trans endField
    have hb1 : B.after.skeleton.level v = 1 := htimeB.trans endField
    have hAu := hexA.2
    have hBv := hexB.2
    rw [ite_eq_left ha1] at hAu
    rw [ite_eq_left hb1] at hBv
    let L : ReservedAppendVertexCoverV8 R A B :=
      { sites := [a]
        legal := sitesLegal
        leftSite := sitesLeft
        rightSite := sitesRight
        count := 0
        leftOutside := ⟨Fin.elim0,by intro n; exact n.elim0⟩
        rightOutside := ⟨Fin.elim0,by intro n; exact n.elim0⟩
        leftOff := fun n => n.elim0
        rightOff := fun n => n.elim0
        leftCover := by
          intro j
          rcases leftCover j with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have eq : j = u := (List.mem_singleton.mp h).trans hAu
            exact Or.inr (Or.inl ⟨a,List.mem_singleton_self _,eq.symm ▸ hu⟩)
        rightCover := by
          intro j
          rcases rightCover j with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · have eq : j = v := (List.mem_singleton.mp h).trans hBv
            exact Or.inr (Or.inl ⟨R.address a,List.mem_singleton_self _,eq.symm ▸ hv⟩) }
    apply slot (L := L) (fun n => n.elim0) (fun n => n.elim0)
    exact Or.inl ⟨a,ha,hAu.symm ▸ hu,hBv.symm ▸ hv⟩
  · have ha1 : A.after.skeleton.level u ≠ 1 := htimeA ▸ endField
    have hb1 : B.after.skeleton.level v ≠ 1 := htimeB ▸ endField
    have hAu := hexA.2
    have hBv := hexB.2
    rw [ite_eq_right ha1] at hAu
    rw [ite_eq_right hb1] at hBv
    let L : ReservedAppendVertexCoverV8 R A B :=
      { sites := [a]
        legal := sitesLegal
        leftSite := sitesLeft
        rightSite := sitesRight
        count := 1
        leftOutside := ⟨fun _ => A.after.skeleton.terminal A.second,fun {x y} _ => Subsingleton.elim x y⟩
        rightOutside := ⟨fun _ => B.after.skeleton.terminal B.second,fun {x y} _ => Subsingleton.elim x y⟩
        leftOff := fun _ => hAu.2.2
        rightOff := fun _ => hBv.2.2
        leftCover := by
          change OnlyAppendVertices A [a] [A.after.skeleton.terminal A.second]
          exact leftCover
        rightCover := by
          change OnlyAppendVertices B [R.address a] [B.after.skeleton.terminal B.second]
          exact rightCover }
    apply slot (L := L) (fun _ => (A.after.skeleton.ends A.second).trans
      (B.after.skeleton.ends B.second).symm) (fun _ => ?_)
    · exact Or.inr ⟨0,rfl,rfl⟩
    · have parentA : A.after.skeleton.parent (A.after.skeleton.terminal A.second) = u := hAu.2.1
      have parentB : B.after.skeleton.parent (B.after.skeleton.terminal B.second) = v := hBv.2.1
      exact Or.inl ⟨a,ha,parentA.symm ▸ hu,parentB.symm ▸ hv⟩

end SKUpper
