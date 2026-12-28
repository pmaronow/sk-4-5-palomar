module
public import SKUpper.Assemblies.VI.ReservedAppendCandidateCoverV9

@[expose] public section
noncomputable section
namespace SKUpper

def reservedAppendTwoFreshLabelsV9 {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (fresh₀ : ∀ j, A.keep.spin j ≠ A.first) (fresh₁ : ∀ j, A.keep.spin j ≠ A.second) :
    Fin k ⊕ Bool ≃ Fin A.arity :=
  Equiv.ofBijective (Sum.elim A.keep.spin (fun b => if b then A.second else A.first)) ⟨by
    intro x y same
    rcases x with x|(x|x) <;> rcases y with y|(y|y)
    · exact congrArg Sum.inl (A.keep.spin_injective same)
    · exact (fresh₀ x same).elim
    · exact (fresh₁ x same).elim
    · exact (fresh₀ y same.symm).elim
    · rfl
    · exact (A.distinct same).elim
    · exact (fresh₁ y same.symm).elim
    · exact (A.distinct same.symm).elim
    · rfl, by
    intro j
    rcases A.exhaustive j with ⟨x,h⟩ | h | h
    · exact ⟨.inl x,h⟩
    · exact ⟨.inr false,h.symm⟩
    · exact ⟨.inr true,h.symm⟩⟩

def ReservedAppendCandidateCoverV9.twoFreshRelabel {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
    (S : ReservedAppendCandidateCoverV9 R A B)
    (freshA₀ : ∀ j, A.keep.spin j ≠ A.first) (freshA₁ : ∀ j, A.keep.spin j ≠ A.second)
    (freshB₀ : ∀ j, B.keep.spin j ≠ B.first) (freshB₁ : ∀ j, B.keep.spin j ≠ B.second)
    (outsideLevel : ∀ n, OutsideOld A (S.leftExtra n) →
      A.after.skeleton.level (S.leftExtra n) = B.after.skeleton.level (S.rightExtra n))
    (outsideParent : ∀ n, OutsideOld A (S.leftExtra n) → S.Rel (A.after.skeleton.parent (S.leftExtra n))
      (B.after.skeleton.parent (S.rightExtra n)))
    (terminal₀ : S.Rel (A.after.skeleton.terminal A.first) (B.after.skeleton.terminal B.first))
    (terminal₁ : S.Rel (A.after.skeleton.terminal A.second) (B.after.skeleton.terminal B.second)) :
    ReservedAppendRelabelV8 R A B := by
  let eA := reservedAppendTwoFreshLabelsV9 A freshA₀ freshA₁
  let eB := reservedAppendTwoFreshLabelsV9 B freshB₀ freshB₁
  let spin := eA.symm.trans ((R.spin.sumCongr (Equiv.refl Bool)).trans eB)
  have old (j : Fin k) : spin (A.keep.spin j) = B.keep.spin (R.spin j) := by
    change spin (eA (.inl j)) = eB (.inl (R.spin j))
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have first : spin A.first = B.first := by
    change spin (eA (.inr false)) = eB (.inr false)
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have second : spin A.second = B.second := by
    change spin (eA (.inr true)) = eB (.inr true)
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have terms (t : Fin A.arity) :
      S.Rel (A.after.skeleton.terminal t) (B.after.skeleton.terminal (spin t)) := by
    obtain ⟨j,rfl⟩ := eA.surjective t
    rcases j with j | (_|_)
    · change S.Rel (A.after.skeleton.terminal (A.keep.spin j))
        (B.after.skeleton.terminal (spin (A.keep.spin j)))
      rw [old, ← A.keep.terminals, ← B.keep.terminals, ← R.terminal]
      refine Or.inl ⟨(H.skeleton.terminal j,H.skeleton.level (H.skeleton.terminal j)),
        Or.inl rfl, A.keep.keep_vertex _, ?_⟩
      rw [R.address_vertex_eq]
      exact B.keep.keep_vertex _
    · change S.Rel (A.after.skeleton.terminal A.first) (B.after.skeleton.terminal (spin A.first))
      rw [first]
      exact terminal₀
    · change S.Rel (A.after.skeleton.terminal A.second) (B.after.skeleton.terminal (spin A.second))
      rw [second]
      exact terminal₁
  refine ⟨S.relabel spin outsideLevel outsideParent terms,?_,old,first,second⟩
  intro i
  exact S.reduced.vertices_of_rel (S.reduced.kept i)

end SKUpper
