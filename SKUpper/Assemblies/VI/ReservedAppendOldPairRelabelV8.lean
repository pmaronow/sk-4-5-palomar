module
public import SKUpper.Assemblies.VI.ReservedAppendReducedUniquenessV8

@[expose] public section
noncomputable section
namespace SKUpper

structure ReservedAppendRelabelV8 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (A : AddressedAppend H) (B : AddressedAppend J) where
  geometry : ReservedSkeletonRelabelV7 A.after.skeleton B.after.skeleton
  keepVertex : ∀ i, geometry.vertex (A.keep.vertex i) = B.keep.vertex (R.vertex i)
  keepSpin : ∀ i, geometry.spin (A.keep.spin i) = B.keep.spin (R.spin i)
  first : geometry.spin A.first = B.first
  second : geometry.spin A.second = B.second

theorem oldPair_keepSpin_surjectiveV8 {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) {i j : Fin k} (hi : A.first = A.keep.spin i) (hj : A.second = A.keep.spin j) :
    Function.Surjective A.keep.spin := by
  intro a
  rcases A.exhaustive a with h | h | h
  · exact h
  · exact ⟨i,hi.symm.trans h.symm⟩
  · exact ⟨j,hj.symm.trans h.symm⟩

def reservedCanonicalOldPairRelabelV8 {k l : ℕ} {D : Trial} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (i j : Fin k) (hne : i ≠ j) :
    ReservedAppendRelabelV8 R (F.oldPair i j hne)
      (G.oldPair (R.spin i) (R.spin j) (fun eq => hne (R.spin.injective eq))) := by
  let hn' : R.spin i ≠ R.spin j := fun eq => hne (R.spin.injective eq)
  let A := F.oldPair i j hne
  let B := G.oldPair (R.spin i) (R.spin j) hn'
  obtain ⟨a0,a1,aCover,_⟩ := hF.1 i j hne
  obtain ⟨b0,b1,bCover,_⟩ := hG.1 (R.spin i) (R.spin j) hn'
  change A.first = A.keep.spin i at a0
  change A.second = A.keep.spin j at a1
  change B.first = B.keep.spin (R.spin i) at b0
  change B.second = B.keep.spin (R.spin j) at b1
  let eA := Equiv.ofBijective A.keep.spin ⟨A.keep.spin_injective, oldPair_keepSpin_surjectiveV8 A a0 a1⟩
  let eB := Equiv.ofBijective B.keep.spin ⟨B.keep.spin_injective, oldPair_keepSpin_surjectiveV8 B b0 b1⟩
  let spin := eA.symm.trans (R.spin.trans eB)
  have kept (t : Fin k) : spin (A.keep.spin t) = B.keep.spin (R.spin t) := by
    change spin (eA t) = eB (R.spin t)
    simp only [spin, Equiv.trans_apply, Equiv.symm_apply_apply]
  let L : ReservedAppendVertexCoverV8 R A B :=
    { sites := []
      legal := by simp
      leftSite := by simp
      rightSite := by simp
      count := 0
      leftOutside := ⟨Fin.elim0,by intro n; exact n.elim0⟩
      rightOutside := ⟨Fin.elim0,by intro n; exact n.elim0⟩
      leftOff := fun n => n.elim0
      rightOff := fun n => n.elim0
      leftCover := by simpa only [List.ofFn_zero] using aCover
      rightCover := by simpa only [List.ofFn_zero, List.map_nil] using bCover }
  have terminal (t : Fin A.arity) :
      L.Rel (A.after.skeleton.terminal t) (B.after.skeleton.terminal (spin t)) := by
    obtain ⟨u,rfl⟩ := oldPair_keepSpin_surjectiveV8 A a0 a1 t
    rw [kept, ← A.keep.terminals, ← B.keep.terminals]
    simpa only [R.terminal] using L.kept (H.skeleton.terminal u)
  refine ⟨L.relabel spin (fun n => n.elim0) (fun n => n.elim0) terminal, ?_, kept, ?_, ?_⟩
  · exact fun u => L.vertices_of_rel (L.kept u)
  · change spin A.first = B.first
    rw [a0, kept, b0]
  · change spin A.second = B.second
    rw [a1, kept, b1]

end SKUpper
