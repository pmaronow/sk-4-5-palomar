module
public import SKUpper.Assemblies.VI.ReservedUnaryRankAddressV12

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def WithinMove.oldSitesV12 {D : Trial} {k : ℕ} {H : HistoryTree k} :
    WithinMove H.vertices k → List (TreeAddress H.vertices)
  | .oldPair .. => []
  | .oldFresh _ b | .same b | .branch b _ => [choiceAddress D H.skeleton b]
  | .separate b c => [choiceAddress D H.skeleton b,choiceAddress D H.skeleton c]

private theorem freshExit_coverV12 {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {s : TreeAddress H.vertices} {u : Fin (A.after.vertices+1)} {i : Fin A.arity}
    (located : Located A s u) (fresh : FreshExit A u i) :
    Located A s (A.after.skeleton.terminal i) ∨ OutsideOld A (A.after.skeleton.terminal i) := by
  have h := fresh.2
  by_cases hh : A.after.skeleton.level u = 1
  · rw [ite_eq_left hh] at h
    exact Or.inl (h.symm ▸ located)
  · rw [ite_eq_right hh] at h
    exact Or.inr h.2.2

private theorem freshExit_outsideV12 {k : ℕ} {H : HistoryTree k} {A : AddressedAppend H}
    {u : Fin (A.after.vertices+1)} {i : Fin A.arity}
    (off : OutsideOld A u) (fresh : FreshExit A u i) :
    OutsideOld A (A.after.skeleton.terminal i) := by
  have h := fresh.2
  by_cases hh : A.after.skeleton.level u = 1
  · rw [ite_eq_left hh] at h
    exact h.symm ▸ off
  · rw [ite_eq_right hh] at h
    exact h.2.2

theorem reservedCanonicalOldSiteCoverV12 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (F : AddressedSource D H) (HF : CanonicalAppendGeometry F)
    (u : WithinMove H.vertices k) (paid : ReservedMoveLegalV4 D H u) :
    let sites := u.oldSitesV12 (D := D) (H := H)
    let A := u.apply F
    (∀ a ∈ sites, legalAddress H.skeleton a ∧ ∃ i, Located A a i) ∧
      ∃ extra, OnlyAppendVertices A sites extra ∧
        ∀ i ∈ extra, (∃ a ∈ sites, Located A a i) ∨ OutsideOld A i := by
  cases u with
  | oldPair i j ne =>
    exact ⟨by simp [WithinMove.oldSitesV12],[],(HF.1 i j ne).2.2.1,by simp⟩
  | oldFresh i b =>
    obtain ⟨v,hv,_,exit,cover,_⟩ := HF.2.1 i b paid
    let s := choiceAddress D H.skeleton b
    refine ⟨?_,[_],cover,?_⟩
    · change ∀ a ∈ [s], _
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨reservedLegalChoice_addressV9 D H.skeleton b paid,v,hv⟩
    · intro j hj
      rw [List.mem_singleton.mp hj]
      exact (freshExit_coverV12 hv exit).imp (fun h => ⟨s,by simp [WithinMove.oldSitesV12,s],h⟩) id
  | separate b c =>
    obtain ⟨v,z,hv,hz,exit₀,exit₁,_,cover,_⟩ := HF.2.2.1 b c paid.1 paid.2
    let A := F.separate b c
    let s := choiceAddress D H.skeleton b
    let t := choiceAddress D H.skeleton c
    refine ⟨?_,[A.after.skeleton.terminal A.first,A.after.skeleton.terminal A.second],cover,?_⟩
    · change ∀ a ∈ [s,t], _
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨reservedLegalChoice_addressV9 D H.skeleton b paid.1,v,hv⟩
      · exact ⟨reservedLegalChoice_addressV9 D H.skeleton c paid.2,z,hz⟩
    · intro j hj
      have cases : j = A.after.skeleton.terminal A.first ∨ j = A.after.skeleton.terminal A.second :=
        (List.mem_cons.mp hj).imp id List.mem_singleton.mp
      rcases cases with rfl | rfl
      · exact (freshExit_coverV12 hv exit₀).imp (fun h => ⟨s,by simp [WithinMove.oldSitesV12,s],h⟩) id
      · exact (freshExit_coverV12 hz exit₁).imp (fun h => ⟨t,by simp [WithinMove.oldSitesV12,t],h⟩) id
  | same b =>
    obtain ⟨v,hv,exit₀,exit₁,_,cover,_⟩ := HF.2.2.2.1 b paid
    let A := F.same b
    let s := choiceAddress D H.skeleton b
    refine ⟨?_,[A.after.skeleton.terminal A.first,A.after.skeleton.terminal A.second],cover,?_⟩
    · change ∀ a ∈ [s], _
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨reservedLegalChoice_addressV9 D H.skeleton b paid,v,hv⟩
    · intro j hj
      have cases : j = A.after.skeleton.terminal A.first ∨ j = A.after.skeleton.terminal A.second :=
        (List.mem_cons.mp hj).imp id List.mem_singleton.mp
      rcases cases with rfl | rfl
      · exact (freshExit_coverV12 hv exit₀).imp (fun h => ⟨s,by simp [WithinMove.oldSitesV12,s],h⟩) id
      · exact (freshExit_coverV12 hv exit₁).imp (fun h => ⟨s,by simp [WithinMove.oldSitesV12,s],h⟩) id
  | branch b w =>
    obtain ⟨v,z,hv,off,_,_,_,exit₀,exit₁,_,cover,_⟩ := HF.2.2.2.2.1 b w paid.1 paid.2.1 paid.2.2
    let A := F.branch b w
    let s := choiceAddress D H.skeleton b
    refine ⟨?_,[z,A.after.skeleton.terminal A.first,A.after.skeleton.terminal A.second],cover,?_⟩
    · change ∀ a ∈ [s], _
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact ⟨reservedLegalChoice_addressV9 D H.skeleton b paid.1,v,hv⟩
    · intro j hj
      have cases : j = z ∨ j = A.after.skeleton.terminal A.first ∨ j = A.after.skeleton.terminal A.second :=
        (List.mem_cons.mp hj).imp id fun h => (List.mem_cons.mp h).imp id List.mem_singleton.mp
      rcases cases with rfl | rfl | rfl
      · exact Or.inr off
      · exact Or.inr (freshExit_outsideV12 off exit₀)
      · exact Or.inr (freshExit_outsideV12 off exit₁)

end SKUpper
