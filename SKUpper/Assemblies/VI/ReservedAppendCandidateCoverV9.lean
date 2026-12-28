module
public import SKUpper.Assemblies.VI.ReservedAppendOldFreshRelabelV8

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

structure ReservedAppendCandidateCoverV9 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (A : AddressedAppend H) (B : AddressedAppend J) where
  sites : List (TreeAddress H.vertices)
  legal : ∀ a ∈ sites, legalAddress H.skeleton a
  leftSite : ∀ a ∈ sites, ∃ i, Located A a i
  rightSite : ∀ a ∈ sites, ∃ j, Located B (R.address a) j
  count : ℕ
  leftExtra : Fin count → Fin (A.after.vertices+1)
  rightExtra : Fin count → Fin (B.after.vertices+1)
  coverLeft : OnlyAppendVertices A sites (List.ofFn leftExtra)
  coverRight : OnlyAppendVertices B (sites.map R.address) (List.ofFn rightExtra)
  siteOrOutside : ∀ n,
    (∃ a ∈ sites, Located A a (leftExtra n) ∧ Located B (R.address a) (rightExtra n)) ∨
      (OutsideOld A (leftExtra n) ∧ OutsideOld B (rightExtra n))
  repeats : ∀ n m, OutsideOld A (leftExtra n) → OutsideOld A (leftExtra m) →
    (leftExtra n = leftExtra m ↔ rightExtra n = rightExtra m)

namespace ReservedAppendCandidateCoverV9

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
  (S : ReservedAppendCandidateCoverV9 R A B)

abbrev Outside (A : AddressedAppend H) := {i : Fin (A.after.vertices+1) // OutsideOld A i}

def Rel (i : Fin (A.after.vertices+1)) (j : Fin (B.after.vertices+1)) : Prop :=
  (∃ a, legalAddress H.skeleton a ∧ Located A a i ∧ Located B (R.address a) j) ∨
    ∃ n, S.leftExtra n = i ∧ S.rightExtra n = j

theorem existsExtra (i : Outside A) : ∃ n, S.leftExtra n = i.val := by
  rcases S.coverLeft i.val with ⟨a,h⟩ | ⟨a,ha,h⟩ | h
  · exact (i.property (a,H.skeleton.level a) (Or.inl rfl) (h ▸ A.keep.keep_vertex a)).elim
  · exact (i.property a (S.legal a ha) h).elim
  · exact List.mem_ofFn.mp h

def index (i : Outside A) : Fin S.count := (S.existsExtra i).choose

theorem index_eq (i : Outside A) : S.leftExtra (S.index i) = i.val :=
  (S.existsExtra i).choose_spec

theorem index_outside (i : Outside A) : OutsideOld B (S.rightExtra (S.index i)) := by
  rcases S.siteOrOutside (S.index i) with ⟨a,ha,hl,_⟩ | ⟨_,hr⟩
  · exact (i.property a (S.legal a ha) (S.index_eq i ▸ hl)).elim
  · exact hr

def numbering (_ : ReservedAppendCandidateCoverV9 R A B) : Fin (Fintype.card (Outside A)) ≃ Outside A :=
  (Fintype.equivFin _).symm

def reduced : ReservedAppendVertexCoverV8 R A B where
  sites := S.sites
  legal := S.legal
  leftSite := S.leftSite
  rightSite := S.rightSite
  count := Fintype.card (Outside A)
  leftOutside := ⟨fun n => (S.numbering n).val,
    fun _ _ eq => S.numbering.injective (Subtype.ext eq)⟩
  rightOutside := ⟨fun n => S.rightExtra (S.index (S.numbering n)), by
    intro n m eq
    have h₁ : OutsideOld A (S.leftExtra (S.index (S.numbering n))) := S.index_eq _ ▸ (S.numbering n).property
    have h₂ : OutsideOld A (S.leftExtra (S.index (S.numbering m))) := S.index_eq _ ▸ (S.numbering m).property
    have same := (S.repeats (S.index (S.numbering n)) (S.index (S.numbering m)) h₁ h₂).mpr eq
    rw [S.index_eq,S.index_eq] at same
    exact S.numbering.injective (Subtype.ext same)⟩
  leftOff := fun n => (S.numbering n).property
  rightOff := fun n => S.index_outside (S.numbering n)
  leftCover := by
    intro i
    rcases S.coverLeft i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨n,rfl⟩ := List.mem_ofFn.mp h
      rcases S.siteOrOutside n with ⟨a,ha,hl,_⟩ | ⟨hl,_⟩
      · exact Or.inr (Or.inl ⟨a,ha,hl⟩)
      · exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨S.numbering.symm ⟨_,hl⟩,
          congrArg Subtype.val (S.numbering.apply_symm_apply ⟨_,hl⟩)⟩))
  rightCover := by
    intro i
    rcases S.coverRight i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨n,rfl⟩ := List.mem_ofFn.mp h
      rcases S.siteOrOutside n with ⟨a,ha,_,hr⟩ | ⟨hl,hr⟩
      · exact Or.inr (Or.inl ⟨R.address a,List.mem_map.mpr ⟨a,ha,rfl⟩,hr⟩)
      · let i : Outside A := ⟨S.leftExtra n,hl⟩
        have hoff : OutsideOld A (S.leftExtra (S.index i)) := S.index_eq i ▸ i.property
        have same := (S.repeats (S.index i) n hoff hl).1 (S.index_eq i)
        refine Or.inr (Or.inr (List.mem_ofFn.mpr ⟨S.numbering.symm i,?_⟩))
        change S.rightExtra (S.index (S.numbering (S.numbering.symm i))) = S.rightExtra n
        rwa [Equiv.apply_symm_apply]

theorem related {i j} (h : S.Rel i j) : S.reduced.Rel i j := by
  rcases h with ⟨a,ha,hl,hr⟩ | ⟨n,rfl,rfl⟩
  · exact Or.inl ⟨a,ha,hl,hr⟩
  · rcases S.siteOrOutside n with ⟨a,ha,hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨a,S.legal a ha,hl,hr⟩
    · let i : Outside A := ⟨S.leftExtra n,hl⟩
      have hoff : OutsideOld A (S.leftExtra (S.index i)) := S.index_eq i ▸ i.property
      have same := (S.repeats (S.index i) n hoff hl).1 (S.index_eq i)
      refine Or.inr ⟨S.numbering.symm i,?_,?_⟩
      · exact congrArg Subtype.val (Equiv.apply_symm_apply S.numbering i)
      · change S.rightExtra (S.index (S.numbering (S.numbering.symm i))) = S.rightExtra n
        rwa [Equiv.apply_symm_apply]

def relabel (spin : Fin A.arity ≃ Fin B.arity)
    (outsideLevel : ∀ n, OutsideOld A (S.leftExtra n) →
      A.after.skeleton.level (S.leftExtra n) = B.after.skeleton.level (S.rightExtra n))
    (outsideParent : ∀ n, OutsideOld A (S.leftExtra n) → S.Rel (A.after.skeleton.parent (S.leftExtra n))
      (B.after.skeleton.parent (S.rightExtra n)))
    (terminal : ∀ i, S.Rel (A.after.skeleton.terminal i) (B.after.skeleton.terminal (spin i))) :
    ReservedSkeletonRelabelV7 A.after.skeleton B.after.skeleton := by
  have hoff (i : Outside A) : OutsideOld A (S.leftExtra (S.index i)) := S.index_eq i ▸ i.property
  refine S.reduced.relabel spin (fun n => ?_) (fun n => ?_) (fun i => S.related (terminal i))
  · let i := S.numbering n
    change A.after.skeleton.level i.val = B.after.skeleton.level (S.rightExtra (S.index i))
    rw [← S.index_eq i]
    exact outsideLevel _ (hoff i)
  · let i := S.numbering n
    change S.reduced.Rel (A.after.skeleton.parent i.val) (B.after.skeleton.parent (S.rightExtra (S.index i)))
    rw [← S.index_eq i]
    exact S.related (outsideParent _ (hoff i))

end ReservedAppendCandidateCoverV9
end SKUpper
