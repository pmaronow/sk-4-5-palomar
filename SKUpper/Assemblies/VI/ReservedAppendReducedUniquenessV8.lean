module
public import SKUpper.Assemblies.VI.ReservedAppendLocatedParentsV8
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

namespace ReservedSkeletonRelabelV7

variable {u v k l : ℕ} {T : MarkedSkeleton u k} {U : MarkedSkeleton v l}
  (R : ReservedSkeletonRelabelV7 T U)

theorem address_injective : Function.Injective R.address := by
  intro a b eq
  exact Prod.ext (R.vertex.injective (congrArg Prod.fst eq))
    (congrArg (fun x : TreeAddress v => x.2) eq)

theorem address_vertex_eq (j : Fin (u+1)) :
    R.address (j,T.level j) = (R.vertex j,U.level (R.vertex j)) :=
  Prod.ext rfl (R.level j)

end ReservedSkeletonRelabelV7

structure ReservedAppendVertexCoverV8 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (A : AddressedAppend H) (B : AddressedAppend J) where
  sites : List (TreeAddress H.vertices)
  legal : ∀ a ∈ sites, legalAddress H.skeleton a
  leftSite : ∀ a ∈ sites, ∃ i, Located A a i
  rightSite : ∀ a ∈ sites, ∃ j, Located B (R.address a) j
  count : ℕ
  leftOutside : Fin count ↪ Fin (A.after.vertices+1)
  rightOutside : Fin count ↪ Fin (B.after.vertices+1)
  leftOff : ∀ n, OutsideOld A (leftOutside n)
  rightOff : ∀ n, OutsideOld B (rightOutside n)
  leftCover : OnlyAppendVertices A sites (List.ofFn leftOutside)
  rightCover : OnlyAppendVertices B (sites.map R.address) (List.ofFn rightOutside)

namespace ReservedAppendVertexCoverV8

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
  (L : ReservedAppendVertexCoverV8 R A B)

def Rel (i : Fin (A.after.vertices+1)) (j : Fin (B.after.vertices+1)) : Prop :=
  (∃ a, legalAddress H.skeleton a ∧ Located A a i ∧ Located B (R.address a) j) ∨
    ∃ n, L.leftOutside n = i ∧ L.rightOutside n = j

theorem kept (i : Fin (H.vertices+1)) : L.Rel (A.keep.vertex i) (B.keep.vertex (R.vertex i)) := by
  refine Or.inl ⟨(i,H.skeleton.level i), Or.inl rfl, A.keep.keep_vertex i, ?_⟩
  rw [R.address_vertex_eq]
  exact B.keep.keep_vertex _

theorem functional {i j j'} (a : L.Rel i j) (b : L.Rel i j') : j = j' := by
  rcases a with ⟨s,hs,hsi,hsj⟩ | ⟨n,hn,hjn⟩
  · rcases b with ⟨t,ht,hti,htj⟩ | ⟨n,hn,_⟩
    · have eq := located_injective hs ht hsi hti
      exact located_unique hsj (eq.symm ▸ htj)
    · exact (L.leftOff n s hs (hn.symm ▸ hsi)).elim
  · rcases b with ⟨s,hs,hsi,_⟩ | ⟨m,hm,hjm⟩
    · exact (L.leftOff n s hs (hn.symm ▸ hsi)).elim
    · have eq := L.leftOutside.injective (hn.trans hm.symm)
      exact hjn.symm.trans (eq.symm ▸ hjm)

theorem cofunctional {i i' j} (a : L.Rel i j) (b : L.Rel i' j) : i = i' := by
  rcases a with ⟨s,hs,hsi,hsj⟩ | ⟨n,hn,hjn⟩
  · rcases b with ⟨t,ht,hti,htj⟩ | ⟨n,_,hj⟩
    · have eq := R.address_injective (located_injective ((R.legal_address_iff s).2 hs)
        ((R.legal_address_iff t).2 ht) hsj htj)
      exact located_unique hsi (eq.symm ▸ hti)
    · exact (L.rightOff n _ ((R.legal_address_iff s).2 hs) (hj.symm ▸ hsj)).elim
  · rcases b with ⟨s,hs,_,hsj⟩ | ⟨m,hm,hjm⟩
    · exact (L.rightOff n _ ((R.legal_address_iff s).2 hs) (hjn.symm ▸ hsj)).elim
    · have eq := L.rightOutside.injective (hjn.trans hjm.symm)
      exact hn.symm.trans (eq.symm ▸ hm)

theorem exists_right (i : Fin (A.after.vertices+1)) : ∃ j, L.Rel i j := by
  rcases L.leftCover i with ⟨z,rfl⟩ | ⟨a,ha,h⟩ | h
  · exact ⟨_, L.kept z⟩
  · obtain ⟨j,hj⟩ := L.rightSite a ha
    exact ⟨j, Or.inl ⟨a,L.legal a ha,h,hj⟩⟩
  · obtain ⟨n,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨_, Or.inr ⟨n,rfl,rfl⟩⟩

theorem exists_left (j : Fin (B.after.vertices+1)) : ∃ i, L.Rel i j := by
  rcases L.rightCover j with ⟨z,rfl⟩ | ⟨a,ha,h⟩ | h
  · obtain ⟨i,rfl⟩ := R.vertex.surjective z
    exact ⟨_, L.kept i⟩
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi⟩ := L.leftSite b hb
    exact ⟨i, Or.inl ⟨b,L.legal b hb,hi,h⟩⟩
  · obtain ⟨n,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨_, Or.inr ⟨n,rfl,rfl⟩⟩

def vertices : Fin (A.after.vertices+1) ≃ Fin (B.after.vertices+1) :=
  Equiv.ofBijective (fun i => (L.exists_right i).choose) ⟨by
    intro i i' eq
    have he : (L.exists_right i).choose = (L.exists_right i').choose := eq
    have paired : L.Rel i' (L.exists_right i).choose := he.symm ▸ (L.exists_right i').choose_spec
    exact L.cofunctional (L.exists_right i).choose_spec paired, by
    intro j
    obtain ⟨i,h⟩ := L.exists_left j
    exact ⟨i, L.functional (L.exists_right i).choose_spec h⟩⟩

theorem related (i : Fin (A.after.vertices+1)) : L.Rel i (L.vertices i) :=
  (L.exists_right i).choose_spec

theorem vertices_of_rel {i j} (h : L.Rel i j) : L.vertices i = j := L.functional (L.related i) h

theorem locatedMatch (a : TreeAddress H.vertices) (i : Fin (A.after.vertices+1))
    (ha : legalAddress H.skeleton a) : Located A a i ↔ Located B (R.address a) (L.vertices i) := by
  constructor
  · intro h
    rcases L.related i with ⟨b,hb,hi,hj⟩ | ⟨n,hn,_⟩
    · exact (located_injective ha hb h hi).symm ▸ hj
    · exact (L.leftOff n _ ha (hn.symm ▸ h)).elim
  · intro h
    rcases L.related i with ⟨b,hb,hi,hj⟩ | ⟨n,_,hj⟩
    · have eq := R.address_injective (located_injective ((R.legal_address_iff a).2 ha)
        ((R.legal_address_iff b).2 hb) h hj)
      exact eq.symm ▸ hi
    · exact (L.rightOff n _ ((R.legal_address_iff a).2 ha) (hj.symm ▸ h)).elim

def relabel (spin : Fin A.arity ≃ Fin B.arity)
    (outsideLevel : ∀ n, A.after.skeleton.level (L.leftOutside n) =
      B.after.skeleton.level (L.rightOutside n))
    (outsideParent : ∀ n, L.Rel (A.after.skeleton.parent (L.leftOutside n))
      (B.after.skeleton.parent (L.rightOutside n)))
    (terminal : ∀ i, L.Rel (A.after.skeleton.terminal i) (B.after.skeleton.terminal (spin i))) :
    ReservedSkeletonRelabelV7 A.after.skeleton B.after.skeleton where
  vertex := L.vertices
  spin := spin
  root := by
    have h := L.vertices_of_rel (L.kept 0)
    rw [R.root, keep_root, keep_root] at h
    exact h
  parent := by
    intro i
    rcases L.related i with ⟨a,ha,hi,_⟩ | ⟨n,hn,hjn⟩
    · exact reservedAppend_parent_of_locatedMatchV8 R A B L.vertices L.locatedMatch ha hi
    · rw [← hn] at hjn ⊢
      rw [← hjn]
      exact L.vertices_of_rel (outsideParent n)
  level := by
    intro i
    rcases L.related i with ⟨a,ha,hi,hj⟩ | ⟨n,hn,hjn⟩
    · rw [located_time ha hi, located_time ((R.legal_address_iff a).2 ha) hj]
      rfl
    · rw [← hn] at hjn ⊢
      rw [← hjn]
      exact outsideLevel n
  terminal := fun i => L.vertices_of_rel (terminal i)

end ReservedAppendVertexCoverV8
end SKUpper
