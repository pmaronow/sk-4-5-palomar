module
public import SKUpper.Assemblies.VI.ReservedSkeletonRankRelabelV7
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
namespace SKUpper
open Set

namespace ReservedSkeletonRelabelV7

variable {u v k l : ℕ} {T : MarkedSkeleton u k} {U : MarkedSkeleton v l}
  (R : ReservedSkeletonRelabelV7 T U)

def address (a : TreeAddress u) : TreeAddress v := (R.vertex a.1,a.2)

theorem legal_address_iff (a : TreeAddress u) :
    legalAddress U (R.address a) ↔ legalAddress T a := by
  rcases a with ⟨i,q⟩
  simp only [address, legalAddress, ← R.level, ← R.parent]

theorem ascend_eq (i : Fin (u+1)) (n : ℕ) :
    R.vertex (ascend T i n) = ascend U (R.vertex i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend, ascend, R.parent, ih]

theorem ancestry_iff (i j : Fin (u+1)) :
    onAncestry U (R.vertex i) (R.vertex j) ↔ onAncestry T i j := by
  rw [SKUpper.ancestry_iff, SKUpper.ancestry_iff]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n, R.vertex.injective ((R.ascend_eq j n).trans h)⟩
  · rintro ⟨n,h⟩
    exact ⟨n, (R.ascend_eq j n).symm.trans (congrArg R.vertex h)⟩

end ReservedSkeletonRelabelV7

theorem reservedAppend_parent_of_locatedMatchV8 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton)
    (A : AddressedAppend H) (B : AddressedAppend J)
    (e : Fin (A.after.vertices+1) ≃ Fin (B.after.vertices+1))
    (matched : ∀ a i, legalAddress H.skeleton a → (Located A a i ↔ Located B (R.address a) (e i)))
    {a : TreeAddress H.vertices} {i : Fin (A.after.vertices+1)}
    (ha : legalAddress H.skeleton a) (hi : Located A a i) :
    e (A.after.skeleton.parent i) = B.after.skeleton.parent (e i) := by
  have hb := (R.legal_address_iff a).2 ha
  have hj := (matched a i ha).1 hi
  by_cases ai : a.1 = 0
  · have aeq := legal_at_root ha ai
    have beq : R.address a = vertexAddress J.skeleton 0 := by
      rw [aeq]
      simp only [vertexAddress, ReservedSkeletonRelabelV7.address, R.root,
        H.skeleton.rootLevel, J.skeleton.rootLevel]
    have hi0 := (located_unique hi (aeq.symm ▸ A.keep.keep_vertex 0)).trans (keep_root A.keep)
    have hj0 := (located_unique hj (beq.symm ▸ B.keep.keep_vertex 0)).trans (keep_root B.keep)
    rw [hi0] at hj0
    rw [hi0, A.after.skeleton.rootParent, hj0, B.after.skeleton.rootParent]
  have aj : (R.address a).1 ≠ 0 := by
    change R.vertex a.1 ≠ 0
    rw [← R.root]
    exact fun eq => ai (R.vertex.injective eq)
  obtain ⟨p, hp, hpa, hpt, _⟩ := located_parent ha hi ai
  obtain ⟨q, hq, hqb, hqt, _⟩ := located_parent hb hj aj
  let q' : TreeAddress H.vertices := (R.vertex.symm q.1,q.2)
  have qeq : R.address q' = q := by cases q; simp [q', ReservedSkeletonRelabelV7.address]
  have hq' : legalAddress H.skeleton q' := (R.legal_address_iff q').mp (qeq.symm ▸ hq)
  let v := e.symm (B.after.skeleton.parent (e i))
  have he : e v = B.after.skeleton.parent (e i) := e.apply_symm_apply _
  have hqa : Located A q' v := (matched q' v hq').2 (by rwa [qeq,he])
  have hpb := (matched p (A.after.skeleton.parent i) hp).1 hpa
  have ancA := (located_ancestry hp ha hpa hi).1 (ancestry_parent _ _)
  have ancB := (located_ancestry hq hb hqb hj).1 (ancestry_parent _ _)
  have hqInA : onAncestry A.after.skeleton v i := by
    apply (located_ancestry hq' ha hqa hi).2
    refine ⟨(R.ancestry_iff q'.1 a.1).mp ?_, hqt.le⟩
    simpa only [← qeq, ReservedSkeletonRelabelV7.address] using ancB.1
  have hpInB : onAncestry B.after.skeleton (e (A.after.skeleton.parent i)) (e i) :=
    (located_ancestry ((R.legal_address_iff p).2 hp) hb hpb hj).2
      ⟨(R.ancestry_iff p.1 a.1).2 ancA.1, hpt.le⟩
  have q_ne : v ≠ i := by
    intro eq
    have t1 := located_time hq' hqa
    have t2 := located_time ha hi
    rw [eq, t2] at t1
    exact hqt.ne t1.symm
  have p_ne : e (A.after.skeleton.parent i) ≠ e i := by
    intro eq
    have t1 := located_time ((R.legal_address_iff p).2 hp) hpb
    have t2 := located_time hb hj
    rw [eq, t2] at t1
    exact hpt.ne t1.symm
  have q_bound := ancestry_level_le (ancestry_to_parent hqInA q_ne)
  rw [located_time hq' hqa, located_time hp hpa] at q_bound
  have p_anc := ancestry_to_parent hpInB p_ne
  by_contra neq
  have strict := ancestry_level_lt p_anc neq
  rw [located_time ((R.legal_address_iff p).2 hp) hpb, located_time hq hqb] at strict
  exact strict.not_ge q_bound

end SKUpper
