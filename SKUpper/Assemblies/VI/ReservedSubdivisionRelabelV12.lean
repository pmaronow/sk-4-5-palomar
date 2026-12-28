module
public import SKUpper.Assemblies.VI.ReservedCanonicalPaddingReceiverV12

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper
namespace ReservedSkeletonRelabelV7

variable {v w k l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
  (R : ReservedSkeletonRelabelV7 T U)

def symmV12 : ReservedSkeletonRelabelV7 U T where
  vertex := R.vertex.symm
  spin := R.spin.symm
  root := R.vertex.symm_apply_eq.mpr R.root.symm
  parent := by
    intro j
    apply R.vertex.injective
    rw [R.vertex.apply_symm_apply, R.parent, R.vertex.apply_symm_apply]
  level := by
    intro j
    have e := (R.level (R.vertex.symm j)).symm
    rwa [R.vertex.apply_symm_apply] at e
  terminal := by
    intro j
    apply R.vertex.injective
    rw [R.vertex.apply_symm_apply,R.terminal,R.spin.apply_symm_apply]

def transV12 {z m : ℕ} {V : MarkedSkeleton z m} (S : ReservedSkeletonRelabelV7 U V) :
    ReservedSkeletonRelabelV7 T V where
  vertex := R.vertex.trans S.vertex
  spin := R.spin.trans S.spin
  root := (congrArg S.vertex R.root).trans S.root
  parent := fun i => (congrArg S.vertex (R.parent i)).trans (S.parent _)
  level := fun i => (R.level i).trans (S.level _)
  terminal := fun j => (congrArg S.vertex (R.terminal j)).trans (S.terminal _)

end ReservedSkeletonRelabelV7

namespace Subdivision

variable {v w k l : ℕ} {T : MarkedSkeleton v k} {U : MarkedSkeleton w l}
    (R : ReservedSkeletonRelabelV7 T U) (i : Fin (v+1))

def relabelVertexV12 (x : Fin (v+2)) : Fin (w+2) :=
  if x = pivot i then pivot (R.vertex i) else keep (R.vertex i) (R.vertex (i.predAbove x))

theorem relabelVertex_pivotV12 :
    relabelVertexV12 R i (pivot i) = pivot (R.vertex i) := by
  simp only [relabelVertexV12,ite_true]

theorem relabelVertex_keepV12 (a : Fin (v+1)) :
    relabelVertexV12 R i (keep i a) = keep (R.vertex i) (R.vertex a) := by
  simp only [relabelVertexV12,Fin.succAbove_ne,ite_false,Fin.predAbove_succAbove]

def relabelVerticesV12 : Fin (v+2) ≃ Fin (w+2) :=
  Equiv.ofBijective (relabelVertexV12 R i) ⟨by
    intro x y eq
    by_cases hx : x = pivot i <;> by_cases hy : y = pivot i
    · exact hx.trans hy.symm
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hy
      rw [hx,relabelVertex_pivotV12,relabelVertex_keepV12] at eq
      exact (Fin.ne_succAbove _ _ eq).elim
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hx
      rw [hy,relabelVertex_pivotV12,relabelVertex_keepV12] at eq
      exact (Fin.succAbove_ne _ _ eq).elim
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hx
      obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hy
      rw [relabelVertex_keepV12,relabelVertex_keepV12] at eq
      exact congrArg (keep i) (R.vertex.injective (Fin.succAbove_right_injective eq)), by
    intro x
    by_cases h : x = pivot (R.vertex i)
    · exact ⟨pivot i,(relabelVertex_pivotV12 R i).trans h.symm⟩
    · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq h
      obtain ⟨b,rfl⟩ := R.vertex.surjective a
      exact ⟨keep i b,relabelVertex_keepV12 R i b⟩⟩

def relabelV12 (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i)
    (lo' : U.level (U.parent (R.vertex i)) < q) (hi' : q < U.level (R.vertex i)) :
    ReservedSkeletonRelabelV7 (skeleton T i q lo hi) (skeleton U (R.vertex i) q lo' hi') where
  vertex := relabelVerticesV12 R i
  spin := R.spin
  root := by
    have hn : i ≠ 0 := child_ne_root T i q lo hi
    have hn' : R.vertex i ≠ 0 := child_ne_root U (R.vertex i) q lo' hi'
    change relabelVertexV12 R i 0 = 0
    rw [← keep_zero i hn, relabelVertex_keepV12,R.root,keep_zero _ hn']
  parent := by
    intro a
    change relabelVertexV12 R i (parent T i a) = parent U (R.vertex i) (relabelVertexV12 R i a)
    by_cases ha : a = pivot i
    · rw [ha,parent_pivot,relabelVertex_keepV12,relabelVertex_pivotV12,parent_pivot,R.parent]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ha
      rw [parent_keep,relabelVertex_keepV12,parent_keep]
      by_cases he : j = i
      · subst j
        simp only [ite_true,relabelVertex_pivotV12]
      · rw [ite_eq_right he,ite_eq_right (fun h => he (R.vertex.injective h)),relabelVertex_keepV12,R.parent]
  level := by
    intro a
    change level T i q a = level U (R.vertex i) q (relabelVertexV12 R i a)
    by_cases ha : a = pivot i
    · rw [ha,level_pivot,relabelVertex_pivotV12,level_pivot]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ha
      rw [level_keep,relabelVertex_keepV12,level_keep,R.level]
  terminal := by
    intro j
    change relabelVertexV12 R i (keep i (T.terminal j)) =
      keep (R.vertex i) (U.terminal (R.spin j))
    rw [relabelVertex_keepV12,R.terminal]

theorem relabel_atAddressV12 (q : Level) (lo : T.level (T.parent i) < q) (hi : q < T.level i)
    (b : TreeAddress w) (same : b = (R.vertex i,q))
    (lo' : U.level (U.parent b.1) < b.2) (hi' : b.2 < U.level b.1) :
    ∃ E : ReservedSkeletonRelabelV7 (skeleton T i q lo hi) (skeleton U b.1 b.2 lo' hi'),
      ∀ j, E.spin j = R.spin j := by
  subst b
  exact ⟨relabelV12 R i q lo hi lo' hi',fun _ => rfl⟩

end Subdivision
end SKUpper
