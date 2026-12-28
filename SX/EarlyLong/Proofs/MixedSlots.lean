module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL
open SKUpper
open SKSharp.Heat.Placement
open SKSharp.Heat.Sites
open SKSharp.Heat.MarkedNames
open scoped Classical

private theorem mixed_birth_free (r : MixRoute) : r.birth ∈ r.path.freeSlots := by
  have hLabels : r.path.tree.labels = (active {r.i, r.j}).val :=
    CombPanel.route_labels r.template r.valid
  have hx : mark r.i false ∈ r.path.tree.labels := by
    rw [hLabels]
    exact Finset.mem_val.mpr ((active_mark {r.i, r.j} r.i false).mpr
      (Finset.mem_insert_self _ _))
  have hy : mark r.i true ∈ r.path.tree.labels := by
    rw [hLabels]
    exact Finset.mem_val.mpr ((active_mark {r.i, r.j} r.i true).mpr
      (Finset.mem_insert_self _ _))
  have hd : r.path.tree.labels.Nodup := by
    rw [hLabels]
    exact Finset.nodup _
  have hfork : r.path.tree.sharedLevel (mark r.i false) (mark r.i true) ∈
      r.path.tree.forkNodes :=
    SKSharp.Heat.CompactTree.sharedLevel_mem hd hx hy r.fresh.1
  have hbFork : r.birth ∈ r.path.tree.forkNodes := by
    rw [← r.fresh.2]
    exact hfork
  rcases (route_has_slot r.valid r.birth).mp hbFork with hfree | horiginal
  · exact hfree
  · rcases (comb_forks r.birth).mp horiginal with hnil | hpivot
    · simp at hnil
    · exact False.elim (r.different hpivot)

private theorem mixed_birth_avoids (r : MixRoute) :
    r.birth ≠ 0 ∧ r.birth ≠ 1 ∧ r.birth ≠ r.pivot := by
  have hfree := mixed_birth_free r
  have houtside := freeSlots_disjoint r.template.fresh r.valid hfree
  have hpivot : r.pivot ∈ (historyTree mLeft mRight r.pivot []).forkNodes :=
    SKSharp.Heat.Sites.history_pivot
  have hzero : r.birth ≠ 0 := by
    intro he
    apply houtside
    rw [he]
    exact Finset.mem_insert_self _ _
  have hp : r.birth ≠ r.pivot := by
    intro he
    apply houtside
    exact Finset.mem_insert_of_mem (he ▸ hpivot)
  have htop := CombPanel.route_top r.template r.valid
  have hone : r.birth ≠ 1 := by
    intro he
    apply htop
    exact he ▸ hfree
  exact ⟨hzero, hone, hp⟩

public theorem MixedSlots : SKSharp.EL.MixedSlotsStatement := by
  intro r
  have hfree := mixed_birth_free r
  obtain ⟨hb0, hb1, hbp⟩ := mixed_birth_avoids r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CombPanel.route_labels r.template r.valid
  · exact freeSlots_unique r.template.fresh r.valid
  · exact hfree
  · intro σ p
    unfold MixRoute.assign
    have hnI : r.birth ∉ ({0, r.pivot, 1} : Finset Level) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hb0, hbp, hb1⟩
    exact patchTimes_of_nmem _ _ _ hnI
  · intro σ p
    unfold MixRoute.assign
    rw [patchTimes_of_mem _ _ _ (by simp : r.pivot ∈ ({0, r.pivot, 1} : Finset Level))]
    simp only [Function.update_self]
  · intro σ p
    unfold MixRoute.assign
    rw [patchTimes_of_mem _ _ _ (by simp : (1 : Level) ∈ ({0, r.pivot, 1} : Finset Level))]
    have hp1 : r.pivot ≠ 1 := by
      intro he
      apply r.template.top
      rw [← he]
      exact SKSharp.Heat.Sites.history_pivot
    rw [Function.update_of_ne (Ne.symm hp1) p id]
    rfl

end SKSharp.EarlyLong.Proofs
