module
public import SX.EarlyLong.Statements.MixedCharts

@[expose] public section
namespace SKSharp.EL
noncomputable section
open Heat.MarkedNames

theorem trim_of_symbolic (symbolic : MixedSymbolicStatement) (select : MixedSelectStatement) :
    MixedTrimStatement := by
  intro r hr
  have hn : r.path.tree.labels.Nodup := by
    rw [hr.names]
    exact Finset.nodup _
  have hm : r.selected.Nonempty := ⟨mark r.i false, by simp [MixRoute.selected]⟩
  have hsub : ∀ x ∈ r.selected, x ∈ r.path.tree.labels := by
    rw [hr.names]
    intro x hx
    simp only [MixRoute.selected, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨T,ht⟩ := symbolic r.path.tree hn r.selected hm hsub
  exact ⟨T,select r T hr ht⟩

theorem physical_of_charts (trim : MixedTrimStatement) (roles : MixedRolesStatement)
    (prune : MixedPruneStatement) (pivot : MixedPivotStatement) (branch : MixedBranchStatement)
    (leaves : MixedLeavesStatement) : MixedPhysicalStatement := by
  intro s r hr
  obtain ⟨T,ht⟩ := trim r hr
  obtain ⟨u,hu⟩ := roles r T hr ht
  refine ⟨u,?_⟩
  intro σ p h
  obtain ⟨f,hf,hc⟩ := hu σ p h
  have hread := prune s r T hr ht σ p h f hf
  rcases hc with ⟨e,hp⟩ | ⟨t,e,hb | hl⟩
  · rw [e]
    exact (hread _ hp).trans (pivot s f p _)
  · rw [e]
    exact (hread _ hb.2).trans (branch s f p _ t hb.1)
  · rw [e]
    exact (hread _ hl.2).trans (leaves s f p _ t hl.1)

theorem charts_of_leaves (symbolic : MixedSymbolicStatement) (select : MixedSelectStatement)
    (roles : MixedRolesStatement) (prune : MixedPruneStatement) (pivot : MixedPivotStatement)
    (branch : MixedBranchStatement) (leaves : MixedLeavesStatement) : MixedPhysicalStatement :=
  physical_of_charts (trim_of_symbolic symbolic select) roles prune pivot branch leaves

end
end SKSharp.EL
