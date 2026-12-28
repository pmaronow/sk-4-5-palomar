module
public import SX.Expand.Statements.Chart

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement

theorem expChartForks : ExpChartForksStatement := by
  intro j y v
  simp [jointTree,comb_forks,jointPast,List.map_ofFn,or_comm,eq_comm]

theorem expChart (assign : ExpCoordinatesStatement) (retime : ExpRetimeChartStatement)
    (forks : ExpChartForksStatement) : ExpChartStatement := by
  intro j
  obtain ⟨y,σ,hσ,hs⟩ := assign j
  refine ⟨jointTree y,y.2,σ,(forks j y _).mpr (.inl rfl),hσ,?_,?_⟩
  · intro x
    obtain ⟨a,b,c,d⟩ := hs x
    exact ⟨a,b,c,retime j y x _ c d⟩
  · intro D x hx v hv hn
    obtain ⟨_,b,c,d⟩ := hs x
    have htop : x.2 < 1 := (hx.2 _ (by simp)).1.2
    have hp := (List.pairwise_append.mp hx.1).2.2
    rw [c]
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact b.trans_ne htop.ne'
    obtain ⟨i,rfl⟩ := ((forks j y _).mp hv).resolve_left hn
    exact (d i).trans_ne (hp _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ List.mem_cons_self).ne

theorem expDensity (many : ExpSupportManyStatement) (perturb : ExpPerturbStatement) :
    ExpDensityStatement := fun D hν => perturb D (many D hν)

end
end SKSharp
