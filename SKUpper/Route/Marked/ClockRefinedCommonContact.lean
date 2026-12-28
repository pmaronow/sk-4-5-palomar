module
public import SKUpper.Route.Marked.ClockAddressPairGeometry
public import SKUpper.Route.Marked.ClockRefinedLeafAddress
public import SKUpper.Route.Marked.ClockVertexLabels
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
namespace SKUpper.Route.MarkedHeat
open private ancestryLevel_lt from SKUpper.MarkedAdapters.RoundedRankGeometryV4

theorem leafVertex_carries {d : ℕ} (T : FiniteTerminalGenealogy d) (l : ObservationLeaf T) :
    vertexCarriesLeaf T (observationLeafVertex T l) l := by
  induction T with
  | leaf => trivial
  | advance T ih => exact ih l
  | fork T U ht hu => cases l with
                       | inl i => exact ht i
                       | inr i => exact hu i

theorem ClockRefinementGrid.vertexAddress_leaf {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ}
    (C : ClockRefinementGrid M j) {k : ℕ} (H : HistoryTree k) (i : Fin k) :
    let G := C.refine H.original
    C.vertexAddress H H.original.tree [] (observationLeafVertex G.tree (G.labels i)) = (H.skeleton.terminal i,1) := by
  intro G
  let x := observationLeafVertex G.tree (G.labels i)
  let a := C.vertexAddress H H.original.tree [] x
  obtain ⟨ancestor,_,upper,height⟩ := C.vertexAddress_on_descendant H x i (leafVertex_carries _ _)
  have ht : a.2 = 1 := height.trans (by rw [observationLeafVertex_depth,G.schedule.2.1])
  refine Prod.ext ?_ ht
  by_contra h
  have hlt := ancestryLevel_lt H.skeleton ancestor h
  rw [H.skeleton.ends] at hlt
  exact (ht ▸ upper).not_gt hlt

theorem ClockRefinementGrid.vertexAddress_commonLevel {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ}
    (C : ClockRefinementGrid M j) {k : ℕ} (H : HistoryTree k)
    (v w : FiniteCascadeRecordVertex (C.refine H.original).tree) :
    let G := C.refine H.original
    G.level (finiteCascadeCommonPathDepth G.tree v w) =
      addressMeet H.skeleton (C.vertexAddress H H.original.tree [] v) (C.vertexAddress H H.original.tree [] w) := by
  intro G
  let i := clockVertexLabel G v
  let l := clockVertexLabel G w
  have vi := clockVertexLabel_carries G v
  have wl := clockVertexLabel_carries G w
  let a := C.vertexAddress H H.original.tree [] v
  let b := C.vertexAddress H H.original.tree [] w
  obtain ⟨ha,al,au,atime⟩ := C.vertexAddress_on_descendant H v i vi
  obtain ⟨hb,bl,bu,btime⟩ := C.vertexAddress_on_descendant H w l wl
  have terminals : G.level (observationCommonLevel G.tree (G.labels i) (G.labels l)) =
      addressMeet H.skeleton (H.skeleton.terminal i,1) (H.skeleton.terminal l,1) :=
    (C.refine_sameMeets H.original i l).trans (sameOriginalTerminal_of_contraction _ _ H.skeleton H.original ⟨H.contraction⟩ i l)
  have hm := addressMeet_eq_clip_descendant_contact H.skeleton a b
    (H.skeleton.terminal i) (H.skeleton.terminal l) ha hb al au bl bu
  rw [hm,clockCommonDepth_of_descendants G.tree v w (G.labels i) (G.labels l) vi wl,G.schedule.1.map_max,
    G.schedule.1.map_max,terminals,← atime,← btime,H.skeleton.ends,H.skeleton.ends]

end SKUpper.Route.MarkedHeat
