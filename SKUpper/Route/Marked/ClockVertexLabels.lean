module
public import SKUpper.Route.Marked.ClockVertexDescendants
public import SKUpper.Marked.GenealogyVertex

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
namespace SKUpper.Route.MarkedHeat

theorem vertexCarriesLeaf_iff_prefix {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (l : ObservationLeaf T) :
    vertexCarriesLeaf T v l ↔ nativeVertexPath v <+: terminalNode T l := by
  induction v with
  | root T => cases T <;> simp [vertexCarriesLeaf,advanceVertexReadout,forkVertexReadout,nativeVertexPath]
  | child v ih =>
    simpa only [vertexCarriesLeaf,advanceVertexReadout,nativeVertexPath,terminalNode,List.cons_prefix_cons,true_and] using ih l
  | left v ih =>
    cases l with
    | inl l =>
      simpa only [vertexCarriesLeaf,forkVertexReadout,Sum.elim_inl,nativeVertexPath,terminalNode,List.cons_prefix_cons,true_and] using ih l
    | inr l => simp [vertexCarriesLeaf,forkVertexReadout,nativeVertexPath,terminalNode,List.cons_prefix_cons]
  | right v ih =>
    cases l with
    | inl l => simp [vertexCarriesLeaf,forkVertexReadout,nativeVertexPath,terminalNode,List.cons_prefix_cons]
    | inr l =>
      simpa only [vertexCarriesLeaf,forkVertexReadout,Sum.elim_inr,nativeVertexPath,terminalNode,List.cons_prefix_cons,true_and] using ih l

def clockVertexLabel {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree) : Fin k :=
  G.labels.symm (Classical.choose (vertexCarriesLeaf_exists G.tree v))

theorem clockVertexLabel_carries {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree) :
    vertexCarriesLeaf G.tree v (G.labels (clockVertexLabel G v)) := by
  simpa only [clockVertexLabel,Equiv.apply_symm_apply] using (Classical.choose_spec (vertexCarriesLeaf_exists G.tree v))

theorem clockVertexLabel_prefix {k : ℕ} (G : OriginalTree k) (v : FiniteCascadeRecordVertex G.tree) :
    nativeVertexPath v <+: terminalNode G.tree (G.labels (clockVertexLabel G v)) :=
  (vertexCarriesLeaf_iff_prefix _ _).mp (clockVertexLabel_carries G v)

end SKUpper.Route.MarkedHeat
