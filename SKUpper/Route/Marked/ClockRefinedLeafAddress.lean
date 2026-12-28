module
public import SKUpper.Route.Marked.ClockVertexDescendants
public import SKUpper.Route.Marked.ClockRefinedAddressMap
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
namespace SKUpper.Route.MarkedHeat
open private ancestor_of_terminal_prefix crossing_bounds ancestry_level ancestry_parent' from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

private theorem paddedCarry {v d : ℕ} (T : FiniteTerminalGenealogy d) (q : ℕ → Level)
    (i : Fin (v+1)) (old : FiniteCascadeRecordVertex T → TreeAddress v) (l : ObservationLeaf T)
    (P : TreeAddress v → ℕ → Prop)
    (h : ∀ x, vertexCarriesLeaf T x l → P (old x) x.depth) (n : ℕ)
    (hn : ∀ m, d < m → m ≤ d+n → P (i,q m) m)
    (x : FiniteCascadeRecordVertex (observationTreePad T n))
    (hx : vertexCarriesLeaf (observationTreePad T n) x (observationPadLeafEmbed T n l)) :
    P (paddedVertexAddress T i q old n x) x.depth := by
  induction n with
  | zero => exact h x hx
  | succ n ih =>
    cases x with
    | root => exact hn _ (by omega) (by omega)
    | child x => exact ih (fun m hm hle => hn m hm (by omega)) x hx

private theorem legal_closed {v k : ℕ} (T : MarkedSkeleton v k) {a : TreeAddress v} (h : legalAddress T a) :
    T.level (T.parent a.1) ≤ a.2 ∧ a.2 ≤ T.level a.1 := by
  rcases h with e|p
  · exact ⟨(ancestry_level (ancestry_parent' T a.1)).trans_eq e.symm,e.le⟩
  · exact ⟨p.1.le,p.2.le⟩

private def VertexLeafAddress {k : ℕ} (H : HistoryTree k) (l : Fin k) (q : ℕ → Level)
    (a : TreeAddress H.vertices) (d : ℕ) : Prop :=
  onAncestry H.skeleton a.1 (H.skeleton.terminal l) ∧
    H.skeleton.level (H.skeleton.parent a.1) ≤ a.2 ∧ a.2 ≤ H.skeleton.level a.1 ∧ a.2 = q d

private theorem oldRoot {k d : ℕ} (H : HistoryTree k) (p : List FieldStep) (l : Fin k)
    (hp : fieldNodeDepth H.original.tree p = some d) (hl : p <+: terminalNode H.original.tree (H.original.labels l))
    {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j) :
    VertexLeafAddress H l (C.refinedLevel H.original.level) (H.contraction.point p) (observationRefinementDepth C.padding d) := by
  obtain ⟨leg,e⟩ := H.contraction.location p d hp
  have hc := legal_closed H.skeleton leg
  exact ⟨ancestor_of_terminal_prefix H p l hl,hc.1,hc.2,by rw [e,C.refinementDepth,C.oldLevel]⟩

private theorem interval_bounds {k d : ℕ} (H : HistoryTree k) (p : List FieldStep)
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d) :
    let i := (H.contraction.point (p++[.advance])).1
    H.skeleton.level (H.skeleton.parent i) ≤ H.original.level (d+1) ∧
      H.original.level d ≤ H.skeleton.level i := by
  by_cases he : H.original.level (d+1) = H.original.level d
  · obtain ⟨leg,e⟩ := H.contraction.location _ _ hc
    simpa only [← e,he] using legal_closed H.skeleton leg
  exact crossing_bounds H hp hc ((H.original.schedule.1 (Nat.le_succ d)).lt_of_ne he)

private theorem node_nil {d : ℕ} (T : FiniteTerminalGenealogy d) : fieldNodeDepth T [] = some d := by cases T <;> rfl

private theorem forkCases {d : ℕ} {T U : FiniteTerminalGenealogy d}
    (P : FiniteCascadeRecordVertex (.fork T U) → Prop) (root : P (.root _))
    (left : ∀ x, P (.left x)) (right : ∀ x, P (.right x))
    (x : FiniteCascadeRecordVertex (.fork T U)) : P x := by
  cases x with
  | root => exact root
  | left v => exact left v
  | right v => exact right v

private theorem refineCarriesAddress {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j)
    {k : ℕ} (H : HistoryTree k) {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep)
    (hd : ∀ r, fieldNodeDepth H.original.tree (p++r) = fieldNodeDepth T r)
    (l : ObservationLeaf T) (i : Fin k) (path : terminalNode H.original.tree (H.original.labels i) = p++terminalNode T l)
    (x : FiniteCascadeRecordVertex (observationRefineTree C.padding T))
    (hx : vertexCarriesLeaf _ x (observationRefinementLeafEmbed C.padding T l)) :
    VertexLeafAddress H i (C.refinedLevel H.original.level) (C.vertexAddress H T p x) x.depth := by
  induction T generalizing p with
  | leaf =>
    cases x
    exact oldRoot H p i ((by simpa only [List.append_nil,node_nil] using hd []) : fieldNodeDepth H.original.tree p = some 0)
      ⟨_,path.symm⟩ C
  | @advance d T ih =>
    have hp : fieldNodeDepth H.original.tree p = some (d+1) := by simpa [fieldNodeDepth] using hd []
    have hd' (r) : fieldNodeDepth H.original.tree ((p++[.advance])++r) = fieldNodeDepth T r := by
      rw [List.append_assoc]; exact hd (.advance::r)
    have hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d := by
      simpa only [List.append_nil,node_nil] using hd' []
    have path' : terminalNode H.original.tree (H.original.labels i) = (p++[.advance])++terminalNode T l := by
      simpa only [List.append_assoc,List.singleton_append,terminalNode,Sum.elim_inl,Sum.elim_inr] using path
    cases x with
    | root => exact oldRoot H p i hp ⟨_,path.symm⟩ C
    | child x =>
      apply paddedCarry _ _ _ _ (observationRefinementLeafEmbed C.padding T l)
        (VertexLeafAddress H i (C.refinedLevel H.original.level)) (ih _ hd' l path') _ _ x hx
      intro m hm hle
      obtain ⟨lo,up⟩ := interval_bounds H p hp hc
      have low : C.refinedLevel H.original.level (observationRefinementDepth C.padding (d+1)) ≤ C.refinedLevel H.original.level m :=
        C.refinedLevel_antitone H.original.schedule.1 (by change m ≤ observationRefinementDepth C.padding d + C.padding d + 1; omega)
      have high := C.refinedLevel_antitone H.original.schedule.1 hm.le
      rw [C.refinementDepth,C.oldLevel] at low high
      exact ⟨ancestor_of_terminal_prefix H _ i ⟨_,path'.symm⟩,lo.trans low,high.trans up,rfl⟩
  | @fork d T U ht hu =>
    have hp : fieldNodeDepth H.original.tree p = some d := by simpa [fieldNodeDepth] using hd []
    revert hx
    refine forkCases (T := observationRefineTree C.padding T) (U := observationRefineTree C.padding U)
      (fun x => vertexCarriesLeaf _ x (observationRefinementLeafEmbed C.padding (.fork T U) l) →
        VertexLeafAddress H i (C.refinedLevel H.original.level) (C.vertexAddress H (.fork T U) p x) x.depth)
      ?_ ?_ ?_ x
    · intro _
      exact oldRoot H p i hp ⟨_,path.symm⟩ C
    · intro x hx
      cases l with
      | inr l => exact False.elim hx
      | inl l =>
        change VertexLeafAddress H i (C.refinedLevel H.original.level) (C.vertexAddress H T (p++[FieldStep.left]) x) x.depth
        apply ht (p++[FieldStep.left]) _ l _ x hx
        · intro r; rw [List.append_assoc]; exact hd (.left::r)
        · simpa only [List.append_assoc,List.singleton_append,terminalNode,Sum.elim_inl,Sum.elim_inr] using path
    · intro x hx
      cases l with
      | inl l => exact False.elim hx
      | inr l =>
        change VertexLeafAddress H i (C.refinedLevel H.original.level) (C.vertexAddress H U (p++[FieldStep.right]) x) x.depth
        apply hu (p++[FieldStep.right]) _ l _ x hx
        · intro r; rw [List.append_assoc]; exact hd (.right::r)
        · simpa only [List.append_assoc,List.singleton_append,terminalNode,Sum.elim_inl,Sum.elim_inr] using path

theorem ClockRefinementGrid.vertexAddress_on_descendant {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ}
    (C : ClockRefinementGrid M j) {k : ℕ} (H : HistoryTree k)
    (x : FiniteCascadeRecordVertex (C.refine H.original).tree) (i : Fin k)
    (hx : vertexCarriesLeaf _ x ((C.refine H.original).labels i)) :
    let a := C.vertexAddress H H.original.tree [] x
    onAncestry H.skeleton a.1 (H.skeleton.terminal i) ∧
      H.skeleton.level (H.skeleton.parent a.1) ≤ a.2 ∧ a.2 ≤ H.skeleton.level a.1 ∧
      a.2 = (C.refine H.original).level x.depth :=
  refineCarriesAddress C H H.original.tree [] (fun _ => rfl) (H.original.labels i) i rfl x hx

end SKUpper.Route.MarkedHeat
