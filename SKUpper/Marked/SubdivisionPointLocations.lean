module
public import SKUpper.Marked.SubdivisionOrigins
public import SKUpper.Marked.SubdivisionSegments
public import SKUpper.Marked.SubdivisionPathOrder

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

variable {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val)

private theorem count_parent {p : List FieldStep} (h : fieldNodeDepth H.original.tree p = some (n.val+1)) :
    p.count .advance = skip n := by
  have c := node_count H.original.tree h
  unfold skip; omega

theorem contracted_old (p : List FieldStep) :
    contractedPoint H a n (doubleAdvance (skip n) p) = point a.1 a.2 (H.contraction.point p) := by
  have h : (doubleAdvance (skip n) p).count FieldStep.advance ≠ skip n+1 := by
    rw [count_double]; split <;> omega
  simp only [contractedPoint,undouble_double,ite_eq_right h]

theorem contracted_middle (p : List FieldStep) (hp : fieldNodeDepth H.original.tree p = some (n.val+1)) :
    contractedPoint H a n (p++[FieldStep.advance]) = point a.1 a.2 ((H.contraction.point (p++[FieldStep.advance])).1,a.2) := by
  have c := count_parent H n hp
  have cc : (p++[FieldStep.advance]).count FieldStep.advance = skip n+1 := by simp [c]
  simp only [contractedPoint,undouble_middle _ _ c,ite_eq_left cc]

local notation "S" => skeleton (HistoryTree.skeleton H) (Prod.fst a) (Prod.snd a) lo hi
local notation "G" => original (HistoryTree.original H) n (Prod.snd a) (LT.lt.le l) u

include l u in
theorem middle_legal (p : List FieldStep) (hp : fieldNodeDepth H.original.tree p = some (n.val+1))
    (hc : fieldNodeDepth H.original.tree (p++[FieldStep.advance]) = some n.val) :
    legalAddress H.skeleton ((H.contraction.point (p++[FieldStep.advance])).1,a.2) := by
  obtain ⟨lp,tp⟩ := H.contraction.location _ _ hp
  obtain ⟨lc,tc⟩ := H.contraction.location _ _ hc
  have old := H.contraction.edge p .advance _ _ hp hc
  rw [ite_eq_right (l.trans_le u).ne] at old
  exact interpolate_legal H.skeleton lp lc old (tp.symm ▸ l) (tc.symm ▸ u)

theorem contracted_location (p : List FieldStep) (j : ℕ) (h : fieldNodeDepth (G).tree p = some j) :
    legalAddress S (contractedPoint H a n p) ∧ (contractedPoint H a n p).2 = (G).level j := by
  rcases origin H.original.tree n h with ⟨p,j,hp⟩ | ⟨p,hp,hc⟩
  · rw [contracted_old]
    obtain ⟨legal,time⟩ := H.contraction.location _ _ hp
    exact ⟨point_legal H.skeleton a.1 a.2 lo hi legal,time.trans (old_level _ _ _ _).symm⟩
  · rw [contracted_middle H a n p hp]
    exact ⟨point_legal H.skeleton a.1 a.2 lo hi (middle_legal H a n l u p hp hc),
      (splitSchedule_mid _ _ _).symm⟩

include lo hi in
theorem contracted_root : contractedPoint H a n [] = (0,0) := by
  rw [show ([] : List FieldStep) = doubleAdvance (skip n) [] from rfl,contracted_old,H.contraction.root]
  have hn := child_ne_root H.skeleton a.1 a.2 lo hi
  simp [point,Ne.symm hn,keep_zero _ hn]

theorem middle_node {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin d) {p : List FieldStep}
    (hp : fieldNodeDepth T p = some (n.val+1)) (hc : fieldNodeDepth T (p++[FieldStep.advance]) = some n.val) :
    fieldNodeDepth (splitTree T n) (p++[FieldStep.advance]) = some (n.val+1) := by
  have count := node_count T hp
  have c : p.count .advance = skip n := by unfold skip; omega
  have he := old_node T n hc
  rw [double_middle_child _ _ c] at he
  obtain ⟨m,hm⟩ := node_prefix (splitTree T n) (p++[FieldStep.advance]) [FieldStep.advance] he
  have h1 := node_count _ hm
  simp only [List.count_append,List.count_singleton_self] at h1
  have hh := n.isLt
  have em : m = n.val+1 := by omega
  exact em ▸ hm

theorem contracted_onto (j : Fin (H.vertices+2)) :
    ∃ p d, fieldNodeDepth (G).tree p = some d ∧ contractedPoint H a n p = (j,(S).level j) := by
  rcases eq_or_ne j (pivot a.1) with rfl | h
  · obtain ⟨p,hp,hc,he⟩ := crossing_at_point H a lo hi n l u
    refine ⟨p++[FieldStep.advance],n.val+1,middle_node H.original.tree n hp hc,?_⟩
    rw [contracted_middle H a n p hp,he,point_pivot]
    exact Prod.ext rfl (level_pivot _ _ _).symm
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
    obtain ⟨p,d,hp,he⟩ := H.contraction.onto b
    refine ⟨_,_,old_node H.original.tree n hp,?_⟩
    rw [contracted_old,he,point_vertex H.skeleton a.1 a.2 hi]
    exact Prod.ext rfl (level_keep _ _ _ _).symm

end SKUpper.Subdivision
