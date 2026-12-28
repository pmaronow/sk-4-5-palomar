module
public import SKUpper.Marked.GenealogyAppendPoints
public import SKUpper.Marked.GenealogyGraftEdges

public section
noncomputable section
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy FieldStep

namespace StructuralGraft
open MarkedSkeleton

variable {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1))

private abbrev v := H.nativeCursor i
private abbrev A := H.skeleton.attachTerminal i
private abbrev J := H.appendOriginalAt i
private abbrev q := H.original.level

private theorem q_zero : q H 0 = 1 := H.original.schedule.2.1

private theorem q_entry : q H (v H i).depth = H.skeleton.level i := H.nativeCursor_level i

private def point (p : List FieldStep) : TreeAddress (A H i).vertices := by
  classical
  exact if h : ∃ n, p = graftFreshPath (v H i) n then
    H.skeleton.attachTerminalFreshPoint i (q H ((v H i).depth-h.choose))
  else if p = nativeVertexPath (v H i) then
    H.skeleton.attachTerminalOldPoint i (i, H.skeleton.level i)
  else if h : ∃ s, p = graftOldPath (v H i) s then
    H.skeleton.attachTerminalOldPoint i (H.contraction.point h.choose)
  else H.skeleton.attachTerminalOldPoint i (H.contraction.point [])

private theorem point_old (p : List FieldStep) :
    point H i (graftOldPath (v H i) p) =
      H.skeleton.attachTerminalOldPoint i (H.contraction.point p) := by
  classical
  have hf : ¬ ∃ n, graftOldPath (v H i) p = graftFreshPath (v H i) n :=
    fun ⟨n, h⟩ => graftOldPath_ne_fresh (v H i) p n h
  have hs := graftOldPath_ne_site (v H i) p
  have h : ∃ s, graftOldPath (v H i) p = graftOldPath (v H i) s := ⟨p,rfl⟩
  have he : h.choose = p := graftOldPath_injective (v H i) h.choose_spec.symm
  simp [point, hf, hs, he]

private theorem point_site :
    point H i (nativeVertexPath (v H i)) =
      H.skeleton.attachTerminalOldPoint i (i, H.skeleton.level i) := by
  have hf : ¬ ∃ n, nativeVertexPath (v H i) = graftFreshPath (v H i) n :=
    fun ⟨n, h⟩ => graftFreshPath_ne_site (v H i) n h.symm
  simp [point, hf]

private theorem point_fresh (n : ℕ) :
    point H i (graftFreshPath (v H i) n) =
      H.skeleton.attachTerminalFreshPoint i (q H ((v H i).depth-n)) := by
  classical
  have h : ∃ m, graftFreshPath (v H i) n = graftFreshPath (v H i) m := ⟨n,rfl⟩
  have he : h.choose = n := graftFreshPath_injective (v H i) h.choose_spec.symm
  simp [point, he]

private theorem fresh_ge_site (n : ℕ) : H.skeleton.level i ≤ q H ((v H i).depth-n) := by
  rw [← H.nativeCursor_level i]
  exact H.original.schedule.1 (Nat.sub_le _ _)

private theorem point_location (p : List FieldStep) (j : ℕ)
    (hp : fieldNodeDepth (J H i).tree p = some j) :
    legalAddress (A H i).after (point H i p) ∧ (point H i p).2 = q H j := by
  change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) p = some j at hp
  cases graftPathOrigin (v H i) hp with
  | old s hs hd =>
    rw [hs, point_old]
    have hl := H.contraction.location s j hd
    exact ⟨((A H i).keepAddress _).mpr hl.1, hl.2⟩
  | site hs hd =>
    rw [hs, hd, point_site]
    exact ⟨((A H i).keepAddress _).mpr (Or.inl rfl), (q_entry H i).symm⟩
  | fresh n hn hs hd =>
    rw [hs, hd, point_fresh]
    exact ⟨H.skeleton.attachTerminalFreshPoint_legal _ _ (fresh_ge_site H i n), by simp⟩

private theorem point_edge (p : List FieldStep) (s : FieldStep) (j j' : ℕ)
    (hp : fieldNodeDepth (J H i).tree p = some j)
    (hp' : fieldNodeDepth (J H i).tree (p ++ [s]) = some j') :
    if q H j = q H j' then point H i (p ++ [s]) = point H i p
    else samePositiveSegment (A H i).after (point H i p) (point H i (p ++ [s])) := by
  change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) p = some j at hp
  change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) (p ++ [s]) = some j' at hp'
  cases graftEdgeOrigin (v H i) hp hp' with
  | old a t ha hd ht hd' =>
    have he := H.contraction.edge a t j j' hd hd'
    have ha' : point H i p = H.skeleton.attachTerminalOldPoint i (H.contraction.point a) :=
      ha ▸ point_old H i a
    have hb : point H i (p ++ [s]) =
        H.skeleton.attachTerminalOldPoint i (H.contraction.point (a ++ [t])) := by
      rcases ht with hb | ⟨hb,hb'⟩
      · rw [hb, point_old]
      · rw [hb, hb', point_site, H.nativeCursor_point]
    rw [ha', hb]
    by_cases htq : q H j = q H j'
    · rw [ite_eq_left htq] at he ⊢
      exact congrArg (H.skeleton.attachTerminalOldPoint i) he
    · rw [ite_eq_right htq] at he ⊢
      exact H.skeleton.attachTerminalOldPoint_segment i he
  | forkLeft ha hb hd hd' =>
    rw [hb, ha, point_site, point_old, H.nativeCursor_point, hd, hd', ite_eq_left rfl]
  | forkRight ha hb hd hd' =>
    rw [hb, ha, point_site, point_fresh, hd, hd', Nat.sub_zero, q_entry,
      attachTerminalFreshPoint_entry, ite_eq_left rfl]
  | fresh n hn ha hb hd hd' =>
    rw [hb, ha, point_fresh, point_fresh, hd, hd']
    by_cases he : q H ((v H i).depth-n) = q H ((v H i).depth-(n+1))
    · rw [ite_eq_left he, he]
    · rw [ite_eq_right he]
      have hnq : (v H i).depth-(n+1) ≤ (v H i).depth-n := by omega
      have hlt := lt_of_le_of_ne (H.original.schedule.1 hnq) he
      exact H.skeleton.attachTerminalFreshPoint_segment i _ _ (fresh_ge_site H i n) hlt

private theorem lift_old_prefix_through_site (c p : List FieldStep)
    (hc : c <+: nativeVertexPath (v H i)) (hp : c <+: p) :
    c <+: graftOldPath (v H i) p := by
  by_cases he : c = nativeVertexPath (v H i)
  · rw [he] at hp ⊢
    exact (graftOldPath_site_prefix_iff _ _).mpr hp
  · have hn : ¬ nativeVertexPath (v H i) <+: c := fun h => he (hc.eq_of_length_le h.length_le)
    have ht := (graftOldPath_prefix_iff (v H i) c p).mpr hp
    rwa [graftOldPath_eq_of_not_prefix _ hn] at ht

private theorem depth_through_site (c : List FieldStep) (d : ℕ)
    (hc : c <+: nativeVertexPath (v H i)) (hd : fieldNodeDepth H.original.tree c = some d) :
    fieldNodeDepth (J H i).tree c = some d := by
  by_cases he : c = nativeVertexPath (v H i)
  · rw [he, nativeVertexPath_depth] at hd
    obtain rfl := Option.some.inj hd
    rw [he]
    exact fieldNodeDepth_graftSite _
  · have hn : ¬ nativeVertexPath (v H i) <+: c := fun h => he (hc.eq_of_length_le h.length_le)
    have ht := fieldNodeDepth_graftOldPath (v H i) c
    rw [graftOldPath_eq_of_not_prefix _ hn] at ht
    exact ht.trans hd

private def CommonPrefix (p r : List FieldStep) (j j' : ℕ) : Prop :=
  ∃ c d, c <+: p ∧ c <+: r ∧ fieldNodeDepth (J H i).tree c = some d ∧
    q H d = q H j ∧ q H d = q H j'

private theorem common_symm {p r : List FieldStep} {j j' : ℕ}
    (h : CommonPrefix H i p r j j') : CommonPrefix H i r p j' j := by
  obtain ⟨c,d,hp,hr,hd,hj,hj'⟩ := h
  exact ⟨c,d,hr,hp,hd,hj',hj⟩

private theorem common_old_site (p r : List FieldStep) (j j' : ℕ)
    (hp : fieldNodeDepth H.original.tree p = some j)
    (hr : nativeVertexPath (v H i) <+: r)
    (hpt : H.contraction.point p = (i, H.skeleton.level i))
    (ht : q H j' = H.skeleton.level i) :
    CommonPrefix H i (graftOldPath (v H i) p) r j j' := by
  obtain ⟨c,a,b,d,ha,hb,hd,hj,hv⟩ :=
    H.contraction.zeroOnly p (nativeVertexPath (v H i)) j (v H i).depth
      hp (nativeVertexPath_depth (v H i)) (hpt.trans (H.nativeCursor_point i).symm)
  have hpc : c <+: p := ⟨a,ha.symm⟩
  have hsc : c <+: nativeVertexPath (v H i) := ⟨b,hb.symm⟩
  exact ⟨c,d,lift_old_prefix_through_site H i c p hsc hpc,hsc.trans hr,
    depth_through_site H i c d hsc hd,hj,hv.trans ((H.nativeCursor_level i).trans ht.symm)⟩

private theorem common_at_site (p r : List FieldStep) (j j' : ℕ)
    (hp : nativeVertexPath (v H i) <+: p) (hr : nativeVertexPath (v H i) <+: r)
    (hj : q H j = H.skeleton.level i) (hj' : q H j' = H.skeleton.level i) :
    CommonPrefix H i p r j j' :=
  ⟨_, (v H i).depth,hp,hr,fieldNodeDepth_graftSite _,(H.nativeCursor_level i).trans hj.symm,
    (H.nativeCursor_level i).trans hj'.symm⟩

private theorem common_fresh_prefix (n m : ℕ) (h : n ≤ m) :
    graftFreshPath (v H i) n <+: graftFreshPath (v H i) m := by
  unfold graftFreshPath
  rw [List.prefix_append_right_inj, List.cons_prefix_cons]
  refine ⟨rfl, ?_⟩
  rw [← Nat.add_sub_of_le h, List.replicate_add]
  exact List.prefix_append _ _

private theorem common_old_old (p r : List FieldStep) (j j' : ℕ)
    (hp : fieldNodeDepth H.original.tree p = some j)
    (hr : fieldNodeDepth H.original.tree r = some j') (he : H.contraction.point p = H.contraction.point r) :
    CommonPrefix H i (graftOldPath (v H i) p) (graftOldPath (v H i) r) j j' := by
  obtain ⟨c,a,b,d,ha,hb,hd,hj,hj'⟩ := H.contraction.zeroOnly p r j j' hp hr he
  exact ⟨graftOldPath (v H i) c,d,(graftOldPath_prefix_iff _ _ _).mpr ⟨a,ha.symm⟩,
    (graftOldPath_prefix_iff _ _ _).mpr ⟨b,hb.symm⟩,
    (fieldNodeDepth_graftOldPath _ _).trans hd,hj,hj'⟩

private theorem common_fresh_fresh (n m : ℕ) (hn : n ≤ (v H i).depth)
    (hm : m ≤ (v H i).depth) (he : q H ((v H i).depth-n) = q H ((v H i).depth-m)) :
    CommonPrefix H i (graftFreshPath (v H i) n) (graftFreshPath (v H i) m)
      ((v H i).depth-n) ((v H i).depth-m) := by
  rcases le_total n m with h | h
  · exact ⟨_, (v H i).depth-n,List.prefix_rfl,common_fresh_prefix H i n m h,
      fieldNodeDepth_graftFreshPath _ _ hn,rfl,he⟩
  · exact ⟨_, (v H i).depth-m,common_fresh_prefix H i m n h,List.prefix_rfl,
      fieldNodeDepth_graftFreshPath _ _ hm,he.symm,rfl⟩

private theorem point_common (p r : List FieldStep) (j j' : ℕ)
    (hp : fieldNodeDepth (J H i).tree p = some j) (hr : fieldNodeDepth (J H i).tree r = some j')
    (he : point H i p = point H i r) :
    CommonPrefix H i p r j j' := by
  change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) p = some j at hp
  change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) r = some j' at hr
  cases graftPathOrigin (v H i) hp with
  | old a ha hd =>
    rw [ha, point_old] at he
    rw [ha]
    cases graftPathOrigin (v H i) hr with
    | old b hb hd' =>
      rw [hb, point_old] at he
      rw [hb]
      exact common_old_old H i a b j j' hd hd' (H.skeleton.attachTerminalOldPoint_injective i he)
    | site hb hj' =>
      rw [hb, point_site] at he
      rw [hb]
      exact common_old_site H i a _ j j' hd List.prefix_rfl
        (H.skeleton.attachTerminalOldPoint_injective i he) (hj' ▸ H.nativeCursor_level i)
    | fresh n hn hb hj' =>
      rw [hb, point_fresh] at he
      have hh := H.skeleton.attachTerminalFreshPoint_eq_old i _ (fresh_ge_site H i n) _ he.symm
      rw [hb]
      exact common_old_site H i a _ j j' hd (graftSite_prefix_fresh _ _) hh.2 (hj' ▸ hh.1)
  | site ha hj =>
    rw [ha, point_site] at he
    rw [ha]
    cases graftPathOrigin (v H i) hr with
    | old b hb hd' =>
      rw [hb, point_old] at he
      rw [hb]
      exact common_symm H i (common_old_site H i b _ j' j hd' List.prefix_rfl
        (H.skeleton.attachTerminalOldPoint_injective i he.symm) (hj ▸ H.nativeCursor_level i))
    | site hb hj' =>
      rw [hb]
      exact common_at_site H i _ _ j j' List.prefix_rfl List.prefix_rfl
        (hj ▸ H.nativeCursor_level i) (hj' ▸ H.nativeCursor_level i)
    | fresh n hn hb hj' =>
      rw [hb, point_fresh] at he
      have hh := H.skeleton.attachTerminalFreshPoint_eq_old i _ (fresh_ge_site H i n) _ he.symm
      rw [hb]
      exact common_at_site H i _ _ j j' List.prefix_rfl (graftSite_prefix_fresh _ _)
        (hj ▸ H.nativeCursor_level i) (hj' ▸ hh.1)
  | fresh n hn ha hj =>
    rw [ha, point_fresh] at he
    rw [ha]
    cases graftPathOrigin (v H i) hr with
    | old b hb hd' =>
      rw [hb, point_old] at he
      have hh := H.skeleton.attachTerminalFreshPoint_eq_old i _ (fresh_ge_site H i n) _ he
      rw [hb]
      exact common_symm H i (common_old_site H i b _ j' j hd'
        (graftSite_prefix_fresh _ _) hh.2 (hj ▸ hh.1))
    | site hb hj' =>
      rw [hb, point_site] at he
      have hh := H.skeleton.attachTerminalFreshPoint_eq_old i _ (fresh_ge_site H i n) _ he
      rw [hb]
      exact common_at_site H i _ _ j j' (graftSite_prefix_fresh _ _) List.prefix_rfl
        (hj ▸ hh.1) (hj' ▸ H.nativeCursor_level i)
    | fresh m hm hb hj' =>
      rw [hb, point_fresh] at he
      have ht := congrArg Prod.snd he
      simp only [attachTerminalFreshPoint_time] at ht
      rw [hb, hj, hj']
      exact common_fresh_fresh H i n m hn hm ht

private theorem terminalNode_graft_old {d : ℕ} {T : FiniteTerminalGenealogy d}
    (w : FiniteCascadeRecordVertex T) (a : SpinAddress T) :
    terminalNode (finiteCascadeVertexGraft w) (finiteCascadeVertexGraftOldLeaf w a) =
      graftOldPath w (terminalNode T a) := by
  induction w with
  | root T => simp [graftOldPath, terminalNode]
  | child w ih => simp [graftOldPath, terminalNode, ih]
  | left w ih => cases a <;> simp [graftOldPath, terminalNode, ih]
  | right w ih => cases a <;> simp [graftOldPath, terminalNode, ih]

private theorem terminalNode_linear (d : ℕ) :
    terminalNode (finiteCascadeLinearTerminalTree d) (finiteCascadeLinearLeaf d) =
      List.replicate d FieldStep.advance := by
  induction d with
  | zero => simp [terminalNode]
  | succ d ih => simp [terminalNode, List.replicate_succ, ih]

private theorem terminalNode_graft_new {d : ℕ} {T : FiniteTerminalGenealogy d}
    (w : FiniteCascadeRecordVertex T) :
    terminalNode (finiteCascadeVertexGraft w) (finiteCascadeVertexGraftNewLeaf w) =
      graftFreshPath w w.depth := by
  induction w with
  | root T => simp [terminalNode, graftFreshPath, nativeVertexPath, terminalNode_linear]
  | child w ih =>
    simpa [terminalNode, graftFreshPath, nativeVertexPath] using congrArg (FieldStep.advance :: ·) ih
  | left w ih =>
    simpa [terminalNode, graftFreshPath, nativeVertexPath] using congrArg (left :: ·) ih
  | right w ih =>
    simpa [terminalNode, graftFreshPath, nativeVertexPath] using congrArg (right :: ·) ih

def contraction : FieldContraction (H.skeleton.attachTerminal i).after (H.appendOriginalAt i) where
  point := point H i
  root := by
    by_cases he : nativeVertexPath (v H i) = []
    · rw [← he, point_site, ← H.nativeCursor_point i, he, H.contraction.root]
      exact Prod.ext (H.skeleton.attachTerminal_keep_root i) rfl
    · have hn : ¬ nativeVertexPath (v H i) <+: [] := fun h => he (h.eq_of_length_le (Nat.zero_le _))
      have ht := graftOldPath_eq_of_not_prefix (v H i) hn
      calc
        point H i [] = point H i (graftOldPath (v H i) []) := congrArg (point H i) ht.symm
        _ = (0,0) := by
          rw [point_old, H.contraction.root]
          exact Prod.ext (H.skeleton.attachTerminal_keep_root i) rfl
  location := point_location H i
  onto := by
    intro u
    rcases (A H i).allVertices u with ⟨j,rfl⟩ | rfl
    · obtain ⟨p,d,hp,hj⟩ := H.contraction.onto j
      refine ⟨graftOldPath (v H i) p,d,(fieldNodeDepth_graftOldPath _ _).trans hp,?_⟩
      rw [point_old, hj]
      exact Prod.ext rfl ((A H i).keepLevel j).symm
    · refine ⟨graftFreshPath (v H i) (v H i).depth,0,?_ ,?_⟩
      · change fieldNodeDepth (finiteCascadeVertexGraft (v H i)) _ = _
        simpa using (fieldNodeDepth_graftFreshPath (v H i) (v H i).depth le_rfl)
      · rw [point_fresh, Nat.sub_self, q_zero, attachTerminalFreshPoint_end,
          (A H i).after.ends]
  edge := point_edge H i
  zeroOnly := by
    intro p r j j' hp hr he
    obtain ⟨c,d,⟨a,ha⟩,⟨b,hb⟩,hd,hj,hj'⟩ := point_common H i p r j j' hp hr he
    exact ⟨c,a,b,d,ha.symm,hb.symm,hd,hj,hj'⟩
  terminals := by
    intro a
    induction a using Fin.lastCases with
    | last =>
      change point H i (terminalNode _ ((Marked.appendTerminal H.original (v H i)).labels (Fin.last k))) =
        ((A H i).after.terminal (Fin.last k),1)
      rw [Marked.appendTerminal_new]
      change point H i (terminalNode (finiteCascadeVertexGraft (v H i))
        (finiteCascadeVertexGraftNewLeaf (v H i))) = _
      rw [terminalNode_graft_new, point_fresh, Nat.sub_self, q_zero, attachTerminalFreshPoint_end]
    | cast a =>
      change point H i (terminalNode _ ((Marked.appendTerminal H.original (v H i)).labels a.castSucc)) =
        ((A H i).after.terminal a.castSucc,1)
      rw [Marked.appendTerminal_old]
      change point H i (terminalNode (finiteCascadeVertexGraft (v H i))
        (finiteCascadeVertexGraftOldLeaf (v H i) (H.original.labels a))) = _
      rw [terminalNode_graft_old, point_old, H.contraction.terminals, (A H i).keepOld]
      rfl

theorem contraction_old_path (p : List FieldStep) :
    (contraction H i).point (graftOldPath (H.nativeCursor i) p) =
      H.skeleton.attachTerminalOldPoint i (H.contraction.point p) :=
  point_old H i p

theorem contraction_site_point :
    (contraction H i).point (nativeVertexPath (H.nativeCursor i)) =
      H.skeleton.attachTerminalOldPoint i (i, H.skeleton.level i) :=
  point_site H i

end StructuralGraft
end SKUpper
