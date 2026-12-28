module
public import SKUpper.Marked.SubdivisionPaths
public import SKUpper.Marked.SubdivisionAncestry

@[expose] public section
noncomputable section
namespace SKUpper.Subdivision
open FourPapersCommon FiniteTerminalGenealogy FieldStep

theorem node_prefix {d : ℕ} (T : FiniteTerminalGenealogy d) (p r : List FieldStep) {b : ℕ}
    (h : fieldNodeDepth T (p++r) = some b) : ∃ j, fieldNodeDepth T p = some j := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p => cases e <;> simp [fieldNodeDepth] at h
  | advance U ih =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p =>
      cases e with
      | advance => exact ih p h
      | left => simp [fieldNodeDepth] at h
      | right => simp [fieldNodeDepth] at h
  | fork U V ihu ihv =>
    cases p with
    | nil => exact ⟨_,rfl⟩
    | cons e p =>
      cases e with
      | advance => simp [fieldNodeDepth] at h
      | left => exact ihu p h
      | right => exact ihv p h

theorem node_prefix_depth {d : ℕ} (T : FiniteTerminalGenealogy d) {p z : List FieldStep}
    {j b : ℕ} (hp : fieldNodeDepth T p = some j) (hz : fieldNodeDepth T z = some b) (pre : p <+: z) : b ≤ j := by
  obtain ⟨r,rfl⟩ := pre
  have h1 := node_count T hp
  have h2 := node_count T hz
  rw [List.count_append] at h2
  omega

theorem upper_prefix_eq {k : ℕ} (G : OriginalTree k) {p c : List FieldStep} {n j : ℕ}
    (hp : fieldNodeDepth G.tree p = some (n+1)) (hc : fieldNodeDepth G.tree c = some j)
    (hpre : c <+: p++[.advance]) (hl : G.level (n+1) < G.level j) : c = p++[.advance] := by
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append p [.advance]) with h | h
  · have hle := G.schedule.1 (node_prefix_depth G.tree hc hp h)
    exact (hl.not_ge hle).elim
  · apply hpre.eq_of_length_le
    by_contra hn
    have le := h.length_le
    simp only [List.length_append,List.length_singleton] at hn
    have he : p = c := h.eq_of_length_le (by omega)
    subst c
    have hj := Option.some.inj (hp.symm.trans hc)
    exact (hl.ne (congrArg G.level hj)).elim

theorem exists_crossing (s : ℕ) (p : List FieldStep) (h : s < p.count .advance) :
    ∃ l r, p = l++(.advance::r) ∧ l.count .advance = s := by
  induction p generalizing s with
  | nil => simp at h
  | cons e p ih =>
    cases e with
    | left =>
      obtain ⟨l,r,he,hl⟩ := ih s (by simpa [List.count_cons] using h)
      exact ⟨.left::l,r,congrArg (.left::·) he,by simpa [List.count_cons] using hl⟩
    | right =>
      obtain ⟨l,r,he,hl⟩ := ih s (by simpa [List.count_cons] using h)
      exact ⟨.right::l,r,congrArg (.right::·) he,by simpa [List.count_cons] using hl⟩
    | advance =>
      cases s with
      | zero => exact ⟨[],p,rfl,rfl⟩
      | succ s =>
        obtain ⟨l,r,he,hl⟩ := ih s (by simpa using h)
        exact ⟨.advance::l,r,congrArg (.advance::·) he,by simp [hl]⟩

theorem ancestor_level {v k : ℕ} (T : MarkedSkeleton v k) {a b : Fin (v+1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨m,hm,rfl⟩ := h
  clear hm
  induction m with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases ez : ascend T b n = 0
    · simpa only [ascend,ez,T.rootParent] using ih
    · exact (T.parentEarlier _ ez).2.le.trans ih

theorem contracted_prefix {k : ℕ} (H : HistoryTree k) (p r : List FieldStep) {j : ℕ}
    (h : fieldNodeDepth H.original.tree (p++r) = some j) :
    onAncestry H.skeleton (H.contraction.point p).1 (H.contraction.point (p++r)).1 := by
  induction r using List.reverseRecOn generalizing j with
  | nil => simpa using ancestry_refl H.skeleton (H.contraction.point p).1
  | append_singleton xs e ih =>
    rw [← List.append_assoc] at h ⊢
    obtain ⟨n,hn⟩ := node_prefix H.original.tree (p++xs) [e] h
    apply ancestry_trans H.skeleton (ih hn)
    have edge := H.contraction.edge (p++xs) e n j hn h
    split at edge
    · rw [edge]; exact ancestry_refl _ _
    · rcases edge.2 with he | ⟨_,_,he⟩
      · rw [he]; exact ancestry_refl _ _
      · rw [← he]; exact ancestry_parent _ _

theorem crossing_at_point {k : ℕ} (H : HistoryTree k) (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (l : H.original.level (n.val+1) < a.2) (u : a.2 ≤ H.original.level n.val) :
    ∃ p, fieldNodeDepth H.original.tree p = some (n.val+1) ∧
      fieldNodeDepth H.original.tree (p++[.advance]) = some n.val ∧
      (H.contraction.point (p++[.advance])).1 = a.1 := by
  obtain ⟨z,j,hz,ez⟩ := H.contraction.onto a.1
  have hlev : H.skeleton.level a.1 = H.original.level j :=
    (congrArg Prod.snd ez).symm.trans (H.contraction.location z j hz).2
  have hj : j ≤ n.val := by
    by_contra! e
    exact (hi.trans_le (hlev.symm ▸ H.original.schedule.1 e)).not_ge l.le
  have count := node_count H.original.tree hz
  have hc : skip n < z.count .advance := by unfold skip; have hd := n.isLt; omega
  obtain ⟨p,r,pe,cp⟩ := exists_crossing _ _ hc
  rw [pe] at hz ez
  have hz' : fieldNodeDepth H.original.tree ((p++[.advance])++r) = some j := by simpa using hz
  obtain ⟨v,hv⟩ := node_prefix H.original.tree (p++[.advance]) r hz'
  obtain ⟨w,hw⟩ := node_prefix H.original.tree p [.advance] hv
  have cv := node_count H.original.tree hv
  have cw := node_count H.original.tree hw
  simp only [List.count_append,List.count_singleton_self] at cv
  have hd := n.isLt
  unfold skip at cp
  obtain rfl : v = n.val := by omega
  obtain rfl : w = n.val+1 := by omega
  refine ⟨p,hw,hv,?_⟩
  have he := contracted_prefix H (p++[.advance]) r hz'
  have ez' : H.contraction.point ((p++[.advance])++r) = (a.1,H.skeleton.level a.1) := by simpa using ez
  rw [ez'] at he
  by_contra ne
  have hbound := ancestor_level H.skeleton (ancestry_parent_of_ne H.skeleton he ne)
  obtain ⟨legal,physical⟩ := H.contraction.location _ _ hv
  have top : (H.contraction.point (p++[.advance])).2 ≤ H.skeleton.level (H.contraction.point (p++[.advance])).1 :=
    legal.elim (·.le) (fun v => v.2.le)
  exact lo.not_ge (u.trans (physical ▸ top.trans hbound))

end SKUpper.Subdivision
