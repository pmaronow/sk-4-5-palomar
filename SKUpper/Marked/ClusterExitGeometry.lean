module
public import SKUpper.Marked.ClusterInternalPaths

@[expose] public section
noncomputable section

namespace SKUpper.Marked
open FourPapersCommon

private theorem nativeSpin_nonempty {d : ℕ} (T : FiniteTerminalGenealogy d) :
    Nonempty (SpinAddress T) := by
  induction T with
  | leaf => exact ⟨()⟩
  | advance _ ih => exact ih
  | fork _ _ ih _ =>
    obtain ⟨a⟩ := ih
    exact ⟨.inl a⟩

theorem fieldNodeDepth_terminalNode {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) : fieldNodeDepth T (terminalNode T a) = some 0 := by
  induction T with
  | leaf => rfl
  | advance _ ih => exact ih a
  | fork _ _ ih₁ ih₂ =>
    cases a with
    | inl b => exact ih₁ b
    | inr b => exact ih₂ b

theorem nativePath_has_terminal {d j : ℕ} (T : FiniteTerminalGenealogy d)
    (p : List FieldStep) (hp : fieldNodeDepth T p = some j) :
    ∃ a : SpinAddress T, p <+: terminalNode T a := by
  induction T generalizing p with
  | leaf =>
    cases p
    · exact ⟨(),List.nil_prefix⟩
    · simp [fieldNodeDepth] at hp
  | advance T ih =>
    cases p with
    | nil =>
      obtain ⟨a⟩ := nativeSpin_nonempty T
      exact ⟨a,List.nil_prefix⟩
    | cons s p =>
      cases s
      · obtain ⟨a,⟨b,hb⟩⟩ := ih p hp
        refine ⟨a,?_⟩
        simpa only [terminalNode,List.cons_prefix_cons,true_and] using
          (show p <+: terminalNode T a from ⟨b,hb⟩)
      · simp [fieldNodeDepth] at hp
      · simp [fieldNodeDepth] at hp
  | fork U V ihU ihV =>
    cases p with
    | nil =>
      obtain ⟨a⟩ := nativeSpin_nonempty U
      exact ⟨.inl a,List.nil_prefix⟩
    | cons s p =>
      cases s
      · simp [fieldNodeDepth] at hp
      · obtain ⟨a,⟨b,hb⟩⟩ := ihU p hp
        refine ⟨.inl a,?_⟩
        simpa only [terminalNode,Sum.elim_inl,List.cons_prefix_cons,true_and] using
          (show p <+: terminalNode U a from ⟨b,hb⟩)
      · obtain ⟨a,⟨b,hb⟩⟩ := ihV p hp
        refine ⟨.inr a,?_⟩
        simpa only [terminalNode,Sum.elim_inr,List.cons_prefix_cons,true_and] using
          (show p <+: terminalNode V a from ⟨b,hb⟩)

private theorem prefix_of_shared_prefix {α : Type} {p q w : List α}
    (hp : p <+: w) (hq : q <+: w) (hlen : p.length ≤ q.length) : p <+: q := by
  have hpr := List.prefix_iff_eq_take.mp hp
  have hqr := List.prefix_iff_eq_take.mp hq
  apply List.prefix_iff_eq_take.mpr
  rw [hqr,List.take_take,min_eq_left hlen]
  exact hpr

private theorem prefix_level_le {k : ℕ} (G : OriginalTree k) {p q : List FieldStep}
    {d d' : ℕ} (hpre : p <+: q) (hp : fieldNodeDepth G.tree p = some d)
    (hq : fieldNodeDepth G.tree q = some d') : G.level d ≤ G.level d' := by
  obtain ⟨s,hs⟩ := hpre
  rw [← hs] at hq
  obtain ⟨e,he,hle⟩ := fieldNodeDepth_prefix G.tree p s hq
  have hed := Option.some.inj (he.symm.trans hp)
  exact G.schedule.1 (hed ▸ hle)

private theorem legalAddress_le_top {v k : ℕ} {T : MarkedSkeleton v k}
    {a : TreeAddress v} (h : legalAddress T a) : a.2 ≤ T.level a.1 :=
  h.elim Eq.le (fun e => e.2.le)

private theorem differentPoint_edge {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++[s]) = some d)
    (hne : C.point (p++[s]) ≠ C.point p) :
    samePositiveSegment T (C.point p) (C.point (p++[s])) := by
  have ed := C.edge p s j d hp hd
  split_ifs at ed
  · exact False.elim (hne ed)
  · exact ed

private theorem differentIndex_edge {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j) (hd : fieldNodeDepth G.tree (p++[s]) = some d)
    (hne : (C.point (p++[s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧
      (C.point (p++[s])).1 ≠ 0 ∧ T.parent (C.point (p++[s])).1 = (C.point p).1 :=
  (differentPoint_edge C p s hp hd (fun h => hne (congrArg Prod.fst h))).2.resolve_left
    (fun h => hne h.symm)

private theorem reaches_point_top_aux {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (b p : List FieldStep) {d : ℕ}
    (hd : fieldNodeDepth G.tree (p++b) = some d)
    (htop : (C.point (p++b)).2 = T.level (C.point (p++b)).1) :
    ∃ q j, p <+: q ∧ q <+: (p++b) ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = ((C.point p).1,T.level (C.point p).1) := by
  induction b generalizing p with
  | nil =>
    have hp : fieldNodeDepth G.tree p = some d := by simpa only [List.append_nil] using hd
    have hpc : C.point p = ((C.point p).1,T.level (C.point p).1) :=
      Prod.ext rfl (by simpa only [List.append_nil] using htop)
    exact ⟨p,d,List.prefix_refl _,by simp,hp,hpc⟩
  | cons s b ih =>
    let p' := p++[s]
    have hep : p'++b = p++s::b := by simp [p',List.append_assoc]
    have hd' : fieldNodeDepth G.tree (p'++b) = some d := hep.symm ▸ hd
    obtain ⟨j,hp',_⟩ := fieldNodeDepth_prefix G.tree p' b hd'
    by_cases hsame : (C.point p').1 = (C.point p).1
    · obtain ⟨q,j,hpre,hsub,hq,hqC⟩ := ih p' hd' (hep.symm ▸ htop)
      exact ⟨q,j,(List.prefix_append p [s]).trans hpre,hep ▸ hsub,hq,
        hqC.trans (by rw [hsame])⟩
    · obtain ⟨j',hp,_⟩ := fieldNodeDepth_prefix G.tree p [s] hp'
      have ht := (differentIndex_edge C p s hp hp' hsame).1
      exact ⟨p,j',List.prefix_refl _,List.prefix_append _ _,hp,Prod.ext rfl ht⟩

theorem nativePath_reaches_top {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) :
    ∃ q j, p <+: q ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = ((C.point p).1,T.level (C.point p).1) := by
  obtain ⟨s,b,hb⟩ := nativePath_has_terminal G.tree p hp
  let i := G.labels.symm s
  have hlabel : G.labels i = s := G.labels.apply_symm_apply s
  have hterm : C.point (p++b) = (T.terminal i,1) := by
    rw [hb,← hlabel,C.terminals]
  have hd : fieldNodeDepth G.tree (p++b) = some 0 := hb.symm ▸ fieldNodeDepth_terminalNode G.tree s
  have htop : (C.point (p++b)).2 = T.level (C.point (p++b)).1 := by
    rw [hterm]
    exact (T.ends i).symm
  obtain ⟨q,j,hpre,_,hq,hqC⟩ := reaches_point_top_aux C b p hd htop
  exact ⟨q,j,hpre,hq,hqC⟩

def NativeFieldExit {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin (v+1)) (e : List FieldStep × FieldStep) : Prop :=
  (∃ d, fieldNodeDepth G.tree (e.1++[e.2]) = some d) ∧
    C.point e.1 = (i,T.level i) ∧ C.point (e.1++[e.2]) ≠ C.point e.1

def nativeFieldExitTarget {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (e : List FieldStep × FieldStep) : Fin (v+1) :=
  (C.point (e.1++[e.2])).1

theorem nativeFieldExit_reducedChild {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) {i : Fin (v+1)} {e : List FieldStep × FieldStep}
    (he : NativeFieldExit C i e) :
    nativeFieldExitTarget C e ≠ 0 ∧ T.parent (nativeFieldExitTarget C e) = i := by
  obtain ⟨⟨d,hd⟩,hpC,hne⟩ := he
  obtain ⟨j,hj,_⟩ := fieldNodeDepth_prefix G.tree e.1 [e.2] hd
  have hseg := differentPoint_edge C e.1 e.2 hj hd hne
  have ht : (C.point (e.1++[e.2])).2 ≤ T.level (nativeFieldExitTarget C e) :=
    legalAddress_le_top (C.location _ d hd).1
  rcases hseg.2 with hs | ⟨_,hne0,hpa⟩
  · change (C.point e.1).1 = nativeFieldExitTarget C e at hs
    rw [hpC] at hs
    have hlt := hseg.1
    rw [hpC] at hlt
    rw [← hs] at ht
    exact False.elim (hlt.not_ge ht)
  · exact ⟨hne0,hpa.trans (congrArg Prod.fst hpC)⟩

private theorem nativeIncomingEdge_exists {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) (hne : (C.point p).1 ≠ 0) :
    ∃ e, NativeFieldExit C (T.parent (C.point p).1) e ∧
      nativeFieldExitTarget C e = (C.point p).1 := by
  induction p using List.reverseRecOn generalizing d with
  | nil => simp [C.root] at hne
  | append_singleton p s ih =>
    obtain ⟨j,hj,_⟩ := fieldNodeDepth_prefix G.tree p [s] hp
    by_cases hsame : (C.point (p++[s])).1 = (C.point p).1
    · rw [hsame] at hne ⊢
      exact ih hj hne
    · obtain ⟨ht,_,hpa⟩ := differentIndex_edge C p s hj hp hsame
      refine ⟨(p,s), ⟨⟨d,hp⟩, ?_, fun h => hsame (congrArg Prod.fst h)⟩,rfl⟩
      exact Prod.ext hpa.symm (ht.trans (congrArg T.level hpa.symm))

theorem reducedChild_has_nativeFieldExit {k v : ℕ} {G : OriginalTree k} {T : MarkedSkeleton v k}
    (C : FieldContraction T G) {i j : Fin (v+1)} (hj : j ≠ 0) (hpar : T.parent j = i) :
    ∃ e, NativeFieldExit C i e ∧ nativeFieldExitTarget C e = j := by
  obtain ⟨p,d,hp,hpC⟩ := C.onto j
  have hpj : (C.point p).1 = j := congrArg Prod.fst hpC
  have hne : (C.point p).1 ≠ 0 := hpj.trans_ne hj
  simpa only [hpj,hpar] using nativeIncomingEdge_exists C p hp hne

private theorem offspring_prefix_of_top_prefix {k : ℕ} {G : OriginalTree k}
    (p c q : List FieldStep) (s : FieldStep) {j d : ℕ}
    (hp : fieldNodeDepth G.tree p = some j)
    (hc : fieldNodeDepth G.tree c = some d)
    (hlevel : G.level j < G.level d)
    (hpre : (p++[s]) <+: q) (hcq : c <+: q) :
    (p++[s]) <+: c := by
  apply prefix_of_shared_prefix hpre hcq
  by_contra! h
  have hlen : c.length ≤ p.length := by
    simp only [List.length_append,List.length_singleton] at h ⊢
    omega
  have hpre' := prefix_of_shared_prefix hcq ((List.prefix_append p [s]).trans hpre) hlen
  exact hlevel.not_ge (prefix_level_le G hpre' hc hp)

theorem nativeFieldExit_target_injective {k v : ℕ} {G : OriginalTree k}
    {T : MarkedSkeleton v k} (C : FieldContraction T G) {i : Fin (v+1)}
    {e f : List FieldStep × FieldStep} (he : NativeFieldExit C i e) (hf : NativeFieldExit C i f)
    (htarget : nativeFieldExitTarget C e = nativeFieldExitTarget C f) : e = f := by
  obtain ⟨hne0,hpar⟩ := nativeFieldExit_reducedChild C he
  obtain ⟨⟨d,hd⟩,heC,heN⟩ := he
  obtain ⟨⟨d',hd'⟩,hfC,hfN⟩ := hf
  obtain ⟨j,hj,_⟩ := fieldNodeDepth_prefix G.tree e.1 [e.2] hd
  obtain ⟨j',hj',_⟩ := fieldNodeDepth_prefix G.tree f.1 [f.2] hd'
  have hlev_e : G.level j = T.level i := by
    have h := (C.location e.1 j hj).2
    rw [heC] at h
    exact h.symm
  have hlev_f : G.level j' = T.level i := by
    have h := (C.location f.1 j' hj').2
    rw [hfC] at h
    exact h.symm
  have hpos_e : T.level i < G.level d := by
    have h := (differentPoint_edge C e.1 e.2 hj hd heN).1
    rw [heC,(C.location _ _ hd).2] at h
    exact h
  have hpos_f : T.level i < G.level d' := by
    have h := (differentPoint_edge C f.1 f.2 hj' hd' hfN).1
    rw [hfC,(C.location _ _ hd').2] at h
    exact h
  obtain ⟨p,a,hep,hp,hpC⟩ := nativePath_reaches_top C _ hd
  obtain ⟨q,b,hfq,hq,hqC⟩ := nativePath_reaches_top C _ hd'
  change C.point p = (nativeFieldExitTarget C e,T.level (nativeFieldExitTarget C e)) at hpC
  change C.point q = (nativeFieldExitTarget C f,T.level (nativeFieldExitTarget C f)) at hqC
  obtain ⟨c,u,w,n,hpc,hqc,hc,hna,hnb⟩ :=
    C.zeroOnly p q a b hp hq (hpC.trans ((htarget.symm ▸ hqC).symm))
  have hTop : T.level i < G.level n := by
    have ha := (C.location p a hp).2
    rw [hpC] at ha
    rw [hna,← ha]
    simpa only [hpar] using (T.parentEarlier _ hne0).2
  have hpc' : c <+: p := ⟨u,hpc.symm⟩
  have hqc' : c <+: q := ⟨w,hqc.symm⟩
  have hse := offspring_prefix_of_top_prefix (G := G) e.1 c p e.2 hj hc
    (hlev_e.trans_lt hTop) hep hpc'
  have hsf := offspring_prefix_of_top_prefix (G := G) f.1 c q f.2 hj' hc
    (hlev_f.trans_lt hTop) hfq hqc'
  have le_len (r s : List FieldStep) (x y : FieldStep) {a b : ℕ}
      (hr : (r++[x]) <+: c) (hs : (s++[y]) <+: c)
      (hrd : fieldNodeDepth G.tree (r++[x]) = some a)
      (hsd : fieldNodeDepth G.tree s = some b) (hlt : G.level b < G.level a) :
      (s++[y]).length ≤ (r++[x]).length := by
    by_contra! h
    have hsmall : (r++[x]).length ≤ s.length := by
      simp only [List.length_append,List.length_singleton] at h ⊢
      omega
    exact hlt.not_ge (prefix_level_le G
      (prefix_of_shared_prefix hr ((List.prefix_append s [y]).trans hs) hsmall) hrd hsd)
  have hlen₁ := le_len e.1 f.1 e.2 f.2 hse hsf hd hj' (hlev_f.trans_lt hpos_e)
  have hlen₂ := le_len f.1 e.1 f.2 e.2 hsf hse hd' hj (hlev_e.trans_lt hpos_f)
  have hpath := (prefix_of_shared_prefix hse hsf hlen₂).eq_of_length_le hlen₁
  apply Prod.ext
  · exact List.append_inj_left' hpath (by simp)
  · simpa using List.append_inj_right' hpath (by simp)

end SKUpper.Marked
