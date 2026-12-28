module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open SKSharp.Heat
open SKSharp.Heat.MarkedNames
open scoped Classical

section Multisets

variable {α : Type}

private theorem nd_left {A B : Multiset α} (h : (A + B).Nodup) : A.Nodup := by
  rw [Multiset.nodup_iff_count_le_one] at h ⊢
  intro z
  have h1 := h z
  rw [Multiset.count_add] at h1
  omega

private theorem nd_right {A B : Multiset α} (h : (A + B).Nodup) : B.Nodup := by
  rw [Multiset.nodup_iff_count_le_one] at h ⊢
  intro z
  have h1 := h z
  rw [Multiset.count_add] at h1
  omega

private theorem nd_mid {A B C : Multiset α} (h : (A + (B + C)).Nodup) : B.Nodup :=
  nd_left (nd_right h)

private theorem nd_mem_false {A B : Multiset α} {a : α} (h : (A + B).Nodup)
    (ha : a ∈ A) (hb : a ∈ B) : False := by
  have h1 := Multiset.count_pos.mpr ha
  have h2 := Multiset.count_pos.mpr hb
  have h3 := (Multiset.nodup_iff_count_le_one.mp h) a
  rw [Multiset.count_add] at h3
  omega

end Multisets

section Trees

variable {X : Type}

private theorem lab_fork (q : ClockLevel) (cs : CompactForest X) :
    (CompactTree.fork q cs).labels = CompactTree.forestLabels cs := rfl

private theorem flab_nil : CompactTree.forestLabels (CompactForest.nil : CompactForest X) = 0 := rfl

private theorem flab_cons (t : CompactTree X) (ts : CompactForest X) :
    CompactTree.forestLabels (CompactForest.cons t ts) = t.labels + CompactTree.forestLabels ts :=
  rfl

private theorem flab_append : ∀ (l R : CompactForest X),
    CompactTree.forestLabels (l.append R) =
      CompactTree.forestLabels l + CompactTree.forestLabels R
  | .nil, R => by
      show CompactTree.forestLabels R =
        CompactTree.forestLabels (CompactForest.nil : CompactForest X) + CompactTree.forestLabels R
      rw [flab_nil, zero_add]
  | .cons t ts, R => by
      show t.labels + CompactTree.forestLabels (ts.append R) =
        (t.labels + CompactTree.forestLabels ts) + CompactTree.forestLabels R
      rw [flab_append ts R]
      abel

private theorem wf_fork (q : ClockLevel) (cs : CompactForest X) :
    (CompactTree.fork q cs).windowForks Set.univ =
      q ::ₘ CompactForest.windowForks Set.univ cs := by
  simp [CompactTree.windowForks]

private theorem wf_nil :
    CompactForest.windowForks Set.univ (CompactForest.nil : CompactForest X) = 0 := rfl

private theorem wf_cons (t : CompactTree X) (ts : CompactForest X) :
    CompactForest.windowForks Set.univ (CompactForest.cons t ts) =
      t.windowForks Set.univ + CompactForest.windowForks Set.univ ts := rfl

private theorem wf_append : ∀ (l R : CompactForest X),
    CompactForest.windowForks Set.univ (l.append R) =
      CompactForest.windowForks Set.univ l + CompactForest.windowForks Set.univ R
  | .nil, R => by
      show CompactForest.windowForks Set.univ R =
        CompactForest.windowForks Set.univ (CompactForest.nil : CompactForest X) +
          CompactForest.windowForks Set.univ R
      rw [wf_nil, zero_add]
  | .cons t ts, R => by
      show t.windowForks Set.univ + CompactForest.windowForks Set.univ (ts.append R) =
        (t.windowForks Set.univ + CompactForest.windowForks Set.univ ts) +
          CompactForest.windowForks Set.univ R
      rw [wf_append ts R]
      abel

private noncomputable def ctxWF : Spine X → Multiset ClockLevel
  | .hole => 0
  | .fork q l s r =>
      q ::ₘ (CompactForest.windowForks Set.univ l + ctxWF s + CompactForest.windowForks Set.univ r)

private theorem plug_fork (q : ClockLevel) (l : CompactForest X) (s : Spine X)
    (r : CompactForest X) (t : CompactTree X) :
    (Spine.fork q l s r).plug t =
      CompactTree.fork q (l.append (CompactForest.cons (s.plug t) r)) := rfl

private theorem plug_wf : ∀ (S : Spine X) (t : CompactTree X),
    (S.plug t).windowForks Set.univ = ctxWF S + t.windowForks Set.univ
  | .hole, t => by
      show t.windowForks Set.univ = 0 + t.windowForks Set.univ
      rw [zero_add]
  | .fork q l s r, t => by
      rw [plug_fork, wf_fork, wf_append, wf_cons, plug_wf s t]
      simp only [ctxWF, Multiset.cons_add]
      congr 1
      abel

private theorem plug_mem : ∀ (S : Spine X) (t : CompactTree X) (x : X),
    x ∈ t.labels → x ∈ (S.plug t).labels
  | .hole, t, x, h => h
  | .fork q l s r, t, x, h => by
      rw [plug_fork, lab_fork, flab_append, flab_cons]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (plug_mem s t x h))))

private theorem nd_plug : ∀ (S : Spine X) (t : CompactTree X),
    (S.plug t).labels.Nodup → t.labels.Nodup
  | .hole, t, h => h
  | .fork q l s r, t, h => by
      rw [plug_fork, lab_fork, flab_append, flab_cons] at h
      exact nd_plug s t (nd_mid h)

private theorem sf_cons_iff (t : CompactTree X) (ts : CompactForest X) (x y : X) :
    CompactTree.shareLeafForest x y (CompactForest.cons t ts) ↔
      CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y ts := Iff.rfl

private theorem sl_fork_iff (q : ClockLevel) (cs : CompactForest X) (x y : X) :
    CompactTree.shareLeaf x y (CompactTree.fork q cs) ↔ CompactTree.shareLeafForest x y cs :=
  Iff.rfl

private theorem sf_append : ∀ (l R : CompactForest X) (x y : X),
    CompactTree.shareLeafForest x y (l.append R) ↔
      CompactTree.shareLeafForest x y l ∨ CompactTree.shareLeafForest x y R
  | .nil, R, x, y => by
      simp [CompactForest.append, CompactTree.shareLeafForest]
  | .cons t ts, R, x, y => by
      show (CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y (ts.append R)) ↔
        ((CompactTree.shareLeaf x y t ∨ CompactTree.shareLeafForest x y ts) ∨
          CompactTree.shareLeafForest x y R)
      rw [sf_append ts R x y]
      tauto

private theorem slf_cons_pos {x y : X} {fb : ClockLevel} {t : CompactTree X}
    {ts : CompactForest X} (h : x ∈ t.labels ∧ y ∈ t.labels) :
    CompactTree.sharedLevelForest x y fb (CompactForest.cons t ts) = t.sharedLevel x y := by
  simp [CompactTree.sharedLevelForest, h]

private theorem slf_cons_neg {x y : X} {fb : ClockLevel} {t : CompactTree X}
    {ts : CompactForest X} (h : ¬ (x ∈ t.labels ∧ y ∈ t.labels)) :
    CompactTree.sharedLevelForest x y fb (CompactForest.cons t ts) =
      CompactTree.sharedLevelForest x y fb ts := by
  simp [CompactTree.sharedLevelForest, h]

mutual

private theorem sl_mem : ∀ (t : CompactTree X) (x y : X),
    ¬ CompactTree.shareLeaf x y t → x ∈ t.labels → y ∈ t.labels →
      t.sharedLevel x y ∈ t.windowForks Set.univ
  | .leaf A, x, y, h, hx, hy => absurd (show x ∈ A ∧ y ∈ A from ⟨hx, hy⟩) h
  | .fork q cs, x, y, h, _, _ => by
      have h' : ¬ CompactTree.shareLeafForest x y cs :=
        fun hs => h ((sl_fork_iff q cs x y).mpr hs)
      rw [wf_fork]
      show CompactTree.sharedLevelForest x y q cs ∈ q ::ₘ CompactForest.windowForks Set.univ cs
      rcases slf_mem cs q x y h' with h1 | h1
      · rw [h1]
        exact Multiset.mem_cons.mpr (Or.inl rfl)
      · exact Multiset.mem_cons.mpr (Or.inr h1)

private theorem slf_mem : ∀ (F : CompactForest X) (fb : ClockLevel) (x y : X),
    ¬ CompactTree.shareLeafForest x y F →
      (CompactTree.sharedLevelForest x y fb F = fb ∨
        CompactTree.sharedLevelForest x y fb F ∈ CompactForest.windowForks Set.univ F)
  | .nil, fb, x, y, _ => Or.inl rfl
  | .cons t ts, fb, x, y, h => by
      by_cases hb : x ∈ t.labels ∧ y ∈ t.labels
      · have ht : ¬ CompactTree.shareLeaf x y t :=
          fun hs => h ((sf_cons_iff t ts x y).mpr (Or.inl hs))
        have hm := sl_mem t x y ht hb.1 hb.2
        right
        rw [slf_cons_pos hb, wf_cons]
        exact Multiset.mem_add.mpr (Or.inl hm)
      · have h2 : ¬ CompactTree.shareLeafForest x y ts :=
          fun hs => h ((sf_cons_iff t ts x y).mpr (Or.inr hs))
        rw [slf_cons_neg hb]
        rcases slf_mem ts fb x y h2 with h3 | h3
        · exact Or.inl h3
        · right
          rw [wf_cons]
          exact Multiset.mem_add.mpr (Or.inr h3)

end

private theorem slf_append : ∀ (l R : CompactForest X) (fb : ClockLevel) (x y : X),
    ¬ CompactTree.shareLeafForest x y (l.append R) →
      (CompactTree.sharedLevelForest x y fb (l.append R) =
          CompactTree.sharedLevelForest x y fb R ∨
        CompactTree.sharedLevelForest x y fb (l.append R) ∈
          CompactForest.windowForks Set.univ l)
  | .nil, R, fb, x, y, _ => Or.inl rfl
  | .cons t ts, R, fb, x, y, h => by
      have h' : ¬ CompactTree.shareLeafForest x y (ts.append R) := fun hs =>
        h ((sf_cons_iff t (ts.append R) x y).mpr (Or.inr hs))
      have ht : ¬ CompactTree.shareLeaf x y t := fun hs =>
        h ((sf_cons_iff t (ts.append R) x y).mpr (Or.inl hs))
      show CompactTree.sharedLevelForest x y fb (CompactForest.cons t (ts.append R)) =
          CompactTree.sharedLevelForest x y fb R ∨
        CompactTree.sharedLevelForest x y fb (CompactForest.cons t (ts.append R)) ∈
          CompactForest.windowForks Set.univ (CompactForest.cons t ts)
      by_cases hb : x ∈ t.labels ∧ y ∈ t.labels
      · right
        rw [slf_cons_pos hb, wf_cons]
        exact Multiset.mem_add.mpr (Or.inl (sl_mem t x y ht hb.1 hb.2))
      · rw [slf_cons_neg hb]
        rcases slf_append ts R fb x y h' with h1 | h1
        · exact Or.inl h1
        · right
          rw [wf_cons]
          exact Multiset.mem_add.mpr (Or.inr h1)

private theorem slf_skip : ∀ (l R : CompactForest X) (fb : ClockLevel) (x y : X),
    x ∉ CompactTree.forestLabels l →
      CompactTree.sharedLevelForest x y fb (l.append R) =
        CompactTree.sharedLevelForest x y fb R
  | .nil, R, fb, x, y, _ => rfl
  | .cons t ts, R, fb, x, y, h => by
      have hxt : x ∉ t.labels := fun hx =>
        h (by rw [flab_cons]; exact Multiset.mem_add.mpr (Or.inl hx))
      have hxts : x ∉ CompactTree.forestLabels ts := fun hx =>
        h (by rw [flab_cons]; exact Multiset.mem_add.mpr (Or.inr hx))
      have hn : ¬ (x ∈ t.labels ∧ y ∈ t.labels) := fun hb => hxt hb.1
      show CompactTree.sharedLevelForest x y fb (CompactForest.cons t (ts.append R)) =
        CompactTree.sharedLevelForest x y fb R
      rw [slf_cons_neg hn]
      exact slf_skip ts R fb x y hxts

private theorem ml1 : ∀ (S : Spine X) (t : CompactTree X) (x y : X),
    (S.plug t).labels.Nodup → x ∈ t.labels → y ∈ t.labels →
      (S.plug t).sharedLevel x y = t.sharedLevel x y
  | .hole, t, x, y, _, _, _ => rfl
  | .fork q l s r, t, x, y, hnd, hx, hy => by
      have hnd' := hnd
      rw [plug_fork, lab_fork, flab_append, flab_cons] at hnd'
      have hc : (s.plug t).labels.Nodup := nd_mid hnd'
      have hxc : x ∈ (s.plug t).labels := plug_mem s t x hx
      have hyc : y ∈ (s.plug t).labels := plug_mem s t y hy
      have hxl : x ∉ CompactTree.forestLabels l := fun h =>
        nd_mem_false hnd' h (Multiset.mem_add.mpr (Or.inl hxc))
      show CompactTree.sharedLevelForest x y q (l.append (CompactForest.cons (s.plug t) r)) =
        t.sharedLevel x y
      rw [slf_skip l _ q x y hxl, slf_cons_pos ⟨hxc, hyc⟩]
      exact ml1 s t x y hc hx hy

private theorem ml2 : ∀ (S : Spine X) (t : CompactTree X) (x y : X),
    (S.plug t).labels.Nodup → ¬ CompactTree.shareLeaf x y (S.plug t) →
    ¬ (x ∈ t.labels ∧ y ∈ t.labels) → x ∈ (S.plug t).labels → y ∈ (S.plug t).labels →
      (S.plug t).sharedLevel x y ∈ ctxWF S
  | .hole, t, x, y, _, _, hnb, hx, hy => (hnb ⟨hx, hy⟩).elim
  | .fork q l s r, t, x, y, hnd, hns, hnb, hx, hy => by
      have hnd' := hnd
      rw [plug_fork, lab_fork, flab_append, flab_cons] at hnd'
      have hc : (s.plug t).labels.Nodup := nd_mid hnd'
      have hns' : ¬ CompactTree.shareLeafForest x y (l.append (CompactForest.cons (s.plug t) r)) :=
        fun h => hns ((sl_fork_iff q _ x y).mpr h)
      have hns_c : ¬ CompactTree.shareLeaf x y (s.plug t) := fun h =>
        hns' ((sf_append l _ x y).mpr (Or.inr ((sf_cons_iff _ _ x y).mpr (Or.inl h))))
      have hns_r : ¬ CompactTree.shareLeafForest x y r := fun h =>
        hns' ((sf_append l _ x y).mpr (Or.inr ((sf_cons_iff _ _ x y).mpr (Or.inr h))))
      have key : ∀ z : ClockLevel,
          (z = q ∨ z ∈ CompactForest.windowForks Set.univ l ∨ z ∈ ctxWF s ∨
            z ∈ CompactForest.windowForks Set.univ r) → z ∈ ctxWF (Spine.fork q l s r) := by
        intro z hz
        simp only [ctxWF, Multiset.mem_cons, Multiset.mem_add]
        tauto
      show CompactTree.sharedLevelForest x y q (l.append (CompactForest.cons (s.plug t) r)) ∈
        ctxWF (Spine.fork q l s r)
      by_cases hb : x ∈ (s.plug t).labels ∧ y ∈ (s.plug t).labels
      · have hxl : x ∉ CompactTree.forestLabels l := fun h =>
          nd_mem_false hnd' h (Multiset.mem_add.mpr (Or.inl hb.1))
        rw [slf_skip l _ q x y hxl, slf_cons_pos hb]
        exact key _ (Or.inr (Or.inr (Or.inl (ml2 s t x y hc hns_c hnb hb.1 hb.2))))
      · rcases slf_append l (CompactForest.cons (s.plug t) r) q x y hns' with h1 | h1
        · rw [h1, slf_cons_neg hb]
          rcases slf_mem r q x y hns_r with h2 | h2
          · exact key _ (Or.inl h2)
          · exact key _ (Or.inr (Or.inr (Or.inr h2)))
        · exact key _ (Or.inr (Or.inl h1))

private theorem shareLeaf_plug : ∀ (S : Spine X) (t : CompactTree X) (x y : X),
    CompactTree.shareLeaf x y t → CompactTree.shareLeaf x y (S.plug t)
  | .hole, t, x, y, h => h
  | .fork q l s r, t, x, y, h => by
      rw [plug_fork, sl_fork_iff, sf_append]
      exact Or.inr ((sf_cons_iff _ _ x y).mpr (Or.inl (shareLeaf_plug s t x y h)))

private def tfork (u : ClockLevel) (V U : CompactTree X) : CompactTree X :=
  CompactTree.fork u (CompactForest.cons V (CompactForest.cons U CompactForest.nil))

private theorem tfork_labels (u : ClockLevel) (V U : CompactTree X) :
    (tfork u V U).labels = V.labels + U.labels := by
  show CompactTree.forestLabels (CompactForest.cons V (CompactForest.cons U CompactForest.nil)) =
    V.labels + U.labels
  rw [flab_cons, flab_cons, flab_nil, add_zero]

private theorem tfork_wf (u : ClockLevel) (V U : CompactTree X) :
    (tfork u V U).windowForks Set.univ =
      u ::ₘ (V.windowForks Set.univ + U.windowForks Set.univ) := by
  show (CompactTree.fork u (CompactForest.cons V (CompactForest.cons U CompactForest.nil))).windowForks
      Set.univ = _
  rw [wf_fork, wf_cons, wf_cons, wf_nil, add_zero]

private theorem pair_split (S : Spine X) (V U : CompactTree X) (u : ClockLevel) (x y : X)
    (hnd : (S.plug (tfork u V U)).labels.Nodup)
    (hW : ((S.plug (tfork u V U)).windowForks Set.univ).Nodup)
    (hns : ¬ CompactTree.shareLeaf x y (S.plug (tfork u V U)))
    (hlev : (S.plug (tfork u V U)).sharedLevel x y = u)
    (hx : x ∈ (S.plug (tfork u V U)).labels) (hy : y ∈ (S.plug (tfork u V U)).labels) :
    (x ∈ U.labels ∧ y ∉ U.labels) ∨ (y ∈ U.labels ∧ x ∉ U.labels) := by
  have hW2 : (ctxWF S + (tfork u V U).windowForks Set.univ).Nodup := by
    rw [← plug_wf]
    exact hW
  have hWt : ((tfork u V U).windowForks Set.univ).Nodup := nd_right hW2
  rw [tfork_wf, Multiset.nodup_cons] at hWt
  have hboth : x ∈ (tfork u V U).labels ∧ y ∈ (tfork u V U).labels := by
    by_contra hnb
    have hmem := ml2 S (tfork u V U) x y hnd hns hnb hx hy
    rw [hlev] at hmem
    exact nd_mem_false hW2 hmem (by rw [tfork_wf]; exact Multiset.mem_cons.mpr (Or.inl rfl))
  obtain ⟨hxt, hyt⟩ := hboth
  have hxs : x ∈ V.labels + U.labels := by rw [← tfork_labels]; exact hxt
  have hys : y ∈ V.labels + U.labels := by rw [← tfork_labels]; exact hyt
  have hndt : (V.labels + U.labels).Nodup := by
    rw [← tfork_labels]
    exact nd_plug S _ hnd
  by_cases hVV : x ∈ V.labels ∧ y ∈ V.labels
  · exfalso
    have hl1 : (S.plug (tfork u V U)).sharedLevel x y = V.sharedLevel x y := by
      rw [ml1 S (tfork u V U) x y hnd hxt hyt]
      show CompactTree.sharedLevelForest x y u
          (CompactForest.cons V (CompactForest.cons U CompactForest.nil)) = V.sharedLevel x y
      exact slf_cons_pos hVV
    have hVlev : V.sharedLevel x y = u := by
      rw [← hl1]
      exact hlev
    have hnsV : ¬ CompactTree.shareLeaf x y V := fun hs =>
      hns (shareLeaf_plug S (tfork u V U) x y
        ((sl_fork_iff u (CompactForest.cons V (CompactForest.cons U CompactForest.nil)) x y).mpr
          ((sf_cons_iff V (CompactForest.cons U CompactForest.nil) x y).mpr (Or.inl hs))))
    have hmemV := sl_mem V x y hnsV hVV.1 hVV.2
    rw [hVlev] at hmemV
    exact hWt.1 (Multiset.mem_add.mpr (Or.inl hmemV))
  · by_cases hUU : x ∈ U.labels ∧ y ∈ U.labels
    · exfalso
      have hl2 : (S.plug (tfork u V U)).sharedLevel x y = U.sharedLevel x y := by
        rw [ml1 S (tfork u V U) x y hnd hxt hyt]
        show CompactTree.sharedLevelForest x y u
            (CompactForest.cons V (CompactForest.cons U CompactForest.nil)) = U.sharedLevel x y
        rw [slf_cons_neg hVV]
        exact slf_cons_pos hUU
      have hUlev : U.sharedLevel x y = u := by
        rw [← hl2]
        exact hlev
      have hnsU : ¬ CompactTree.shareLeaf x y U := fun hs =>
        hns (shareLeaf_plug S (tfork u V U) x y
          ((sl_fork_iff u (CompactForest.cons V (CompactForest.cons U CompactForest.nil)) x y).mpr
            ((sf_cons_iff V (CompactForest.cons U CompactForest.nil) x y).mpr
              (Or.inr ((sf_cons_iff U CompactForest.nil x y).mpr (Or.inl hs))))))
      have hmemU := sl_mem U x y hnsU hUU.1 hUU.2
      rw [hUlev] at hmemU
      exact hWt.1 (Multiset.mem_add.mpr (Or.inr hmemU))
    · have hxx : ¬ (x ∈ V.labels ∧ x ∈ U.labels) := fun h => nd_mem_false hndt h.1 h.2
      have hyy : ¬ (y ∈ V.labels ∧ y ∈ U.labels) := fun h => nd_mem_false hndt h.1 h.2
      have hxs' := Multiset.mem_add.mp hxs
      have hys' := Multiset.mem_add.mp hys
      tauto

end Trees

section Active

variable {O : Type} [Fintype O]

noncomputable local instance instDecEqSumName : DecidableEq (O ⊕ (ℕ × Bool)) :=
  Classical.decEq _

omit [Fintype O] in
private theorem siteMask_mark (a b : O) (o : Bool) (J : Finset ℕ) (i : ℕ) (c : Bool) :
    SKSharp.Heat.Sites.siteMask a b o J (mark i c) = decide (i ∈ J) := by
  simp [SKSharp.Heat.Sites.siteMask, SKSharp.Heat.Sites.siteMarkMask, SKSharp.Scalar.keepPair,
    mark]

private theorem even_inl (a b : O) (hab : a ≠ b) (o : Bool) (J : Finset ℕ) :
    Even (((active (∅ : Finset ℕ)).filter
      (fun z => SKSharp.Heat.Sites.siteMask a b o J z = true)).card) := by
  cases o
  · have h : (active (∅ : Finset ℕ)).filter
        (fun z => SKSharp.Heat.Sites.siteMask a b false J z = true) = ∅ := by
      ext z
      rcases z with x | ⟨i, c⟩ <;>
        simp [active, SKSharp.Heat.Sites.siteMask, SKSharp.Heat.Sites.siteMarkMask,
          SKSharp.Scalar.keepPair, mark]
    rw [h]
    simp
  · have h : (active (∅ : Finset ℕ)).filter
        (fun z => SKSharp.Heat.Sites.siteMask a b true J z = true) =
          {(Sum.inl a : O ⊕ (ℕ × Bool)), Sum.inl b} := by
      ext z
      rcases z with x | ⟨i, c⟩ <;>
        simp [active, SKSharp.Heat.Sites.siteMask, SKSharp.Heat.Sites.siteMarkMask,
          SKSharp.Scalar.keepPair, mark]
    rw [h, Finset.card_pair (show (Sum.inl a : O ⊕ (ℕ × Bool)) ≠ Sum.inl b from
      fun h' => hab (Sum.inl.inj h'))]
    exact even_two

private theorem card_active (P : O ⊕ (ℕ × Bool) → Bool) (g : ℕ → Bool)
    (hP : ∀ (i : ℕ) (c : Bool), P (mark i c) = g i) :
    ∀ I : Finset ℕ, ((active I).filter (fun z => P z = true)).card =
      ((active (∅ : Finset ℕ)).filter (fun z => P z = true)).card +
        2 * (I.filter (fun i => g i = true)).card := by
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hm0 : (mark i false : O ⊕ (ℕ × Bool)) ∉ active I :=
      fun h => hi ((active_mark I i false).mp h)
    have hm1 : (mark i true : O ⊕ (ℕ × Bool)) ∉ active I :=
      fun h => hi ((active_mark I i true).mp h)
    have hm01 : (mark i false : O ⊕ (ℕ × Bool)) ≠ mark i true := mark_distinct i
    rw [active_insert]
    simp only [Finset.filter_insert, hP]
    split_ifs with hgi
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, ih]
      · omega
      all_goals simp [Finset.mem_filter, Finset.mem_insert, hm0, hm1, hm01, hi]
    · exact ih

private theorem T_odd_free (a b : O) (hab : a ≠ b) (o : Bool) (J I : Finset ℕ) :
    ¬ Odd (((active I).filter (fun z => SKSharp.Heat.Sites.siteMask a b o J z = true)).card) := by
  have hc := even_inl a b hab o J
  have key := card_active (SKSharp.Heat.Sites.siteMask a b o J) (fun i => decide (i ∈ J))
    (fun i c => siteMask_mark a b o J i c) I
  rw [key]
  intro hodd
  exact (Nat.not_even_iff_odd.mpr hodd) (hc.add (even_two_mul _))

omit [Fintype O] in
private theorem one_of (M : Multiset (O ⊕ (ℕ × Bool))) (i : ℕ)
    (hs : (mark i false ∈ M ∧ mark i true ∉ M) ∨ (mark i true ∈ M ∧ mark i false ∉ M))
    (c1 c2 : Bool) (h1 : mark i c1 ∈ M) (h2 : mark i c2 ∈ M) : c1 = c2 := by
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases c1 <;> cases c2 <;> simp_all

omit [Fintype O] in
private theorem U_count (a b : O) (o : Bool) (I J : Finset ℕ) (M : Multiset (O ⊕ (ℕ × Bool)))
    (hMnd : M.Nodup)
    (hMin : ∀ z ∈ M, ∃ i ∈ I, ∃ c : Bool, z = mark i c)
    (hsplit : ∀ i ∈ I, (mark i false ∈ M ∧ mark i true ∉ M) ∨
      (mark i true ∈ M ∧ mark i false ∉ M))
    (hJ : J ⊆ I) :
    (M.filter (fun z => SKSharp.Heat.Sites.siteMask a b o J z = true)).card = J.card := by
  have hfn : (M.filter (fun z => SKSharp.Heat.Sites.siteMask a b o J z = true)).Nodup :=
    Multiset.Nodup.filter _ hMnd
  rw [← Multiset.toFinset_card_of_nodup hfn, Multiset.toFinset_filter]
  refine Finset.card_bij (fun z _ => Sum.elim (fun _ : O => (0 : ℕ)) Prod.fst z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hzM, hP⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, _, c, rfl⟩ := hMin z (Multiset.mem_toFinset.mp hzM)
    rw [siteMask_mark] at hP
    exact of_decide_eq_true hP
  · intro z1 hz1 z2 hz2 heq
    obtain ⟨hz1M, _⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz2M, _⟩ := Finset.mem_filter.mp hz2
    obtain ⟨i1, hi1, c1, rfl⟩ := hMin z1 (Multiset.mem_toFinset.mp hz1M)
    obtain ⟨i2, _, c2, rfl⟩ := hMin z2 (Multiset.mem_toFinset.mp hz2M)
    have hi : i1 = i2 := heq
    subst hi
    have hc : c1 = c2 :=
      one_of M i1 (hsplit i1 hi1) c1 c2 (Multiset.mem_toFinset.mp hz1M)
        (Multiset.mem_toFinset.mp hz2M)
    subst hc
    rfl
  · intro j hj
    rcases hsplit j (hJ hj) with ⟨h1, _⟩ | ⟨h1, _⟩
    · refine ⟨mark j false, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h1, ?_⟩, rfl⟩
      simp [siteMask_mark, hj]
    · refine ⟨mark j true, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h1, ?_⟩, rfl⟩
      simp [siteMask_mark, hj]

end Active

private abbrev NT := Name SKSharp.Long.Taylor.O

public theorem TaylorOddBranch : SKSharp.Long.Taylor.OddBranchStatement := by
  unfold SKSharp.Long.Taylor.OddBranchStatement
  intro T I u _hord hlab hwf hnew hcross o J hJ hodd
  unfold SKSharp.Long.Taylor.NewChild at hnew
  obtain ⟨S, V, U, hT, hnoin⟩ := hnew
  have hT' : T = S.plug (tfork u V U) := hT
  subst hT'
  unfold SKSharp.Long.Taylor.AllCross at hcross
  have hLnd : (S.plug (tfork u V U)).labels.Nodup := by
    rw [hlab]
    exact (active I).nodup
  have hact : ∀ i ∈ I, ∀ c : Bool, (mark i c : NT) ∈ (S.plug (tfork u V U)).labels := by
    intro i hi c
    rw [hlab]
    exact Finset.mem_val.mpr ((active_mark I i c).mpr hi)
  have hUsub : ∀ z ∈ U.labels, z ∈ (S.plug (tfork u V U)).labels := fun z hz =>
    plug_mem S _ z (by rw [tfork_labels]; exact Multiset.mem_add.mpr (Or.inr hz))
  have hUnd : U.labels.Nodup := by
    have h := nd_plug S _ hLnd
    rw [tfork_labels] at h
    exact nd_right h
  have hMin : ∀ z ∈ U.labels, ∃ i ∈ I, ∃ c : Bool, z = mark i c := by
    intro z hz
    rcases z with o' | ⟨i, c⟩
    · exact absurd hz (hnoin o')
    · have hmem := hUsub _ hz
      rw [hlab] at hmem
      exact ⟨i, (active_mark I i c).mp (Finset.mem_val.mp hmem), c, rfl⟩
  have hsplit : ∀ i ∈ I, (mark i false ∈ U.labels ∧ mark i true ∉ U.labels) ∨
      (mark i true ∈ U.labels ∧ mark i false ∉ U.labels) := by
    intro i hi
    have hns_i : ¬ CompactTree.shareLeaf (mark i false : NT) (mark i true : NT)
        (S.plug (tfork u V U)) := (hcross i hi).1
    have hlev_i : (S.plug (tfork u V U)).sharedLevel (mark i false : NT) (mark i true : NT) = u :=
      (hcross i hi).2
    rcases pair_split S V U u (mark i false : NT) (mark i true : NT) hLnd hwf hns_i hlev_i
        (hact i hi false) (hact i hi true) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hUcount : (U.labels.filter (fun x => SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a
      SKSharp.Long.Taylor.b o J x = true)).card = J.card :=
    U_count SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o I J U.labels hUnd hMin hsplit hJ
  have hab : SKSharp.Long.Taylor.a ≠ SKSharp.Long.Taylor.b := by decide
  have hTnot : ¬ Odd ((S.plug (tfork u V U)).labels.filter (fun x =>
      SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J x = true)).card := by
    rw [hlab]
    exact T_odd_free _ _ hab o J I
  refine ⟨?_, ?_⟩
  · unfold SKSharp.Long.Taylor.oddOn
    exact hTnot
  · unfold SKSharp.Long.Taylor.OddBranch
    refine ⟨S, V, U, rfl, ?_⟩
    unfold SKSharp.Long.Taylor.oddOn
    rw [hUcount]
    exact hodd

end SKSharp.Long.Proofs
