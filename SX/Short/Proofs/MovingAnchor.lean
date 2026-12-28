module
public import SX.Short.Statements.MovingPlacement

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites SKSharp.MovingPlacement

private theorem ite_pos' {α : Sort _} {c : Prop} {_ : Decidable c} (hc : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · exact absurd hc ‹_›

private theorem ite_neg' {α : Sort _} {c : Prop} {_ : Decidable c} (hc : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · exact absurd ‹_› hc
  · rfl

mutual
  private noncomputable def meet {X : Type} (x y : X) : CompactTree X → Option ClockLevel
    | .leaf _ => none
    | .fork q cs => meetF x y q cs

  private noncomputable def meetF {X : Type} (x y : X) (fb : ClockLevel) : CompactForest X → Option ClockLevel
    | .nil => some fb
    | .cons t ts => if x ∈ t.labels ∧ y ∈ t.labels then meet x y t else meetF x y fb ts
end

mutual
  private theorem shared_retime {X : Type} (x y : X) (g : ClockLevel → ClockLevel)
      (T : CompactTree X) :
      (T.retimeClocks g).sharedLevel x y = (meet x y T).elim 1 g := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.retimeClocks, CompactTree.sharedLevel, meet]
      exact sharedF_retime x y g q cs
  termination_by structural T

  private theorem sharedF_retime {X : Type} (x y : X) (g : ClockLevel → ClockLevel)
      (q : ClockLevel) (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y (g q) (cs.retimeClocks g) = (meetF x y q cs).elim 1 g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, meetF,
        CompactTree.retime_labels]
      split_ifs
      · exact shared_retime x y g t
      · exact sharedF_retime x y g q ts
  termination_by structural cs
end

private theorem meetF_absent {X : Type} (x y : X) (q : ClockLevel) (cs : CompactForest X)
    (hx : x ∉ CompactTree.forestLabels cs ∨ y ∉ CompactTree.forestLabels cs) :
    meetF x y q cs = some q := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => rfl
  | cons t ts _ ih =>
    simp only [CompactTree.forestLabels, Multiset.mem_add, not_or] at hx
    simp only [meetF]
    rw [ite_neg' (by tauto)]
    exact ih (by tauto)

mutual
  private theorem meet_self {X : Type} (x : X) (T : CompactTree X) (hx : x ∈ T.labels) :
      meet x x T = none := by
    cases T with
    | leaf A => rfl
    | fork q cs => exact meetF_self x q cs hx
  termination_by structural T

  private theorem meetF_self {X : Type} (x : X) (q : ClockLevel) (cs : CompactForest X)
      (hx : x ∈ CompactTree.forestLabels cs) : meetF x x q cs = none := by
    cases cs with
    | nil => simp [CompactTree.forestLabels] at hx
    | cons t ts =>
      simp only [meetF]
      by_cases ht : x ∈ t.labels
      · rw [ite_pos' ⟨ht, ht⟩]; exact meet_self x t ht
      · rw [ite_neg' (fun e => ht e.1)]
        simp only [CompactTree.forestLabels, Multiset.mem_add] at hx
        exact meetF_self x q ts (hx.resolve_left ht)
  termination_by structural cs
end

mutual
  private theorem forks_retime {h : ℕ} (g : Level → Level) (T : Tree h) :
      forks (T.retimeClocks g) = (forks T).map g := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.retimeClocks, forks, forest_retime g cs, Multiset.map_cons]
  termination_by structural T

  private theorem forest_retime {h : ℕ} (g : Level → Level) (cs : CompactForest (N h)) :
      forest (cs.retimeClocks g) = (forest cs).map g := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks, forest, forks_retime g t, forest_retime g ts,
        Multiset.map_add]
  termination_by structural cs
end

mutual
  private theorem retime_congr {h : ℕ} (g g' : Level → Level) (T : Tree h)
      (hg : ∀ p ∈ forks T, g p = g' p) : T.retimeClocks g = T.retimeClocks g' := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [forks, Multiset.mem_cons] at hg
      simp only [CompactTree.retimeClocks, hg q (Or.inl rfl),
        forest_congr g g' cs (fun p hp => hg p (Or.inr hp))]
  termination_by structural T

  private theorem forest_congr {h : ℕ} (g g' : Level → Level) (cs : CompactForest (N h))
      (hg : ∀ p ∈ forest cs, g p = g' p) : cs.retimeClocks g = cs.retimeClocks g' := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [forest, Multiset.mem_add] at hg
      simp only [CompactForest.retimeClocks, retime_congr g g' t (fun p hp => hg p (Or.inl hp)),
        forest_congr g g' ts (fun p hp => hg p (Or.inr hp))]
  termination_by structural cs
end

mutual
  private theorem retime_comp {X : Type} (g g' : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).retimeClocks g' = T.retimeClocks (g' ∘ g) := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.retimeClocks, forest_comp g g' cs, Function.comp_apply]
  termination_by structural T

  private theorem forest_comp {X : Type} (g g' : ClockLevel → ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks g).retimeClocks g' = cs.retimeClocks (g' ∘ g) := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactForest.retimeClocks, retime_comp g g' t, forest_comp g g' ts]
  termination_by structural cs
end

mutual
  private theorem meet_mem {h : ℕ} (x y : N h) (T : Tree h) (p : Level)
      (hm : meet x y T = some p) : p ∈ forks T := by
    cases T with
    | leaf A => simp [meet] at hm
    | fork q cs =>
      simp only [meet] at hm
      simp only [forks, Multiset.mem_cons]
      exact meetF_mem x y q cs p hm
  termination_by structural T

  private theorem meetF_mem {h : ℕ} (x y : N h) (q : Level) (cs : CompactForest (N h)) (p : Level)
      (hm : meetF x y q cs = some p) : p = q ∨ p ∈ forest cs := by
    cases cs with
    | nil =>
      simp only [meetF, Option.some.injEq] at hm
      exact Or.inl hm.symm
    | cons t ts =>
      simp only [meetF] at hm
      simp only [forest, Multiset.mem_add]
      split_ifs at hm
      · exact Or.inr (Or.inl (meet_mem x y t p hm))
      · rcases meetF_mem x y q ts p hm with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr e)
  termination_by structural cs
end

private theorem trim_fork {X : Type} (k : X → Prop) (q : ClockLevel) (cs : CompactForest X)
    (T' : CompactTree X) (hT : (CompactTree.fork q cs).trimKeep k = some T') :
    cs.trimKeep k = .cons T' .nil ∨
      (2 ≤ (cs.trimKeep k).length ∧ T' = .fork q (cs.trimKeep k)) := by
  simp only [CompactTree.trimKeep] at hT
  split at hT
  · cases hT
  · rename_i t heq
    cases hT
    exact Or.inl heq
  · rename_i t u us heq
    cases hT
    refine Or.inr ⟨?_, ?_⟩
    · rw [heq]; simp only [CompactForest.length]; omega
    · rw [heq]

mutual
  private theorem trim_forks {h : ℕ} (k : N h → Prop) (T T' : Tree h)
      (hT : T.trimKeep k = some T') : ∀ p ∈ forks T', p ∈ forks T := by
    cases T with
    | leaf A =>
      intro p hp
      simp only [CompactTree.trimKeep] at hT
      split_ifs at hT
      cases hT
      simp [forks] at hp
    | fork q cs =>
      intro p hp
      have hf := forestTrim_forks k cs
      simp only [forks, Multiset.mem_cons]
      rcases trim_fork k q cs T' hT with h1 | ⟨_, rfl⟩
      · rw [h1] at hf
        exact Or.inr (hf p (by simp only [forest, Multiset.mem_add]; exact Or.inl hp))
      · simp only [forks, Multiset.mem_cons] at hp
        rcases hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr (hf p hp)
  termination_by structural T

  private theorem forestTrim_forks {h : ℕ} (k : N h → Prop) (cs : CompactForest (N h)) :
      ∀ p ∈ forest (cs.trimKeep k), p ∈ forest cs := by
    cases cs with
    | nil =>
      intro p hp
      simp [CompactForest.trimKeep, forest] at hp
    | cons t ts =>
      intro p hp
      have ih := forestTrim_forks k ts
      simp only [forest, Multiset.mem_add]
      simp only [CompactForest.trimKeep] at hp
      split at hp
      · exact Or.inr (ih p hp)
      · rename_i u hu
        simp only [forest, Multiset.mem_add] at hp
        rcases hp with hp | hp
        · exact Or.inl (trim_forks k t u hu p hp)
        · exact Or.inr (ih p hp)
  termination_by structural cs
end

mutual
  private theorem trim_some {X : Type} (k : X → Prop) (z : X) (hz : k z) (T : CompactTree X)
      (hm : z ∈ T.labels) : ∃ T', T.trimKeep k = some T' := by
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep]
      rw [ite_neg']
      · exact ⟨_, rfl⟩
      · intro h0
        have : z ∈ A.filter k := Multiset.mem_filter.2 ⟨hm, hz⟩
        rw [h0] at this
        simp at this
    | fork q cs =>
      have hne := forestTrim_ne k z hz cs hm
      simp only [CompactTree.trimKeep]
      split
      · exact absurd ‹_› hne
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  termination_by structural T

  private theorem forestTrim_ne {X : Type} (k : X → Prop) (z : X) (hz : k z) (cs : CompactForest X)
      (hm : z ∈ CompactTree.forestLabels cs) : cs.trimKeep k ≠ .nil := by
    cases cs with
    | nil => simp [CompactTree.forestLabels] at hm
    | cons t ts =>
      simp only [CompactTree.forestLabels, Multiset.mem_add] at hm
      simp only [CompactForest.trimKeep]
      split
      · rename_i hn
        rcases hm with hm | hm
        · obtain ⟨u, hu⟩ := trim_some k z hz t hm
          rw [hu] at hn
          cases hn
        · exact forestTrim_ne k z hz ts hm
      · intro e; cases e
  termination_by structural cs
end

mutual
  private theorem trim_none {X : Type} (k : X → Prop) (T : CompactTree X)
      (hk : ∀ z ∈ T.labels, ¬ k z) : T.trimKeep k = none := by
    cases T with
    | leaf A =>
      exact ite_pos' (c := Multiset.filter k A = 0) (Multiset.filter_eq_nil.2 hk) _ _
    | fork q cs =>
      simp only [CompactTree.trimKeep, forestTrim_nil k cs hk]
  termination_by structural T

  private theorem forestTrim_nil {X : Type} (k : X → Prop) (cs : CompactForest X)
      (hk : ∀ z ∈ CompactTree.forestLabels cs, ¬ k z) : cs.trimKeep k = .nil := by
    cases cs with
    | nil => rfl
    | cons t ts =>
      simp only [CompactTree.forestLabels, Multiset.mem_add] at hk
      simp only [CompactForest.trimKeep, trim_none k t (fun z hz => hk z (Or.inl hz)),
        forestTrim_nil k ts (fun z hz => hk z (Or.inr hz))]
  termination_by structural cs
end

private theorem forestB {h : ℕ} (mf : N h) (cs : CompactForest (N h))
    (hL : (CompactTree.forestLabels cs).Nodup)
    (hz : ∀ z ∈ CompactTree.forestLabels cs, old z → meetF mf z 1 cs ≠ some 1) :
    (cs.trimKeep (fun w => old w ∨ w = mf)).length ≤ 1 := by
  induction cs using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.trimKeep, CompactForest.length]
  | cons t ts _ ih =>
    simp only [CompactTree.forestLabels] at hL hz
    obtain ⟨_, hLs, hd⟩ := Multiset.nodup_add.1 hL
    by_cases hm : mf ∈ t.labels
    · have hnil : ts.trimKeep (fun w => old w ∨ w = mf) = .nil := by
        apply forestTrim_nil
        intro w hw hk
        rcases hk with ho | rfl
        · apply hz w (Multiset.mem_add.2 (Or.inr hw)) ho
          simp only [meetF]
          rw [ite_neg' (fun e => Multiset.disjoint_left.1 hd e.2 hw)]
          exact meetF_absent _ _ _ _ (Or.inl (fun e => Multiset.disjoint_left.1 hd hm e))
        · exact Multiset.disjoint_left.1 hd hm hw
      simp only [CompactForest.trimKeep, hnil]
      split <;> simp [CompactForest.length]
    · have hnone : t.trimKeep (fun w => old w ∨ w = mf) = none := by
        apply trim_none
        intro w hw hk
        rcases hk with ho | rfl
        · apply hz w (Multiset.mem_add.2 (Or.inl hw)) ho
          simp only [meetF]
          rw [ite_neg' (fun e => hm e.1)]
          exact meetF_absent _ _ _ _ (Or.inr (fun e => Multiset.disjoint_left.1 hd hw e))
        · exact hm hw
      simp only [CompactForest.trimKeep, hnone]
      apply ih hLs
      intro z hzs ho
      have := hz z (Multiset.mem_add.2 (Or.inr hzs)) ho
      simp only [meetF] at this
      rwa [ite_neg' (fun e => hm e.1)] at this

mutual
  private theorem treeMain {h : ℕ} (mf mt : N h) (T : Tree h) (hF : (forks T).Nodup)
      (hL : T.labels.Nodup) (hmeet : meet mf mt T = some 1)
      (hz : ∀ z ∈ T.labels, old z → meet mf z T ≠ some 1) :
      ∀ T', T.trimKeep (fun w => old w ∨ w = mf) = some T' → (1 : Level) ∉ forks T' := by
    cases T with
    | leaf A => simp [meet] at hmeet
    | fork q cs =>
      intro T' hT
      simp only [forks, Multiset.nodup_cons] at hF
      simp only [meet] at hmeet hz
      have hsub := forestTrim_forks (fun w => old w ∨ w = mf) cs
      by_cases hq : q = 1
      · subst hq
        have hlen := forestB mf cs hL hz
        rcases trim_fork _ _ cs T' hT with h1 | ⟨h2, _⟩
        · intro hp
          rw [h1] at hsub
          exact hF.1 (hsub 1 (by simp only [forest, Multiset.mem_add]; exact Or.inl hp))
        · omega
      · have hA := forestA mf mt q hq cs hF.2 hL hmeet hz
        rcases trim_fork _ _ cs T' hT with h1 | ⟨_, rfl⟩
        · intro hp
          rw [h1] at hA
          exact hA (by simp only [forest, Multiset.mem_add]; exact Or.inl hp)
        · simp only [forks, Multiset.mem_cons, not_or]
          exact ⟨fun e => hq e.symm, hA⟩
  termination_by structural T

  private theorem forestA {h : ℕ} (mf mt : N h) (q : Level) (hq : q ≠ 1)
      (cs : CompactForest (N h)) (hF : (forest cs).Nodup)
      (hL : (CompactTree.forestLabels cs).Nodup) (hmeet : meetF mf mt q cs = some 1)
      (hz : ∀ z ∈ CompactTree.forestLabels cs, old z → meetF mf z q cs ≠ some 1) :
      (1 : Level) ∉ forest (cs.trimKeep (fun w => old w ∨ w = mf)) := by
    cases cs with
    | nil =>
      simp only [meetF, Option.some.injEq] at hmeet
      exact absurd hmeet hq
    | cons t ts =>
      simp only [forest] at hF
      simp only [CompactTree.forestLabels] at hL hz
      obtain ⟨hFt, hFs, hdF⟩ := Multiset.nodup_add.1 hF
      obtain ⟨hLt, hLs, hdL⟩ := Multiset.nodup_add.1 hL
      simp only [meetF] at hmeet
      have key : (∀ u, t.trimKeep (fun w => old w ∨ w = mf) = some u → (1 : Level) ∉ forks u) ∧
          (1 : Level) ∉ forest (ts.trimKeep (fun w => old w ∨ w = mf)) := by
        by_cases hc : mf ∈ t.labels ∧ mt ∈ t.labels
        · rw [ite_pos' hc] at hmeet
          refine ⟨treeMain mf mt t hFt hLt hmeet ?_, ?_⟩
          · intro z hzt ho
            have := hz z (Multiset.mem_add.2 (Or.inl hzt)) ho
            simp only [meetF] at this
            rwa [ite_pos' ⟨hc.1, hzt⟩] at this
          · intro hp
            exact Multiset.disjoint_left.1 hdF (meet_mem mf mt t 1 hmeet)
              (forestTrim_forks _ ts 1 hp)
        · rw [ite_neg' hc] at hmeet
          have hmfs : mf ∈ CompactTree.forestLabels ts := by
            by_contra hn
            rw [meetF_absent mf mt q ts (Or.inl hn)] at hmeet
            exact hq (Option.some.inj hmeet)
          have hmft : mf ∉ t.labels := fun e => Multiset.disjoint_left.1 hdL e hmfs
          have h1s : (1 : Level) ∈ forest ts :=
            (meetF_mem mf mt q ts 1 hmeet).resolve_left (fun e => hq e.symm)
          refine ⟨?_, forestA mf mt q hq ts hFs hLs hmeet ?_⟩
          · intro u hu hp
            exact Multiset.disjoint_left.1 hdF (trim_forks _ t u hu 1 hp) h1s
          · intro z hzs ho
            have := hz z (Multiset.mem_add.2 (Or.inr hzs)) ho
            simp only [meetF] at this
            rwa [ite_neg' (fun e => hmft e.1)] at this
      simp only [CompactForest.trimKeep]
      split
      · exact key.2
      · rename_i u hu
        simp only [forest, Multiset.mem_add, not_or]
        exact ⟨key.1 u hu, key.2⟩
  termination_by structural cs
end

private theorem key {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}
    (d : MovingProbe f h) (T : Tree h) (τ : Level → Level → Level)
    (hτ : ∀ y y' q, q ≠ 1 → τ y q = τ y' q) (P : Level → Prop)
    (hP : ∀ y, P y → Regular d (T.retimeClocks (τ y)) ∧ level (T.retimeClocks (τ y)) = y) :
    ∃ o V, ∀ y, P y → Good d o V (T.retimeClocks (τ y)) := by
  by_cases hA : ∃ y0, P y0
  swap
  · exact ⟨mark 0 false, .leaf 0, fun y hy => absurd ⟨y, hy⟩ hA⟩
  obtain ⟨y0, hy0⟩ := hA
  have reg0 := (hP y0 hy0).1
  have hlab : ∀ y, (T.retimeClocks (τ y)).labels = T.labels :=
    fun y => CompactTree.retime_labels _ _
  have hLn : T.labels.Nodup := by have := reg0.names; rwa [hlab] at this
  have hFn : (forks T).Nodup := by
    have := reg0.nodup
    rw [forks_retime] at this
    exact this.of_map
  have hmf : (mark 0 false : N h) ∈ T.labels := by
    rw [← hlab y0]; exact (reg0.exactNames _).2 (Or.inr (Or.inl rfl))
  have hlev : ∀ y, level (T.retimeClocks (τ y)) =
      (meet (mark 0 false : N h) (mark 0 true) T).elim 1 (τ y) :=
    fun y => shared_retime _ _ _ _
  by_cases hm1 : meet (mark 0 false : N h) (mark 0 true) T = some 1
  · by_cases hold : ∃ z ∈ T.labels, old z ∧ meet (mark 0 false : N h) z T = some 1
    · obtain ⟨z, hzT, hzo, hzm⟩ := hold
      obtain ⟨V, hV⟩ := trim_some MovingPlacement.old z hzo (T.retimeClocks (τ y0)) (by rw [hlab]; exact hzT)
      refine ⟨z, V, fun y hy => ?_⟩
      have reg := (hP y hy).1
      refine ⟨reg, by rw [hlab]; exact hzT, ?_, ?_⟩
      · rw [hlev, hm1, shared_retime, hzm]
      · have hk : (fun w => MovingPlacement.old w ∨ w = z) = MovingPlacement.old := by
          funext w
          apply propext
          exact ⟨fun e => e.elim id (fun e => e ▸ hzo), Or.inl⟩
        rw [hk, reg.oldChart, ← reg0.oldChart, hV]
    · have hcore := treeMain (mark 0 false) (mark 0 true) T hFn hLn hm1
        (fun z hz ho e => hold ⟨z, hz, ho, e⟩)
      obtain ⟨T', hT'⟩ := trim_some (fun w => old w ∨ w = (mark 0 false : N h)) (mark 0 false)
        (Or.inr rfl) T hmf
      refine ⟨mark 0 false, T'.retimeClocks (τ y0), fun y hy => ?_⟩
      have reg := (hP y hy).1
      refine ⟨reg, by rw [hlab]; exact hmf, ?_, ?_⟩
      · rw [shared_retime, meet_self _ T hmf]
        exact unitInterval.le_one'
      · rw [CompactTree.retime_trim, hT', Option.map_some]
        congr 1
        apply retime_congr
        intro p hp
        exact hτ y y0 p (fun e => hcore T' hT' (e ▸ hp))
  · have hsing : ∀ y, P y → y = y0 := by
      intro y hy
      have e1 := (hP y hy).2
      have e0 := (hP y0 hy0).2
      rw [hlev] at e1 e0
      rw [← e1, ← e0]
      cases hmq : meet (mark 0 false : N h) (mark 0 true) T with
      | none => rfl
      | some p =>
        exact hτ y y0 p (fun e => hm1 (by rw [hmq, e]))
    have hmt : (mark 0 true : N h) ∈ (T.retimeClocks (τ y0)).labels :=
      (reg0.exactNames _).2 (Or.inr (Or.inr rfl))
    obtain ⟨V, hV⟩ := trim_some (fun w => old w ∨ w = (mark 0 true : N h)) (mark 0 true)
      (Or.inr rfl) (T.retimeClocks (τ y0)) hmt
    refine ⟨mark 0 true, V, fun y hy => ?_⟩
    obtain rfl := hsing y hy
    exact ⟨reg0, hmt, le_rfl, hV⟩

private theorem ren_eq {h : ℕ} (g : Level → Level) (S : Spine (N h)) :
    ren g S = S.retimeClocks g := by
  induction S with
  | hole => rfl
  | fork t L S R ih => simp only [ren, Spine.retimeClocks, ih]

private theorem exterior_retime {h : ℕ} (g : Level → Level) (e : Option Bool) :
    (exteriorLeaf (O := JointName h) 0 e).retimeClocks g = exteriorLeaf 0 e := by
  cases e <;> rfl

private theorem U_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}
    (d : MovingProbe f h) (c : Grid h) (i : Fin c.m) (r y : Level) :
    c.U d i r y = ((c.P i).plug (exteriorLeaf 0 (c.e i))).retimeClocks
      (fun q => (trialClockEquiv x.D f.hc).symm (liftTwo x.D r y q)) := by
  simp only [Grid.U, view, Grid.slot]
  have hp : (Spine.retimeClocks (liftTwo x.D r y) (c.P i)).plug (exteriorLeaf 0 (c.e i)) =
      ((c.P i).plug (exteriorLeaf 0 (c.e i))).retimeClocks (liftTwo x.D r y) := by
    rw [Spine.retime_plug, exterior_retime]
  rw [ren_eq, hp, retime_comp]
  rfl

public theorem MovingAnchor : SKSharp.MovingPlacement.MovingAnchorStatement := by
  unfold SKSharp.MovingPlacement.MovingAnchorStatement SKSharp.MovingAfter
  intro s j
  filter_upwards [Filter.eventually_ge_atTop j] with k hjk
  apply Filter.Eventually.of_forall
  intro n x f h d hc hs
  obtain ⟨c, hm, hcoeff, hout, hgeom⟩ := hc hs
  have hprice : SKSharp.Sides.price h j ≤ SKSharp.Sides.price h k :=
    SKSharp.Energy.price_mono_depth h hjk
  refine ⟨c, ⟨hm.trans hprice, fun i => ⟨(hcoeff i).1, fun z => ((hcoeff i).2 z).trans hprice⟩,
    hout, hgeom⟩, ?_⟩
  intro i hi
  filter_upwards [hgeom i] with r hr
  simp only [rho, hi, ite_true] at hr
  obtain ⟨o, V, hoV⟩ := key d ((c.P i).plug (exteriorLeaf 0 (c.e i)))
    (fun y q => (trialClockEquiv x.D f.hc).symm (liftTwo x.D r y q))
    (fun y y' q hq => by simp only [liftTwo, hq, ite_false])
    (fun y => c.a i (r, y) ≠ 0 ∧ Regular d (c.U d i r y) ∧ level (c.U d i r y) = y)
    (fun y hy => by rw [← U_eq]; exact ⟨hy.2.1, hy.2.2⟩)
  refine ⟨o, V, ?_⟩
  filter_upwards [hr] with y hy ha
  rw [U_eq]
  exact hoV y ⟨ha, (hy ha).1, (hy ha).2.1⟩

end SKSharp.Short.Proofs
