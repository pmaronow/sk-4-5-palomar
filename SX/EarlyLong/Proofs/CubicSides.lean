module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open SKSharp.Heat

private abbrev pairF {X : Type} (z : ClockLevel) (B C : CompactTree X) : CompactTree X :=
  CompactTree.fork z (CompactForest.cons B (CompactForest.cons C CompactForest.nil))

mutual

private theorem sl_comm_tree {X : Type} (x y : X) (U : CompactTree X) :
    CompactTree.sharedLevel x y U = CompactTree.sharedLevel y x U := by
  cases U with
  | leaf A => rfl
  | fork q cs => exact sl_comm_forest x y q cs
termination_by structural U

private theorem sl_comm_forest {X : Type} (x y : X) (f : ClockLevel) (cs : CompactForest X) :
    CompactTree.sharedLevelForest x y f cs = CompactTree.sharedLevelForest y x f cs := by
  cases cs with
  | nil => rfl
  | cons t ts =>
    simp only [CompactTree.sharedLevelForest]
    by_cases h : x ∈ CompactTree.labels t ∧ y ∈ CompactTree.labels t
    · simp [h, sl_comm_tree x y t]
    · have h' : ¬ (y ∈ CompactTree.labels t ∧ x ∈ CompactTree.labels t) :=
        fun h'' => h ⟨h''.2, h''.1⟩
      simp [h, h']
      exact sl_comm_forest x y f ts
termination_by structural cs

end

mutual

private theorem forkmem_tree {X : Type} (z : ClockLevel) (U : CompactTree X)
    (h : z ∈ CompactTree.forkNodes U) : z ∈ CompactTree.windowForks Set.univ U := by
  cases U with
  | leaf A => simp [CompactTree.forkNodes] at h
  | fork q cs =>
    simp only [CompactTree.forkNodes, Finset.mem_insert] at h
    have e : CompactTree.windowForks Set.univ (CompactTree.fork q cs) =
        q ::ₘ CompactForest.windowForks Set.univ cs := by
      simp [CompactTree.windowForks]
    rw [e]
    rcases h with h | h
    · rw [h]; exact Multiset.mem_cons_self _ _
    · exact Multiset.mem_cons.mpr (Or.inr (forkmem_forest z cs h))
termination_by structural U

private theorem forkmem_forest {X : Type} (z : ClockLevel) (cs : CompactForest X)
    (h : z ∈ CompactTree.forestForkNodes cs) : z ∈ CompactForest.windowForks Set.univ cs := by
  cases cs with
  | nil => simp [CompactTree.forestForkNodes] at h
  | cons t ts =>
    simp only [CompactTree.forestForkNodes, Finset.mem_union] at h
    show z ∈ CompactTree.windowForks Set.univ t + CompactForest.windowForks Set.univ ts
    rcases h with h | h
    · exact Multiset.mem_add.mpr (Or.inl (forkmem_tree z t h))
    · exact Multiset.mem_add.mpr (Or.inr (forkmem_forest z ts h))
termination_by structural cs

end

private theorem wf_append {X : Type} (r l : CompactForest X) :
    CompactForest.windowForks Set.univ (l.append r) =
      CompactForest.windowForks Set.univ l + CompactForest.windowForks Set.univ r := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, CompactForest.windowForks]
  | cons t ts _ ih =>
    simp only [CompactForest.append, CompactForest.windowForks, ih, add_assoc]

private theorem wf_plug {X : Type} (S : Spine X) (U : CompactTree X) :
    ∃ Y : Multiset ClockLevel,
      CompactTree.windowForks Set.univ (S.plug U) = Y + CompactTree.windowForks Set.univ U := by
  induction S with
  | hole => exact ⟨0, by simp [Spine.plug]⟩
  | fork q L S' R ih =>
    obtain ⟨Y, hY⟩ := ih
    refine ⟨q ::ₘ (CompactForest.windowForks Set.univ L + Y + CompactForest.windowForks Set.univ R), ?_⟩
    have e : CompactTree.windowForks Set.univ (Spine.plug (Spine.fork q L S' R) U) =
        q ::ₘ (CompactForest.windowForks Set.univ L +
          CompactTree.windowForks Set.univ (S'.plug U) + CompactForest.windowForks Set.univ R) := by
      simp [Spine.plug, CompactTree.windowForks, wf_append, CompactForest.windowForks, add_assoc]
    rw [e, hY, Multiset.cons_add]
    congr 1
    abel

private theorem excl_of_nodup {X : Type} (z : ClockLevel) (cs : CompactForest X) (S : Spine X) :
    (CompactTree.windowForks Set.univ (S.plug (CompactTree.fork z cs))).Nodup →
      S.excludesClock z := by
  induction S with
  | hole => intro _; trivial
  | fork r L S' R ih =>
    intro hn
    have hM : CompactTree.windowForks Set.univ
        (Spine.plug (Spine.fork r L S' R) (CompactTree.fork z cs)) =
        r ::ₘ (CompactForest.windowForks Set.univ L +
          (CompactTree.windowForks Set.univ (S'.plug (CompactTree.fork z cs)) +
            CompactForest.windowForks Set.univ R)) := by
      simp [Spine.plug, CompactTree.windowForks, wf_append, CompactForest.windowForks]
    rw [hM, Multiset.nodup_cons] at hn
    obtain ⟨hrV, hV⟩ := hn
    obtain ⟨Y, hY⟩ := wf_plug S' (CompactTree.fork z cs)
    have hzF : z ∈ CompactTree.windowForks Set.univ (CompactTree.fork z cs) := by
      simp [CompactTree.windowForks]
    have hzS : z ∈ CompactTree.windowForks Set.univ (S'.plug (CompactTree.fork z cs)) := by
      rw [hY]; exact Multiset.mem_add.mpr (Or.inr hzF)
    have hd := Multiset.nodup_add.mp hV
    have hd2 := Multiset.nodup_add.mp hd.2.1
    have hzL : z ∉ CompactForest.windowForks Set.univ L :=
      fun h => Multiset.disjoint_right.mp hd.2.2 (Multiset.mem_add.mpr (Or.inl hzS)) h
    have hzR : z ∉ CompactForest.windowForks Set.univ R :=
      fun h => Multiset.disjoint_left.mp hd2.2.2 hzS h
    have hzV : z ∈ CompactForest.windowForks Set.univ L +
        (CompactTree.windowForks Set.univ (S'.plug (CompactTree.fork z cs)) +
          CompactForest.windowForks Set.univ R) :=
      Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hzS)))
    simp only [Spine.excludesClock]
    refine ⟨fun hzr => hrV (by rw [← hzr]; exact hzV), fun h => hzL (forkmem_forest z L h),
      ih hd2.1, fun h => hzR (forkmem_forest z R h)⟩

private theorem ord_append {X : Type} (lower : ClockLevel) (t : CompactTree X)
    (r : CompactForest X) (l : CompactForest X) :
    CompactTree.orderedForest lower (l.append (CompactForest.cons t r)) →
      (∀ q cs, t = CompactTree.fork q cs → lower < q) ∧ CompactTree.orderedForks t := by
  induction l using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil =>
    intro h
    simp only [CompactForest.append, CompactTree.orderedForest] at h
    exact ⟨h.1, h.2.1⟩
  | cons u us _ ih =>
    intro h
    simp only [CompactForest.append, CompactTree.orderedForest] at h
    exact ih h.2.2

private theorem stem_before {X : Type} (z : ClockLevel) (cs : CompactForest X) (S : Spine X) :
    CompactTree.orderedForks (S.plug (CompactTree.fork z cs)) → S.stemBefore z := by
  induction S with
  | hole => intro _; trivial
  | fork r L S' R ih =>
    intro h
    have h1 : CompactTree.orderedForest r
        (L.append (CompactForest.cons (S'.plug (CompactTree.fork z cs)) R)) := h
    obtain ⟨hcond, hord'⟩ := ord_append r (S'.plug (CompactTree.fork z cs)) R L h1
    have hS' := ih hord'
    refine ⟨?_, hS'⟩
    cases S' with
    | hole => exact hcond z cs rfl
    | fork r' L' S'' R' =>
      have e := hcond r' (L'.append (CompactForest.cons (S''.plug (CompactTree.fork z cs)) R')) rfl
      exact e.trans hS'.1

private theorem core {X : Type} (S : Spine X) (z : ClockLevel) (B C : CompactTree X)
    (hz1 : z < 1) (T : CompactTree X) (hT : T = S.plug (pairF z B C))
    (hn : T.labels.Nodup) (hord : T.orderedForks)
    (hwin : (CompactTree.windowForks Set.univ T).Nodup) :
    (B.labels.Nodup ∧ C.labels.Nodup ∧ ∀ a, a ∈ B.labels → a ∉ C.labels) ∧
    (∀ x y, x ∈ T.labels → y ∈ T.labels → CompactTree.sharedLevel x y T = z →
      (x ∈ B.labels ∧ y ∈ C.labels) ∨ (x ∈ C.labels ∧ y ∈ B.labels)) ∧
    (∀ x y, x ∈ T.labels → y ∈ T.labels → z < CompactTree.sharedLevel x y T →
      (x ∈ B.labels ↔ y ∈ B.labels) ∧ (x ∈ C.labels ↔ y ∈ C.labels)) := by
  subst hT
  have hlabF : (pairF z B C).labels = B.labels + C.labels := by
    simp [CompactTree.labels, CompactTree.forestLabels]
  have hmemF : ∀ a, a ∈ (pairF z B C).labels ↔ a ∈ B.labels ∨ a ∈ C.labels := fun a => by
    rw [hlabF, Multiset.mem_add]
  have hn0 := hn
  rw [Spine.plug_labels, hlabF] at hn
  have hn' : (B.labels + C.labels).Nodup := (Multiset.nodup_add.mp hn).2.1
  have hBC := Multiset.nodup_add.mp hn'
  have hdisj : ∀ a, a ∈ B.labels → a ∉ C.labels := fun a ha => Multiset.disjoint_left.mp hBC.2.2 ha
  have hdisj' : ∀ a, a ∈ C.labels → a ∉ B.labels := fun a ha => Multiset.disjoint_right.mp hBC.2.2 ha

  have hzuniq : z ∉ CompactForest.windowForks Set.univ
      (CompactForest.cons B (CompactForest.cons C CompactForest.nil)) := by
    obtain ⟨Y, hY⟩ := wf_plug S (pairF z B C)
    have e : CompactTree.windowForks Set.univ (pairF z B C) =
        z ::ₘ CompactForest.windowForks Set.univ
          (CompactForest.cons B (CompactForest.cons C CompactForest.nil)) := by
      simp [CompactTree.windowForks]
    rw [hY, e] at hwin
    exact (Multiset.nodup_cons.mp (Multiset.nodup_add.mp hwin).2.1).1
  have hzB : z ∉ CompactTree.windowForks Set.univ B := fun h =>
    hzuniq (by simp [CompactForest.windowForks, h])
  have hzC : z ∉ CompactTree.windowForks Set.univ C := fun h =>
    hzuniq (by simp [CompactForest.windowForks, h])
  have hzB' : z ∉ CompactTree.forkNodes B := fun h => hzB (forkmem_tree z B h)
  have hzC' : z ∉ CompactTree.forkNodes C := fun h => hzC (forkmem_tree z C h)
  have hexcl : S.excludesClock z :=
    excl_of_nodup z (CompactForest.cons B (CompactForest.cons C CompactForest.nil)) S hwin
  have hstem : S.stemBefore z :=
    stem_before z (CompactForest.cons B (CompactForest.cons C CompactForest.nil)) S hord

  have hsl2 : ∀ x y, x ∈ B.labels → y ∈ B.labels →
      CompactTree.sharedLevel x y (pairF z B C) = CompactTree.sharedLevel x y B := by
    intro x y hx hy
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, hx, hy]
  have hsl3 : ∀ x y, x ∈ C.labels → y ∈ C.labels →
      CompactTree.sharedLevel x y (pairF z B C) = CompactTree.sharedLevel x y C := by
    intro x y hx hy
    have nB : ¬ (x ∈ B.labels ∧ y ∈ B.labels) := fun h => hdisj' x hx h.1
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, nB, hx, hy]
  have hsl4 : ∀ x y, ¬ (x ∈ B.labels ∧ y ∈ B.labels) → ¬ (x ∈ C.labels ∧ y ∈ C.labels) →
      CompactTree.sharedLevel x y (pairF z B C) = z := by
    intro x y h1 h2
    simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2]

  have part2 : ∀ x y, x ∈ (S.plug (pairF z B C)).labels → y ∈ (S.plug (pairF z B C)).labels →
      CompactTree.sharedLevel x y (S.plug (pairF z B C)) = z →
      (x ∈ B.labels ∧ y ∈ C.labels) ∨ (x ∈ C.labels ∧ y ∈ B.labels) := by
    intro x y hx hy hs
    obtain ⟨hxF, hyF⟩ := Spine.mem_of_sharedLevel_excluded S (pairF z B C) z hz1 hexcl x y hx hy hs
    have hom := Spine.omitsOutside_of_plug_nodup S (pairF z B C) hn0 hyF
    rcases (hmemF x).mp hxF with hxB | hxC <;> rcases (hmemF y).mp hyF with hyB | hyC
    · exfalso
      rw [Spine.sharedLevel_plug S (pairF z B C) x y hxF hyF hom, hsl2 x y hxB hyB] at hs
      exact CompactTree.sharedLevel_ne_noClock z hz1 x y B hzB' hs
    · exact Or.inl ⟨hxB, hyC⟩
    · exact Or.inr ⟨hxC, hyB⟩
    · exfalso
      rw [Spine.sharedLevel_plug S (pairF z B C) x y hxF hyF hom, hsl3 x y hxC hyC] at hs
      exact CompactTree.sharedLevel_ne_noClock z hz1 x y C hzC' hs

  have part3 : ∀ x y, x ∈ (S.plug (pairF z B C)).labels → y ∈ (S.plug (pairF z B C)).labels →
      z < CompactTree.sharedLevel x y (S.plug (pairF z B C)) →
      (x ∈ B.labels ↔ y ∈ B.labels) ∧ (x ∈ C.labels ↔ y ∈ C.labels) := by
    intro x y hx hy hlt
    by_cases hxF : x ∈ (pairF z B C).labels
    · by_cases hyF : y ∈ (pairF z B C).labels
      · rcases (hmemF x).mp hxF with hxB | hxC <;> rcases (hmemF y).mp hyF with hyB | hyC
        · exact ⟨⟨fun _ => hyB, fun _ => hxB⟩,
            ⟨fun h => absurd h (hdisj x hxB), fun h => absurd h (hdisj y hyB)⟩⟩
        · exfalso
          have hom := Spine.omitsOutside_of_plug_nodup S (pairF z B C) hn0 hyF
          have hs : CompactTree.sharedLevel x y (S.plug (pairF z B C)) = z := by
            rw [Spine.sharedLevel_plug S (pairF z B C) x y hxF hyF hom]
            exact hsl4 x y (fun h => hdisj' y hyC h.2) (fun h => hdisj x hxB h.1)
          rw [hs] at hlt
          exact lt_irrefl z hlt
        · exfalso
          have hom := Spine.omitsOutside_of_plug_nodup S (pairF z B C) hn0 hyF
          have hs : CompactTree.sharedLevel x y (S.plug (pairF z B C)) = z := by
            rw [Spine.sharedLevel_plug S (pairF z B C) x y hxF hyF hom]
            exact hsl4 x y (fun h => hdisj' x hxC h.1) (fun h => hdisj y hyB h.2)
          rw [hs] at hlt
          exact lt_irrefl z hlt
        · exact ⟨⟨fun h => absurd h (hdisj' x hxC), fun h => absurd h (hdisj' y hyC)⟩,
            ⟨fun _ => hyC, fun _ => hxC⟩⟩
      · exfalso
        have hc := Spine.sharedLevel_cross_lt S (pairF z B C) z hstem hn0 hxF hyF hy
        exact lt_asymm hlt hc
    · by_cases hyF : y ∈ (pairF z B C).labels
      · exfalso
        have hc := Spine.sharedLevel_cross_lt S (pairF z B C) z hstem hn0 hyF hxF hx
        rw [sl_comm_tree x y] at hlt
        exact lt_asymm hlt hc
      · exact ⟨⟨fun h => absurd ((hmemF x).mpr (Or.inl h)) hxF,
            fun h => absurd ((hmemF y).mpr (Or.inl h)) hyF⟩,
          ⟨fun h => absurd ((hmemF x).mpr (Or.inr h)) hxF,
            fun h => absurd ((hmemF y).mpr (Or.inr h)) hyF⟩⟩
  exact ⟨⟨hBC.1, hBC.2.1, hdisj⟩, part2, part3⟩

public theorem CubicSides : SKSharp.EL.CubicSidesStatement := by
  unfold SKSharp.EL.CubicSidesStatement
  intro r σ hsh z hzp _ hmeet S B C hT
  obtain ⟨hord, hnames, _, hwin, _, hold⟩ := hsh
  have hmem : ∀ x, x ∈ (r.tree σ).labels ↔
      x ∈ SKSharp.Heat.MarkedNames.active r.A := by
    intro x
    rw [hnames, Finset.mem_val]
  have hn : (r.tree σ).labels.Nodup := by
    rw [hnames]
    exact (SKSharp.Heat.MarkedNames.active r.A).nodup
  have hp1 : r.p ≤ 1 := Subtype.coe_le_coe.mp r.p.2.2
  have hz1 : z < 1 := lt_of_lt_of_le hzp hp1
  obtain ⟨hBC, hpair, hold2⟩ := core S z B C hz1 (r.tree σ) hT hn hord hwin
  have hL : (Sum.inl SKSharp.EL.cubeLeft : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
    (hmem _).2 (SKSharp.Heat.MarkedNames.active_original r.A _)
  have hR : (Sum.inl SKSharp.EL.cubeRight : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
    (hmem _).2 (SKSharp.Heat.MarkedNames.active_original r.A _)
  have hgt : z < (r.tree σ).sharedLevel (Sum.inl SKSharp.EL.cubeLeft)
      (Sum.inl SKSharp.EL.cubeRight) := by
    rw [hold]; exact hzp
  obtain ⟨hLB, hLC⟩ := hold2 _ _ hL hR hgt
  have hMark : ∀ i ∈ r.A,
      (SKSharp.Heat.MarkedNames.mark i false ∈ B.labels ↔
        SKSharp.Heat.MarkedNames.mark i true ∉ B.labels) ∧
      (SKSharp.Heat.MarkedNames.mark i false ∈ C.labels ↔
        SKSharp.Heat.MarkedNames.mark i true ∉ C.labels) := by
    intro i hi
    have hx : (SKSharp.Heat.MarkedNames.mark i false : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
      (hmem _).2 ((SKSharp.Heat.MarkedNames.active_mark r.A i false).2 hi)
    have hy : (SKSharp.Heat.MarkedNames.mark i true : SKSharp.EL.CubicName) ∈ (r.tree σ).labels :=
      (hmem _).2 ((SKSharp.Heat.MarkedNames.active_mark r.A i true).2 hi)
    have hs : CompactTree.sharedLevel (SKSharp.Heat.MarkedNames.mark i false)
        (SKSharp.Heat.MarkedNames.mark i true) (r.tree σ) = z := hmeet i hi
    rcases hpair _ _ hx hy hs with ⟨hxB, hyC⟩ | ⟨hxC, hyB⟩
    · exact ⟨⟨fun _ hyB => hBC.2.2 _ hyB hyC, fun _ => hxB⟩,
        ⟨fun h => absurd h (hBC.2.2 _ hxB), fun h => absurd hyC h⟩⟩
    · exact ⟨⟨fun h => (hBC.2.2 _ h hxC).elim, fun h => absurd hyB h⟩,
        ⟨fun _ hyC => hBC.2.2 _ hyB hyC, fun _ => hxC⟩⟩
  unfold SKSharp.EL.cubeSide
  exact ⟨⟨hBC.1, hLB, fun i hi => (hMark i hi).1⟩, ⟨hBC.2.1, hLC, fun i hi => (hMark i hi).2⟩⟩

end SKSharp.EarlyLong.Proofs
