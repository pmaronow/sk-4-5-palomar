module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open Set Multiset
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames SKSharp.Low

section Generic
variable {X : Type}

mutual
  private theorem labels_rt (g : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks g).labels = T.labels := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.retimeClocks, CompactTree.labels]
      exact flabels_rt g cs
  termination_by structural T

  private theorem flabels_rt (g : ClockLevel → ClockLevel) (cs : CompactForest X) :
      CompactTree.forestLabels (cs.retimeClocks g) = CompactTree.forestLabels cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks, CompactTree.forestLabels]
      rw [labels_rt g T, flabels_rt g ts]
  termination_by structural cs
end

mutual
  private theorem sl_rt (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : X) (T : CompactTree X) :
      (T.retimeClocks g).sharedLevel x y = g (T.sharedLevel x y) := by
    cases T with
    | leaf A => exact hg.symm
    | fork q cs =>
      simp only [CompactTree.retimeClocks, CompactTree.sharedLevel]
      exact slf_rt g hg x y q cs
  termination_by structural T

  private theorem slf_rt (g : ClockLevel → ClockLevel) (hg : g 1 = 1) (x y : X) (q : ClockLevel)
      (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y (g q) (cs.retimeClocks g) =
        g (CompactTree.sharedLevelForest x y q cs) := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks, CompactTree.sharedLevelForest, labels_rt]
      split_ifs
      · exact sl_rt g hg x y T
      · exact slf_rt g hg x y q ts
  termination_by structural cs
end

mutual
  private theorem sl_comm (x y : X) (T : CompactTree X) :
      T.sharedLevel x y = T.sharedLevel y x := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.sharedLevel]
      exact slf_comm x y q cs
  termination_by structural T

  private theorem slf_comm (x y : X) (q : ClockLevel) (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y q cs = CompactTree.sharedLevelForest y x q cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactTree.sharedLevelForest]
      by_cases h : x ∈ T.labels ∧ y ∈ T.labels
      · rw [ite_eq_left h, ite_eq_left (show y ∈ T.labels ∧ x ∈ T.labels from ⟨h.2, h.1⟩)]
        exact sl_comm x y T
      · rw [ite_eq_right h,
          ite_eq_right (show ¬(y ∈ T.labels ∧ x ∈ T.labels) from fun h' => h ⟨h'.2, h'.1⟩)]
        exact slf_comm x y q ts
  termination_by structural cs
end

mutual
  private theorem sl_mem (x y : X) (T : CompactTree X) :
      T.sharedLevel x y = 1 ∨ T.sharedLevel x y ∈ T.forkNodes := by
    cases T with
    | leaf A => exact Or.inl rfl
    | fork q cs =>
      simp only [CompactTree.sharedLevel, CompactTree.forkNodes, Finset.mem_insert]
      rcases slf_mem x y q cs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  termination_by structural T

  private theorem slf_mem (x y : X) (q : ClockLevel) (cs : CompactForest X) :
      CompactTree.sharedLevelForest x y q cs = 1 ∨ CompactTree.sharedLevelForest x y q cs = q ∨
        CompactTree.sharedLevelForest x y q cs ∈ CompactTree.forestForkNodes cs := by
    cases cs with
    | nil => exact Or.inr (Or.inl rfl)
    | cons T ts =>
      simp only [CompactTree.sharedLevelForest, CompactTree.forestForkNodes, Finset.mem_union]
      split_ifs
      · rcases sl_mem x y T with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases slf_mem x y q ts with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
  termination_by structural cs
end

mutual
  private theorem sl_step (z : X) (u a : ClockLevel) (x y : X) (hx : x ≠ z) (hy : y ≠ z)
      (T : CompactTree X) (hxT : x ∈ T.labels) (hyT : y ∈ T.labels)
      (s : Step (CompactTree X)) (hs : s ∈ steps z u a T) :
      s.result.sharedLevel x y = T.sharedLevel x y := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rfl
      · simp only [CompactTree.branchAt, CompactTree.sharedLevel, CompactTree.sharedLevelForest]
        rw [ite_eq_left (show x ∈ _ ∧ y ∈ _ from ⟨hxT, hyT⟩)]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · simp only [Step.map, CompactTree.sharedLevel]
        exact slf_step z u p x y hx hy p cs d hd
      · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest]
        rw [ite_eq_right (show ¬(x ∈ (CompactTree.twig z).labels ∧ _) from
          fun h => hx (Multiset.mem_singleton.mp h.1))]
      · simp only [CompactTree.branchAt, CompactTree.sharedLevel, CompactTree.sharedLevelForest]
        rw [ite_eq_left (show x ∈ _ ∧ y ∈ _ from ⟨hxT, hyT⟩)]
  termination_by structural T

  private theorem slf_step (z : X) (u a : ClockLevel) (x y : X) (hx : x ≠ z) (hy : y ≠ z)
      (q : ClockLevel) (cs : CompactForest X) (s : Step (CompactForest X))
      (hs : s ∈ forestSteps z u a cs) :
      CompactTree.sharedLevelForest x y q s.result = CompactTree.sharedLevelForest x y q cs := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [Step.map, CompactTree.sharedLevelForest, step_names z u a T hd,
          Multiset.mem_cons, hx, hy, false_or]
        split_ifs with h
        · exact sl_step z u a x y hx hy T h.1 h.2 d hd
        · rfl
      · simp only [Step.map, CompactTree.sharedLevelForest]
        split_ifs
        · rfl
        · exact slf_step z u a x y hx hy q ts d hd
  termination_by structural cs
end

private theorem sl_route {a : ClockLevel} (x y : X) :
    ∀ (l : List (X × ClockLevel)) (T : CompactTree X) (R : Route X), R ∈ routes a l T →
      x ∉ l.map Prod.fst → y ∉ l.map Prod.fst → x ∈ T.labels → y ∈ T.labels →
      R.tree.sharedLevel x y = T.sharedLevel x y
  | [], T, R, hR, _, _, _, _ => by
    simp only [routes, List.mem_singleton] at hR
    subst hR
    rfl
  | (z, u) :: l, T, R, hR, hxl, hyl, hxT, hyT => by
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    simp only [List.map_cons, List.mem_cons, not_or] at hxl hyl
    have hn := step_names z u a T hs
    have ih := sl_route x y l s.result r hr hxl.2 hyl.2
      (by rw [hn]; exact Multiset.mem_cons_of_mem hxT)
      (by rw [hn]; exact Multiset.mem_cons_of_mem hyT)
    exact ih.trans (sl_step z u a x y hxl.1 hyl.1 T hxT hyT s hs)

private theorem transfer {a : ClockLevel} {T : CompactTree X} {l : List (X × ClockLevel)}
    {R : Route X} (hR : R ∈ routes a l T) (σ : Times) (h1 : σ 1 = 1)
    (hfix : ∀ u ∈ T.forkNodes, σ u = u) (hnd : (R.tree.retimeClocks σ).labels.Nodup)
    {x y : X} (hx : x ∈ T.labels) (hy : y ∈ T.labels) :
    (R.tree.retimeClocks σ).sharedLevel x y = T.sharedLevel x y := by
  rw [labels_rt, route_names hR] at hnd
  have hdis := (Multiset.nodup_add.mp hnd).2.2
  have hxl : x ∉ l.map Prod.fst := fun h => Multiset.disjoint_left.mp hdis (Multiset.mem_coe.mpr h) hx
  have hyl : y ∉ l.map Prod.fst := fun h => Multiset.disjoint_left.mp hdis (Multiset.mem_coe.mpr h) hy
  rw [sl_rt σ h1, sl_route x y l T R hR hxl hyl hx hy]
  rcases sl_mem x y T with h | h
  · rw [h, h1]
  · exact hfix _ h

mutual
  private theorem wf_rt (σ : ClockLevel → ClockLevel) (T : CompactTree X) :
      (T.retimeClocks σ).windowForks univ = (T.windowForks univ).map σ := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.retimeClocks, CompactTree.windowForks, Set.mem_univ, ite_true,
        wf_frt σ cs, Multiset.map_cons]
  termination_by structural T

  private theorem wf_frt (σ : ClockLevel → ClockLevel) (cs : CompactForest X) :
      (cs.retimeClocks σ).windowForks univ = (cs.windowForks univ).map σ := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.retimeClocks, CompactForest.windowForks, wf_rt σ T, wf_frt σ ts,
        Multiset.map_add]
  termination_by structural cs
end

private theorem wf_nodup {a : ClockLevel} {T : CompactTree X} {l : List (X × ClockLevel)}
    {R : Route X} (hU : Unused a T l) (hR : R ∈ routes a l T) (hT : (T.windowForks univ).Nodup)
    (σ : Times) (hfix : ∀ u ∈ T.forkNodes, σ u = u) (hout : ∀ u ∈ R.freeSlots, σ u ∉ T.forkNodes)
    (hinj : InjOn σ {u | u ∈ R.freeSlots}) :
    ((R.tree.retimeClocks σ).windowForks univ).Nodup := by
  rw [wf_rt]
  refine Multiset.Nodup.map_on ?_ (route_unique_clocks hU hR hT)
  intro u hu v hv huv
  have hu' := (route_has_slot hR u).mp ((R.tree.mem_windowForks univ u).mp hu).2
  have hv' := (route_has_slot hR v).mp ((R.tree.mem_windowForks univ v).mp hv).2
  rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
  · exact hinj hu' hv' huv
  · exact (hout u hu' (by rw [huv, hfix v hv']; exact hv')).elim
  · exact (hout v hv' (by rw [← huv, hfix u hu']; exact hu')).elim
  · calc u = σ u := (hfix u hu').symm
      _ = σ v := huv
      _ = v := hfix v hv'

mutual
  private theorem after_of_strict (a : ClockLevel) (T : CompactTree X) (b : ClockLevel)
      (hab : a ≤ b) (h : StrictAt b T) : CompactTree.forksAfter a T := by
    cases T with
    | leaf A => trivial
    | fork r cs =>
      rw [strict_fork] at h
      exact ⟨lt_of_le_of_lt hab h.1, after_of_ordered a cs r (hab.trans h.1.le) h.2⟩
  termination_by structural T

  private theorem after_of_ordered (a : ClockLevel) (cs : CompactForest X) (b : ClockLevel)
      (hab : a ≤ b) (h : CompactTree.orderedForest b cs) : CompactTree.forestAfter a cs := by
    cases cs with
    | nil => trivial
    | cons T ts =>
      rw [ordered_cons] at h
      exact ⟨after_of_strict a T b hab h.1, after_of_ordered a ts b hab h.2⟩
  termination_by structural cs
end

private theorem ordered_append_mid (a : ClockLevel) (L R : CompactForest X) (T : CompactTree X)
    (h : CompactTree.orderedForest a (L.append (.cons T R))) : StrictAt a T := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact ((ordered_cons a T R).mp h).1
  | cons U L _ ih => exact ih ((ordered_cons a U _).mp h).2

private theorem strict_plug_fork (p : ClockLevel) (D : CompactForest X) :
    ∀ (S : Spine X) (a : ClockLevel), StrictAt a (S.plug (.fork p D)) →
      a < p ∧ S.stemBefore p ∧ CompactTree.forestAfter p D
  | .hole, a, h => by
    simp only [Spine.plug, strict_fork] at h
    exact ⟨h.1, trivial, after_of_ordered p D p le_rfl h.2⟩
  | .fork r L S R, a, h => by
    simp only [Spine.plug, strict_fork] at h
    have hm := ordered_append_mid r L R _ h.2
    obtain ⟨h1, h2, h3⟩ := strict_plug_fork p D S r hm
    exact ⟨h.1.trans h1, ⟨h1, h2⟩, h3⟩

private theorem slf_ge (p : ClockLevel) (hp : p < 1) (x y : X) (D : CompactForest X)
    (hD : CompactTree.forestAfter p D) : p ≤ CompactTree.sharedLevelForest x y p D := by
  induction D using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact le_rfl
  | cons T D _ ih =>
    simp only [CompactTree.sharedLevelForest]
    split_ifs
    · exact (CompactTree.forksAfter_sharedLevel_gt p hp x y T hD.1).le
    · exact ih hD.2

private theorem finish (F : CompactTree X) (p : ClockLevel) (hp1 : p < 1) (hstrict : StrictAt 0 F)
    (hnd : F.labels.Nodup) (hwf : (F.windowForks univ).Nodup) (m y c0 c1 : X)
    (hm : m ∈ F.labels) (hy : y ∈ F.labels) (hmy : F.sharedLevel m y = p)
    (hc0 : c0 ∈ F.labels) (hc1 : c1 ∈ F.labels) (hc : F.sharedLevel c0 c1 = p)
    (side : X → Prop) (hside : ∀ o, side o → o ∈ F.labels ∧ F.sharedLevel m o < p) :
    ∃ (S : Spine X) (D : CompactForest X), F = S.plug (.fork p D) ∧
      (∀ o, side o → o ∈ S.labels) ∧
      (∀ a ∈ F.labels, p ≤ F.sharedLevel a m ↔ a ∈ CompactTree.forestLabels D) ∧
      c0 ∈ CompactTree.forestLabels D ∧ c1 ∈ CompactTree.forestLabels D ∧
      Scalar.separatedAtFork c0 c1 D := by
  have hpF : p ∈ F.forkNodes := by
    rcases sl_mem m y F with h | h
    · rw [hmy] at h
      exact absurd h (ne_of_lt hp1)
    · rwa [hmy] at h
  obtain ⟨S, D, hFD, hSav, -⟩ := F.windowFork_unique_spine {p} p (unique_slot hwf hpF)
  have hS : S.excludesClock p := S.excludesClock_of_avoidsWindow {p} p (Set.mem_singleton p) hSav
  subst hFD
  obtain ⟨-, hstem, hafter⟩ := strict_plug_fork p D S 0 hstrict
  have memD : ∀ u v, u ∈ (S.plug (.fork p D)).labels → v ∈ (S.plug (.fork p D)).labels →
      (S.plug (.fork p D)).sharedLevel u v = p →
      u ∈ CompactTree.forestLabels D ∧ v ∈ CompactTree.forestLabels D :=
    fun u v hu hv h => S.mem_of_sharedLevel_excluded (.fork p D) p hp1 hS u v hu hv h
  have hmD := (memD m y hm hy hmy).1
  obtain ⟨hc0D, hc1D⟩ := memD c0 c1 hc0 hc1 hc
  have geD : ∀ a, a ∈ CompactTree.forestLabels D →
      p ≤ (S.plug (.fork p D)).sharedLevel a m := by
    intro a ha
    rw [S.sharedLevel_plug (.fork p D) a m ha hmD (S.omitsOutside_of_plug_nodup _ hnd hmD)]
    exact slf_ge p hp1 a m D hafter
  refine ⟨S, D, rfl, ?_, ?_, hc0D, hc1D, ?_⟩
  · intro o ho
    obtain ⟨hoF, hlt⟩ := hside o ho
    rw [Spine.plug_labels, Multiset.mem_add] at hoF
    rcases hoF with h | h
    · exact h
    · have hge := geD o h
      rw [sl_comm] at hge
      exact absurd hlt (not_lt.mpr hge)
  · intro a ha
    refine ⟨fun h => ?_, geD a⟩
    by_contra hn
    have hlt := S.sharedLevel_cross_lt (.fork p D) p hstem hnd (x := m) (y := a) hmD hn ha
    rw [sl_comm] at hlt
    exact absurd h (not_le.mpr hlt)
  · apply SKSharp.Heat.CompactForest.separated_of_after_shared p hp1 c0 c1 D hafter
    rw [← S.sharedLevel_plug (.fork p D) c0 c1 hc0D hc1D (S.omitsOutside_of_plug_nodup _ hnd hc1D)]
    exact hc

private theorem comb_mem (A : Observations X) {q : ClockLevel} {c d : X} (h : (q, c, d) ∈ A) :
    c ∈ (Placement.comb A).labels ∧ d ∈ (Placement.comb A).labels := by
  induction A with
  | nil => simp at h
  | cons z A ih =>
    obtain ⟨r, a, b⟩ := z
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Placement.comb, Spine.labels, CompactTree.forestLabels, CompactTree.twig,
        CompactTree.labels]
    · have hh := ih h
      simp only [Placement.comb, Spine.labels, Multiset.mem_add]
      exact ⟨Or.inl (Or.inr hh.1), Or.inl (Or.inr hh.2)⟩

private theorem comb_stem (A : Observations X) (p : ClockLevel) (h : ∀ z ∈ A, z.1 < p) :
    (Placement.comb A).stemBefore p := by
  induction A with
  | nil => trivial
  | cons z A ih =>
    obtain ⟨r, a, b⟩ := z
    exact ⟨h _ List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

private theorem comb_append (A B : Observations X) (T : CompactTree X) :
    (Placement.comb (A ++ B)).plug T = (Placement.comb A).plug ((Placement.comb B).plug T) := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    obtain ⟨r, a, b⟩ := z
    simp only [List.cons_append, Placement.comb, Spine.plug, ih]

private theorem side_lt (A : Observations X) (Tin : CompactTree X) (p : ClockLevel)
    (hnd : ((Placement.comb A).plug Tin).labels.Nodup) (hA : ∀ z ∈ A, z.1 < p)
    {x o : X} (hx : x ∈ Tin.labels) (ho : o ∈ (Placement.comb A).labels) (hoT : o ∉ Tin.labels) :
    ((Placement.comb A).plug Tin).sharedLevel x o < p :=
  Spine.sharedLevel_cross_lt _ Tin p (comb_stem A p hA) hnd hx hoT
    (by rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (Or.inl ho))

private theorem inner_eq (A : Observations X) (Tin : CompactTree X)
    (hnd : ((Placement.comb A).plug Tin).labels.Nodup) {x y : X} (hx : x ∈ Tin.labels)
    (hy : y ∈ Tin.labels) :
    ((Placement.comb A).plug Tin).sharedLevel x y = Tin.sharedLevel x y :=
  Spine.sharedLevel_plug _ Tin x y hx hy (Spine.omitsOutside_of_plug_nodup _ Tin hnd hy)

end Generic

public theorem MixedFork : SKSharp.Low.MixedForkStatement := by
  intro P c X hCharts hData s B C σ hLive
  have hValid : C.Valid σ := (hData s B C).2.2.2 σ hLive
  obtain ⟨⟨hfix, hout, hinj⟩, -⟩ := hLive
  have hσ1 : σ 1 = 1 := hfix 1 (by simp [MixPanel.fixed])
  have hσT : ∀ u ∈ B.root.forkNodes, σ u = u := fun u hu => hfix u (by simp [MixPanel.fixed, hu])
  have hσout : ∀ u ∈ C.R.freeSlots, σ u ∉ B.root.forkNodes :=
    fun u hu h => hout u hu (by simp [MixPanel.fixed, h])
  have hdom := hCharts.strict s (by unfold SKSharp.Low.depth; have := B.hs; omega) B.e B.x B.hx
  simp only [jointDomain, Sample.times, Set.mem_ofPred_eq] at hdom
  obtain ⟨hpw, hrange⟩ := hdom
  have hp1 : B.p < 1 := (hrange (X.mark s B.e B.x) (by simp)).1.2
  set Ap : Observations (MixName s) := renameObservations
    (Sites.renameObserved (jointInclusion (JointName s.length))) (jointPast (X.past s B.x)) with hAp
  have hApclk : Ap.map Prod.fst = List.ofFn (X.past s B.x) := by
    rw [hAp, renameObservations_clocks]
    simp only [jointPast, List.map_ofFn]
    rfl
  have hAplt : ∀ z ∈ Ap, z.1 < B.p := by
    intro z hz
    have hz' : z.1 ∈ List.ofFn (X.past s B.x) := hApclk ▸ List.mem_map_of_mem hz
    exact (List.pairwise_append.mp hpw).2.2 _ hz' _ (List.mem_singleton_self _)
  have hside0 : ∀ o ∈ mixSide s, ∃ i : Fin s.length, ∃ b : Bool, o = (some i, b) := by
    intro o ho
    rcases o with ⟨_ | i, b⟩
    · simp [mixSide] at ho
    · exact ⟨i, b, rfl⟩
  have hApmem : ∀ o ∈ mixSide s,
      (Sum.inl (Sum.inl o) : MixName s) ∈ (Placement.comb Ap).labels := by
    intro o ho
    obtain ⟨i, b, rfl⟩ := hside0 o ho
    have hz : (X.past s B.x i, (Sum.inl (Sum.inl (some i, false)) : MixName s),
        (Sum.inl (Sum.inl (some i, true)) : MixName s)) ∈ Ap := by
      rw [hAp]
      simp only [renameObservations, jointPast, List.map_ofFn, List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hh := comb_mem Ap hz
    cases b
    · exact hh.1
    · exact hh.2
  have hlab : (C.tree σ).labels = ↑(C.slots.map Prod.fst) + B.root.labels := by
    unfold MixPanel.tree
    rw [labels_rt]
    exact route_names C.mem
  have hnd := hValid.unique
  have hrootnd : B.root.labels.Nodup := (Multiset.nodup_add.mp (hlab ▸ hnd)).2.1
  have htr : ∀ x y, x ∈ B.root.labels → y ∈ B.root.labels →
      (C.tree σ).sharedLevel x y = B.root.sharedLevel x y :=
    fun x y hx hy => transfer C.mem σ hσ1 hσT hnd hx hy
  have hinF : ∀ x, x ∈ B.root.labels → x ∈ (C.tree σ).labels := fun x hx => by
    rw [hlab]
    exact Multiset.mem_add.mpr (Or.inr hx)
  have hwfF : (B.root.windowForks univ).Nodup → ((C.tree σ).windowForks univ).Nodup :=
    fun h => wf_nodup C.unused C.mem h σ hσT hσout hinj
  set mf : MixName s := Sum.inl (mixMoving s false) with hmf
  set mt : MixName s := Sum.inl (mixMoving s true) with hmt
  have key : ∀ y : MixName s, y ∈ (C.tree σ).labels → (C.tree σ).sharedLevel mf y = B.p →
      B.current false ∈ (C.tree σ).labels → B.current true ∈ (C.tree σ).labels →
      (C.tree σ).sharedLevel (B.current false) (B.current true) = B.p →
      (B.root.windowForks univ).Nodup → mf ∈ (C.tree σ).labels →
      (∀ o ∈ mixSide s, (Sum.inl (Sum.inl o) : MixName s) ∈ (C.tree σ).labels ∧
        (C.tree σ).sharedLevel mf (Sum.inl (Sum.inl o)) < B.p) →
      ∃ (S : Spine (MixName s)) (D : CompactForest (MixName s)),
        C.tree σ = S.plug (.fork B.p D) ∧
        (∀ o ∈ mixSide s, Sum.inl (.inl o) ∈ S.labels) ∧
        (∀ a ∈ (C.tree σ).labels, C.through σ a ↔ a ∈ CompactTree.forestLabels D) ∧
        (∀ b, B.current b ∈ CompactTree.forestLabels D) ∧
        Scalar.separatedAtFork (B.current false) (B.current true) D := by
    intro y hy hmy hc0 hc1 hc hw hm hside
    obtain ⟨S, D, h1, h2, h3, h4, h5, h6⟩ := finish (C.tree σ) B.p hp1 hValid.strict hnd
      (hwfF hw) mf y (B.current false) (B.current true) hm hy hmy hc0 hc1 hc
      (fun o => ∃ o' ∈ mixSide s, o = Sum.inl (Sum.inl o'))
      (by rintro o ⟨o', ho', rfl⟩; exact hside o' ho')
    refine ⟨S, D, h1, fun o ho => h2 _ ⟨o, ho, rfl⟩, h3, ?_, h6⟩
    intro b
    cases b
    · exact h4
    · exact h5
  cases hA : B.aug
  · have hq : B.q = B.p := by simpa [hA, MixRow.p] using B.time
    have hroot : B.root = (Placement.comb Ap).plug (Scalar.scalarPairTree mf mt B.p) := by
      simp only [MixRow.root, Sample.mixRoot, hA, hq, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hmTin : mf ∈ (Scalar.scalarPairTree mf mt B.p).labels := by
      simp [Scalar.scalarPairTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    have htTin : mt ∈ (Scalar.scalarPairTree mf mt B.p).labels := by
      simp [Scalar.scalarPairTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    have hrnd : ((Placement.comb Ap).plug (Scalar.scalarPairTree mf mt B.p)).labels.Nodup :=
      hroot ▸ hrootnd
    have hroot_mt : B.root.sharedLevel mf mt = B.p := by
      rw [hroot, inner_eq Ap _ hrnd hmTin htTin]
      simp [Scalar.scalarPairTree, CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.labels, CompactTree.twig, hmf, hmt, mixMoving]
    have hmR : mf ∈ B.root.labels := by
      rw [hroot, Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inr hmTin)
    have htR : mt ∈ B.root.labels := by
      rw [hroot, Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inr htTin)
    have hcur : ∀ b, B.current b = mark B.j b := by
      intro b
      simp [MixRow.current, hA]
    have hcurF : ∀ b, B.current b ∈ (C.tree σ).labels := by
      intro b
      rw [hcur, hlab]
      refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr ?_))
      rw [C.fresh]
      cases b <;> simp [marks]
    have hwR : (B.root.windowForks univ).Nodup := by
      rw [show B.root = combTree mf mt B.p Ap from hroot, comb_clocks, hApclk,
        show ((B.p ::ₘ 0 : Multiset ClockLevel)) = ↑[B.p] from rfl, Multiset.coe_add,
        Multiset.coe_nodup]
      exact hpw.imp ne_of_lt
    refine key mt (hinF _ htR) ((htr _ _ hmR htR).trans hroot_mt) (hcurF false) (hcurF true)
      ?_ hwR (hinF _ hmR) ?_
    · rw [hcur, hcur, hValid.stamp, hq]
    · intro o ho
      have hoR : (Sum.inl (Sum.inl o) : MixName s) ∈ B.root.labels := by
        rw [hroot, Spine.plug_labels]
        exact Multiset.mem_add.mpr (Or.inl (hApmem o ho))
      refine ⟨hinF _ hoR, ?_⟩
      rw [htr _ _ hmR hoR, hroot]
      apply side_lt Ap _ B.p hrnd hAplt hmTin (hApmem o ho)
      obtain ⟨i, b, rfl⟩ := hside0 o ho
      simp [Scalar.scalarPairTree, CompactTree.labels, CompactTree.forestLabels,
        CompactTree.twig, hmf, hmt, mixMoving]
  · have ht : B.p < B.q ∧ B.q < 1 := by simpa [hA, MixRow.p] using B.time
    set cf : MixName s := Sum.inl (Sum.inr false) with hcf
    set ct : MixName s := Sum.inl (Sum.inr true) with hct
    set Tin := (Placement.comb [(B.p, cf, ct)]).plug (Scalar.scalarPairTree mf mt B.q) with hTin
    have hroot0 : B.root = combTree mf mt B.q (Ap ++ [(B.p, cf, ct)]) := by
      simp only [MixRow.root, Sample.mixRoot, hA, ↓reduceIte]
      rfl
    have hroot : B.root = (Placement.comb Ap).plug Tin := by
      rw [hroot0]
      exact comb_append Ap [(B.p, cf, ct)] _
    have hmTin : mf ∈ Tin.labels := by
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    have hfTin : cf ∈ Tin.labels := by
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    have htTin : ct ∈ Tin.labels := by
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
    have hrnd : ((Placement.comb Ap).plug Tin).labels.Nodup := hroot ▸ hrootnd
    have hin : ∀ x, x ∈ Tin.labels → x ∈ B.root.labels := fun x hx => by
      rw [hroot, Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inr hx)
    have hlev1 : B.root.sharedLevel mf cf = B.p := by
      rw [hroot, inner_eq Ap _ hrnd hmTin hfTin]
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, hmf, hmt, hcf, hct,
        mixMoving]
    have hlev2 : B.root.sharedLevel cf ct = B.p := by
      rw [hroot, inner_eq Ap _ hrnd hfTin htTin]
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.sharedLevel, CompactTree.sharedLevelForest,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, hmf, hmt, hcf, hct,
        mixMoving]
    have hcur : ∀ b, B.current b = (Sum.inl (Sum.inr b) : MixName s) := by
      intro b
      simp [MixRow.current, hA]
    have hwR : (B.root.windowForks univ).Nodup := by
      rw [hroot0, comb_clocks, List.map_append, hApclk,
        show ((B.q ::ₘ 0 : Multiset ClockLevel)) = ↑[B.q] from rfl, Multiset.coe_add,
        Multiset.coe_nodup]
      refine List.Pairwise.imp ne_of_lt (List.pairwise_append.mpr ⟨hpw, ?_, ?_⟩)
      · exact List.pairwise_singleton _ _
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rcases List.mem_append.mp ha with ha | ha
        · exact ((List.pairwise_append.mp hpw).2.2 _ ha _ (List.mem_singleton_self _)).trans ht.1
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
          subst ha
          exact ht.1
    refine key cf (hinF _ (hin _ hfTin)) ((htr _ _ (hin _ hmTin) (hin _ hfTin)).trans hlev1)
      (by rw [hcur]; exact hinF _ (hin _ hfTin)) (by rw [hcur]; exact hinF _ (hin _ htTin))
      ?_ hwR (hinF _ (hin _ hmTin)) ?_
    · rw [hcur, hcur]
      exact (htr _ _ (hin _ hfTin) (hin _ htTin)).trans hlev2
    · intro o ho
      have hoR : (Sum.inl (Sum.inl o) : MixName s) ∈ B.root.labels := by
        rw [hroot, Spine.plug_labels]
        exact Multiset.mem_add.mpr (Or.inl (hApmem o ho))
      refine ⟨hinF _ hoR, ?_⟩
      rw [htr _ _ (hin _ hmTin) hoR, hroot]
      apply side_lt Ap _ B.p hrnd hAplt hmTin (hApmem o ho)
      obtain ⟨i, b, rfl⟩ := hside0 o ho
      simp [hTin, Placement.comb, Spine.plug, CompactForest.append, Scalar.scalarPairTree,
        CompactTree.labels, CompactTree.forestLabels, CompactTree.twig, hmf, hmt, hcf, hct,
        mixMoving]

end SKSharp.Lower.Proofs
