module
public import SX.Short.Statements.OrderedHigh
import ShortMixedStampedRun
import ShortMixedRelabel

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open scoped Classical Topology

noncomputable section

private theorem relabel_lists (A B : Labels) (h : A.card = B.card) :
    ∃ e : Equiv.Perm ℕ, A.toList.map e = B.toList ∧ A.map e.toEmbedding = B := by
  have hl : A.toList.length = B.toList.length := by simpa using h
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair A.toList.get
    (B.toList.get ∘ Fin.cast hl) A.nodup_toList.injective_get
    (B.nodup_toList.injective_get.comp (Fin.cast_injective hl))
  have hlist : A.toList.map e = B.toList := by
    apply List.ext_getElem (by simpa using hl)
    intro i hi hi'
    simpa only [List.getElem_map, List.get_eq_getElem, Function.comp_apply, Fin.val_cast] using
      he ⟨i, by simpa only [List.length_map] using hi⟩
  refine ⟨e, hlist, Finset.val_injective ?_⟩
  simpa only [← Multiset.map_coe, Finset.coe_toList, Finset.map_val, Equiv.coe_toEmbedding] using
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) hlist

private def relabel {O : Type} (e : Equiv.Perm ℕ) : Name O → Name O :=
  Sum.map id (Prod.map e id)

private theorem relabel_injective {O : Type} (e : Equiv.Perm ℕ) :
    Function.Injective (relabel (O := O) e) := by
  rintro (o | ⟨i, b⟩) (p | ⟨j, v⟩) h <;> simp_all [relabel, e.injective.eq_iff]

@[simp] private theorem relabel_mark {O : Type} (e : Equiv.Perm ℕ) (i : ℕ) (b : Bool) :
    relabel (O := O) e (mark i b) = mark (e i) b := rfl

private theorem relabel_tags {O : Type} (e : Equiv.Perm ℕ) {A B : Labels}
    (h : A.toList.map e = B.toList) :
    (tags (marks (O := O)) A).map (relabel e) = tags marks B := by
  rw [tags, tags, ← h, List.flatMap_map, List.map_flatMap]
  rfl

private theorem powerset_relabel (e : Equiv.Perm ℕ) (A : Labels) :
    (A.map e.toEmbedding).powerset = A.powerset.map (e.finsetCongr.toEmbedding) := by
  ext B
  constructor
  · intro h
    refine Finset.mem_map.mpr ⟨e.finsetCongr.symm B, ?_, e.finsetCongr.apply_symm_apply B⟩
    apply Finset.mem_powerset.mpr
    change B.map e.symm.toEmbedding ⊆ A
    exact Finset.map_symm_subset.mpr (Finset.mem_powerset.mp h)
  · intro h
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS))

private theorem cumulant_relabel (e : Equiv.Perm ℕ) (m m' : ScalarMoment)
    (h : ∀ b S, m' b (S.map e.toEmbedding) = m b S) (A : Labels) :
    cumulant m' (A.map e.toEmbedding) = cumulant m A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    have he : ((A.map e.toEmbedding).powerset.erase (A.map e.toEmbedding)) =
        (A.powerset.erase A).map e.finsetCongr.toEmbedding := by
      rw [powerset_relabel, Finset.map_erase]
      rfl
    rw [cumulant_eq, cumulant_eq m A, h, he, Finset.sum_map]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    change cumulant m' (S.map e.toEmbedding) * m' false (A.map e.toEmbedding \ S.map e.toEmbedding)
      = cumulant m S * m false (A \ S)
    rw [← Finset.map_sdiff, h,
      ih S (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2, (Finset.mem_erase.mp hS).1⟩)]

private theorem scalarMoment_relabel {O : Type} {m : ℕ} (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (L : (O → Bool) → ℝ) (e : Equiv.Perm ℕ)
    (T : CompactTree (Name O)) (hT : T.labels.Nodup) (b : Bool) (A : Labels) :
    Q.m μ L b (A.map e.toEmbedding) (T.rename (relabel e)) = Q.m μ L b A T := by
  rw [m_named, m_named, CompactTree.restore_rename]
  let F := fun z : Name O → Configuration 1 => SKRow.Schedule.lastPart L b A (fun x => z x 0)
  have hF (z : Name O → Configuration 1) :
      SKRow.Schedule.lastPart L b (A.map e.toEmbedding) (fun x => z x 0) =
        F (z ∘ relabel e) := by
    simp only [F, SKRow.Schedule.lastPart, Finset.prod_map, Equiv.coe_toEmbedding,
      SKRow.Schedule.lastPair, Function.comp_apply, relabel_mark]
    rfl
  simp_rw [hF]
  exact CompactTree.namedEval_rename_on_range _ _ _ _ _ (relabel_injective e)
    (by rwa [CompactTree.restore_labels]) F

private theorem markedFluctuation_relabel {O : Type} (D : Trial) (e : Equiv.Perm ℕ)
    (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration D.N) :
    markedFluctuation D (e i) (T.rename (relabel e)) z =
      markedFluctuation D i T (z ∘ relabel e) := by
  have hs := T.shareLeaf_rename (relabel e) (relabel_injective e) (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (relabel e) (relabel_injective e) (mark i false) (mark i true)
  simp only [relabel_mark] at hs hl
  simp only [markedFluctuation, hs, hl, atPair, Function.comp_apply, relabel_mark]

private theorem productMoment_relabel {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (e : Equiv.Perm ℕ) (A : Labels)
    (T : CompactTree (Name O)) (hT : T.labels.Nodup) :
    productMoment D ht G (A.map e.toEmbedding) (T.rename (relabel e)) =
      productMoment D ht G A T := by
  unfold productMoment
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, markedFluctuation_relabel]
  exact T.namedEval_rename_on_range _ _ _ _ (relabel_injective e) hT
    (fun z => G (old z) * ∏ i ∈ A, markedFluctuation D i T z)

private theorem productResponse_card {O : Type} [Fintype O] {m : ℕ}
    (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m) (G : (O → Configuration D.N) → ℝ)
    (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) (hT : T.orderedForks)
    (hN : T.labels = (emptyNames O).val)
    (hfix : ∀ e : Equiv.Perm ℕ, T.rename (relabel e) = T)
    {A B : Labels} (h : A.card = B.card) :
    productResponse D ht Q G L T A = productResponse D ht Q G L T B := by
  obtain ⟨e, hlist, he⟩ := relabel_lists A B h
  symm
  unfold productResponse
  rw [← (relabel_tags (O := O) e hlist), ← he]
  conv_lhs => arg 4; rw [← hfix e]
  rw [CompactTree.run_rename]
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 (tags marks A) hT
  intro U hU
  have hn : U.labels.Nodup := by
    rw [hU.2.2.1, hN, tags_labels]
    exact (active A).nodup
  rw [productMoment_relabel D ht G e A U hn]
  congr 1
  exact cumulant_relabel e _ _ (scalarMoment_relabel Q D.profile.val L e U hn) A

private theorem combTaylorTerm_range {O : Type} [Fintype O] {m : ℕ}
    (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m) (a b : O) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (hT : T.orderedForks) (hN : T.labels = (emptyNames O).val)
    (hfix : ∀ e : Equiv.Perm ℕ, T.rename (relabel e) = T) (i : ℕ) (hi : i ≤ 5) :
    combTaylorTerm D ht Q a b G T shortTiePool i =
      (Q.alpha / 2)^i / (i.factorial : ℝ) *
        productResponse D ht Q G (Heat.Sites.pair a b) T (Finset.range i) := by
  unfold combTaylorTerm
  have hp : i ≤ shortTiePool.card := by simpa [shortTiePool] using hi
  let v := (Q.alpha / 2)^i * productResponse D ht Q G (Heat.Sites.pair a b) T (Finset.range i)
  have he : poolAverage shortTiePool i
      (fun A => (Q.alpha / 2)^A.card * productResponse D ht Q G (Heat.Sites.pair a b) T A) = v := by
    rw [← poolAverage_const shortTiePool hp v]
    unfold poolAverage
    congr 1
    apply Finset.sum_congr rfl
    intro A hA
    have hcard := (Finset.mem_powersetCard.mp hA).2
    change (Q.alpha / 2)^A.card * productResponse D ht Q G (Heat.Sites.pair a b) T A = v
    rw [productResponse_card D ht Q G (Heat.Sites.pair a b) T hT hN hfix
      (show A.card = (Finset.range i).card by simpa using hcard), hcard]
  rw [he]
  dsimp [v]
  ring

private theorem ready_component {D : Trial} {m : ℕ} (hm : 0 < m)
    (ht : D.ρ ∈ Ioo (0 : ℝ) 1) (hc : WeakClock D) (T : ShortTieCharts D)
    (ready : ShortTieReady D m hm ht hc T)
    {x : JointTimes 1} (hx : x ∈ jointDomain D 1 (· < ·))
    (G : JointTest 1 D.N) {a : ℕ} (ha : a ∈ Finset.Icc 3 4) :
    T.terms 1 (x, G) (if a = 3 then 6 else 7) =
      combTaylorTerm D ht.1 (Heat.CompactRow.ofTrial D hm ht hc)
        (none, false) (none, true) G (jointTree x) shortTiePool a := by
  obtain ⟨-, -, -, -, -, hterms, -⟩ := ready 0
  have h := (hterms x hx G).1
  have ha34 : a = 3 ∨ a = 4 := by
    rw [Finset.mem_Icc] at ha
    omega
  rcases ha34 with rfl | rfl
  · simpa [jointTerms, combCubic] using congrFun h 6
  · simpa [jointTerms, combHigherResponse] using congrFun h 7

private theorem jointPast_single (q : Level) :
    jointPast ![q] = [(q, .inl (some 0, false), .inl (some 0, true))] := by
  simp [jointPast, List.ofFn_succ]

private theorem jointTree_single (q p : Level) :
    jointTree (![q], p) =
      .fork q (.cons (.twig (.inl (some 0, false))) (.cons (.twig (.inl (some 0, true)))
        (.cons (Scalar.scalarPairTree (.inl (none, false)) (.inl (none, true)) p) .nil))) := by
  rw [jointTree, jointPast_single, comb_cons, comb_empty]

private theorem jointTree_ordered (q p : Level) (hq : 0 < q) (hp : q < p) :
    (jointTree (![q], p)).orderedForks := by
  have h : StrictAt 0 (jointTree (![q], p)) := by
    apply (comb_order _ _ _ _ _).mpr
    simp [jointPast_single, hq, hp, hq.trans hp]
  exact h.2

private theorem jointTree_relabel (q p : Level) (e : Equiv.Perm ℕ) :
    (jointTree (![q], p)).rename (relabel e) = jointTree (![q], p) := by
  simp only [jointTree_single, Scalar.scalarPairTree, CompactTree.rename,
    CompactForest.rename, CompactTree.rename_twig]
  rfl

private theorem chartSet_values {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 ∧ c.set q p σ 1 = 1 ∧ c.set q p σ c.q = q ∧ c.set q p σ c.p = p := by
  have h0p := c.hq.trans c.hp
  have hq1 := c.hp.trans c.ht
  simp [ShortOrderedChart.set, c.hq.ne, h0p.ne, c.ht.ne', hq1.ne', c.hp.ne]

private theorem chartTree_retime {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    (jointTree (![c.q], c.p)).retimeClocks (c.set q p σ) = jointTree (![q], p) := by
  obtain ⟨-, -, hq, hp⟩ := chartSet_values c q p σ
  simp [jointTree_single, Scalar.scalarPairTree, CompactTree.twig, CompactTree.retimeClocks,
    CompactForest.retimeClocks, hq, hp]

private theorem freeSlot_ne {a : ℕ} {c : ShortOrderedChart a} {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {u : Level} (hu : u ∈ R.freeSlots) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
  have h := c.panel.fresh.2 x hx
  have hqp : ∀ t ∈ ([c.q, c.p] : List Level), t ∈ (jointTree (![c.q], c.p)).forkNodes := by
    intro t ht
    change t ∈ (historyTree (none, false) (none, true) c.p (jointPast ![c.q])).forkNodes
    apply (comb_forks t).mpr
    simpa [jointPast_single] using ht
  exact ⟨h.1, c.panel.slots_top x hx, (fun he => h.2 (hqp _ (by simp [he]))),
    fun he => h.2 (hqp _ (by simp [he]))⟩

private theorem chartSet_update {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times)
    {u : Level} (hu : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p) (r : Level) :
    c.set q p (Function.update σ u r) = Function.update (c.set q p σ) u r := by
  funext v
  by_cases hv : v = u
  · subst v
    simp [ShortOrderedChart.set, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  · simp [ShortOrderedChart.set, Function.update_apply, hv]

private theorem integrateSlots_chartSet {a : ℕ} (c : ShortOrderedChart a) (q p : Level)
    (ν : Measure Level) (F : Times → ℝ) (us : List Level) (σ : Times)
    (h : ∀ u ∈ us, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p) :
    integrateSlots ν F us (c.set q p σ) = integrateSlots ν (fun τ => F (c.set q p τ)) us σ := by
  induction us generalizing σ with
  | nil => rfl
  | cons u us ih =>
    simp only [integrateSlots]
    apply integral_congr_ae (.of_forall fun r => ?_)
    rw [← chartSet_update c q p σ (h _ List.mem_cons_self)]
    exact ih _ (fun v hv => h _ (List.mem_cons_of_mem _ hv))

private theorem slotsAE_chartSet {a : ℕ} (c : ShortOrderedChart a) (q p : Level)
    (ν : Measure Level) (P : Times → Prop) (us : List Level) (σ : Times)
    (h : ∀ u ∈ us, u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p) :
    SlotsAE ν P us (c.set q p σ) ↔ SlotsAE ν (fun τ => P (c.set q p τ)) us σ := by
  induction us generalizing σ with
  | nil => rfl
  | cons u us ih =>
    simp only [SlotsAE]
    apply eventually_congr
    exact .of_forall fun r => by
      rw [← chartSet_update c q p σ (h _ List.mem_cons_self)]
      exact ih _ (fun v hv => h _ (List.mem_cons_of_mem _ hv))

private def tracePayoff {s n} (d : ShortOrderedData s n) (G : JointTest 1 d.D.N)
    (A : Labels) : CompactTree (Name (JointName 1)) → ℝ :=
  endpointCubicTest d.D d.f.ht.1 d.Q id G (Heat.Sites.pair (none, false) (none, true)) A

private theorem tracePayoff_measurable {s n} (d : ShortOrderedData s n) (G : JointTest 1 d.D.N)
    (A : Labels) : TreeTestMeasurable (fun _ : Unit => tracePayoff d G A) :=
  endpointCubicTest_measurable d.D d.f.ht.1 d.Q id measurable_id (fun _ : Unit => G)
    (fun _ => measurable_const) _ (fun w => (pair_abs _ _ w).le) A

private theorem tracePayoff_bounded {s n} (d : ShortOrderedData s n) (G : JointTest 1 d.D.N)
    (A : Labels) : ∃ C ≥ 0, ∀ U, ‖tracePayoff d G A U‖ ≤ C := by
  obtain ⟨C, hC, hG⟩ := finite_bound G
  refine ⟨cumulantBound A * (C * 2^A.card), by positivity, ?_⟩
  exact endpointCubicTest_bound d.D d.f.ht.1 d.Q id zero_le_two hC (fun _ h => h) G hG _
    (fun w => (pair_abs _ _ w).le) A

private def routeTrace {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (G : JointTest 1 d.D.N) (q p : Level) : ℝ :=
  integrateSlots d.ν (fun τ => R.panel d.weights (tracePayoff d G (Finset.range a)) (c.set q p τ))
    R.freeSlots id

private def panelTrace {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (G : JointTest 1 d.D.N) (q p : Level) : ℝ :=
  (d.Q.alpha / 2)^a / (a.factorial : ℝ) * (c.panels.map fun R =>
    if shortOrderedLive R (Finset.range a) then routeTrace d c R G q p else 0).sum

private theorem endpointProductMoment_dead {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O))
    (i : ℕ) (hi : i ∈ A) (h : T.shareLeaf (mark i false) (mark i true)) :
    endpointProductMoment D ht id G A T = 0 := by
  let S := (shapeOf T).1
  let r := (shapeOf T).2
  have he : CompactShape.realize S r = T := realize_shapeOf T
  rw [← he, endpointProductMoment, endpointValue_realize]
  have hzero (z : Outcome (Configuration D.N) S) : productEndpointFamily D id G A S r z = 0 := by
    unfold productEndpointFamily
    rw [Finset.prod_eq_zero hi, mul_zero]
    simp [he, markedFluctuation, h]
  simp_rw [hzero, integral_zero]

private theorem routeTrace_dead {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (G : JointTest 1 d.D.N) (q p : Level)
    (h : ¬shortOrderedLive R (Finset.range a)) : routeTrace d c R G q p = 0 := by
  unfold shortOrderedLive at h
  push Not at h
  obtain ⟨i, hi, hshare⟩ := h
  have hz (σ : Times) : R.panel d.weights (tracePayoff d G (Finset.range a)) (c.set q p σ) = 0 := by
    have hs : (R.tree.retimeClocks (c.set q p σ)).shareLeaf (mark i false) (mark i true) :=
      (CompactTree.retime_shareLeaf _ _ _ _).mpr hshare
    simp [Route.panel, tracePayoff, endpointCubicTest,
      endpointProductMoment_dead d.D d.f.ht.1 G _ _ i hi hs]
  unfold routeTrace
  simp_rw [hz]
  generalize R.freeSlots = us, (id : Times) = σ
  induction us generalizing σ <;> simp_all [integrateSlots]

private theorem productResponse_panels {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (G : JointTest 1 d.D.N) (q p : Level) (hT : (jointTree (![q], p)).orderedForks) :
    productResponse d.D d.f.ht.1 d.Q G (Heat.Sites.pair (none, false) (none, true))
      (jointTree (![q], p)) (Finset.range a) =
        (c.panels.map fun R => if shortOrderedLive R (Finset.range a)
          then routeTrace d c R G q p else 0).sum := by
  let ν := d.ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  let _ : IsFiniteMeasure d.weights.free := parisiFreeMeasure_finite d.D.profile.val d.D.s
  obtain ⟨C, hC, hb⟩ := tracePayoff_bounded d G (Finset.range a)
  have hp := run_panels (CompactWeights.ofFree_bounded d.D.s ν)
    (CompactWeights.ofFree_left_measurable d.D.s ν) (CompactWeights.ofFree_right_measurable d.D.s ν)
    (tracePayoff_measurable d G (Finset.range a)) hC hb c.panel.fresh (c.set q p id)
  change ((jointTree (![c.q], c.p)).retimeClocks (c.set q p id)).run d.weights
    (c.set q p id 0) (c.slots.map Prod.fst) (tracePayoff d G (Finset.range a)) =
      (c.panels.map fun R => integrateSlots d.ν
        (R.panel d.weights (tracePayoff d G (Finset.range a))) R.freeSlots (c.set q p id)).sum at hp
  rw [(chartSet_values c q p id).1, chartTree_retime c q p id, c.panel.tags_eq] at hp
  rw [← endpointCubicTest_run d.D d.f.ht.1 d.Q G _ _ _ hT]
  change (jointTree (![q], p)).run d.weights 0 (tags marks (Finset.range a)) (tracePayoff d G _) = _
  rw [hp]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  rw [integrateSlots_chartSet c q p ν _ R.freeSlots id (fun u hu => freeSlot_ne hR hu)]
  change routeTrace d c R G q p =
    if shortOrderedLive R (Finset.range a) then routeTrace d c R G q p else 0
  by_cases h : shortOrderedLive R (Finset.range a)
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, routeTrace_dead d c R G q p h]

private theorem strict_panelTrace {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (ha : a ∈ Finset.Icc 3 4) (G : JointTest 1 d.D.N)
    (q p : Level) (hx : (![q], p) ∈ jointDomain d.D 1 (· < ·))
    (hq : 0 < q) (hp : q < p) :
    d.f.T.terms 1 ((![q], p), G) (if a = 3 then 6 else 7) = panelTrace d c G q p := by
  have hT := jointTree_ordered q p hq hp
  have hN : (jointTree (![q], p)).labels = (emptyNames (JointName 1)).val := by
    rw [← chartTree_retime c q p id, CompactTree.retime_labels]
    exact c.panel.names
  have hi : a ≤ 5 := ((Finset.mem_Icc.mp ha).2).trans (by decide)
  rw [ready_component d.f.hm d.f.ht d.f.hc d.f.T d.f.ready hx G ha,
    combTaylorTerm_range d.D d.f.ht.1 d.Q _ _ G _ hT hN (jointTree_relabel q p) a hi,
    productResponse_panels d c G q p hT]
  rfl

private theorem cumulant_continuous {X : Type*} [TopologicalSpace X]
    (M : X → ScalarMoment) (hM : ∀ b A, Continuous (fun x => M x b A)) (A : Labels) :
    Continuous (fun x => cumulant (M x) A) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    simp_rw [cumulant_eq (A := A)]
    apply (hM true A).sub
    apply continuous_finsetSum
    intro B hB
    exact (ih B (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2, (Finset.mem_erase.mp hB).1⟩)).mul
      (hM false (A \ B))

private theorem tracePayoff_continuous {s n} (d : ShortOrderedData s n)
    (G : JointTest 1 d.D.N) (A : Labels) (S : CompactShape (Name (JointName 1))) :
    Continuous (fun r : clocks S => tracePayoff d G A (CompactShape.realize S r)) := by
  let _ := clockSecondCountable S
  let L := Heat.Sites.pair (O := JointName 1) (none, false) (none, true)
  have hS : Continuous (fun r : clocks S => scalarFactor d.Q d.D.profile.val L A
      (CompactShape.realize S r)) := by
    apply cumulant_continuous (fun r b B => d.Q.m d.D.profile.val L b B (CompactShape.realize S r))
    intro b B
    apply continuous_iff_continuousAt.mpr
    intro r
    exact endpointValue_tendsto d.Q.scalarModel d.Q.floor tendsto_const_nhds d.Q.levelClock_mono
      d.Q.levelClock_zero d.Q.levelClock_continuous
      (fun _ => scalarObservable L b B) (scalarObservable L b B) S
      ((clockTendsto_iff S id r).mpr tendsto_id)
      (fun z => (continuous_scalarObservable L b B S z).continuousAt.tendsto)
  have hP : Continuous (fun r : clocks S => endpointProductMoment d.D d.f.ht.1 id G A
      (CompactShape.realize S r)) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    let F := productEndpointFamily d.D id G A
    exact endpointValue_tendsto (Thermal.trialCompleted d.D d.f.ht.1) d.D.s tendsto_const_nhds
      monotone_id rfl continuous_id (fun _ => F) F S ((clockTendsto_iff S id r).mpr tendsto_id)
      (fun z => by
        have hf : Continuous (fun t : clocks S => F S t z) := by
          simpa only [F, jointPhysicalTest_realize, productEndpointFamily, id_eq] using
            jointPhysicalTest_continuous d.D G A S z
        exact hf.continuousAt.tendsto)
  exact hS.mul hP

private theorem measurable_chartSet {a : ℕ} (c : ShortOrderedChart a) (q p : Level) :
    Measurable (c.set q p) :=
  measurable_update_left.comp
    (measurable_update_left.comp (measurable_update_left.comp measurable_update_left))

private theorem continuous_chartSet_eval {a : ℕ} (c : ShortOrderedChart a) (σ : Times)
    (u : Level) : Continuous (fun z : Level × Level => c.set z.1 z.2 σ u) := by
  by_cases hp : u = c.p
  · simpa only [ShortOrderedChart.set, hp, Function.update_self] using
      (continuous_snd : Continuous (fun z : Level × Level => z.2))
  simp only [ShortOrderedChart.set, Function.update_of_ne hp]
  by_cases hq : u = c.q
  · simpa only [hq, Function.update_self] using
      (continuous_fst : Continuous (fun z : Level × Level => z.1))
  simp only [Function.update_of_ne hq]
  exact continuous_const

private theorem routeTrace_continuous {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (hR : R ∈ c.panels) (G : JointTest 1 d.D.N)
    (hν : ∀ q, d.ν {q} = 0) : Continuous (fun z : Level × Level => routeTrace d c R G z.1 z.2) := by
  let w := d.weights
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  let F := tracePayoff d G (Finset.range a)
  have hw := ofFree_continuous d.D.s hν
  obtain ⟨B, hB, hb⟩ := tracePayoff_bounded d G (Finset.range a)
  have hJ : Regular (R.panel w F) := R.regular_panel (CompactWeights.ofFree_bounded d.D.s d.ν)
    hw.1.measurable hw.2.measurable (tracePayoff_measurable d G _) hB hb hR
  obtain ⟨C, _, hC⟩ := hJ.bound
  apply continuous_iff_continuousAt.mpr
  intro z
  let J (x : Level × Level) (σ : Times) := R.panel w F (c.set x.1 x.2 σ)
  change Tendsto (fun x => integrateSlots d.ν (J x) R.freeSlots id) (𝓝 z)
    (𝓝 (integrateSlots d.ν (J z) R.freeSlots id))
  apply tendsto_integrateSlots R.freeSlots id J (J z) C
    (fun x => hJ.meas.comp (measurable_chartSet c x.1 x.2)) (fun x σ => hC (c.set x.1 x.2 σ))
  have hSep := R.slotsAE_separated hν (R.clean_draws c.panel.fresh hR) (c.set z.1 z.2 id)
  apply SlotsAE.mono _ _ ((slotsAE_chartSet c z.1 z.2 d.ν _ R.freeSlots id
    (fun _ hu => freeSlot_ne hR hu)).mp hSep)
  intro σ hσ
  have hT (u : Level) : Tendsto (fun x : Level × Level => c.set x.1 x.2 σ u) (𝓝 z)
      (𝓝 (c.set z.1 z.2 σ u)) := (continuous_chartSet_eval c σ u).continuousAt.tendsto
  have hF : Tendsto (fun x : Level × Level => F (R.tree.retimeClocks (c.set x.1 x.2 σ))) (𝓝 z)
      (𝓝 (F (R.tree.retimeClocks (c.set z.1 z.2 σ)))) := by
    let S := (shapeOf R.tree).1
    let r := (shapeOf R.tree).2
    have hr (τ : Times) : R.tree.retimeClocks τ = CompactShape.realize S (mapClocks τ S r) := by
      rw [realize_mapClocks_retime, realize_shapeOf]
    simp_rw [hr]
    exact (tracePayoff_continuous d G (Finset.range a) S).continuousAt.tendsto.comp
      ((clockTendsto_iff S _ _).mp (treeClockTendsto_retime S r hT))
  exact (R.factor_tendsto hw.1 hw.2 _ _ hT hσ).mul hF

private theorem panelTrace_continuous {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (G : JointTest 1 d.D.N) (hν : ∀ q, d.ν {q} = 0) :
    Continuous (fun z : Level × Level => panelTrace d c G z.1 z.2) := by
  unfold panelTrace
  apply continuous_const.mul
  have hsum (rs : List ShortOrderedRoute) (hrs : ∀ R ∈ rs, R ∈ c.panels) :
      Continuous (fun z : Level × Level => (rs.map fun R =>
        if shortOrderedLive R (Finset.range a) then routeTrace d c R G z.1 z.2 else 0).sum) := by
    induction rs with
    | nil => exact continuous_const
    | cons R rs ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Continuous.add ?_ (ih fun V hV => hrs V (List.mem_cons_of_mem _ hV))
      by_cases h : shortOrderedLive R (Finset.range a)
      · simpa only [ite_eq_left h] using routeTrace_continuous d c R (hrs R List.mem_cons_self) G hν
      · simpa only [ite_eq_right h] using
          (continuous_const : Continuous (fun _ : Level × Level => (0 : ℝ)))
  exact hsum c.panels (fun _ h => h)

private theorem jointDomain_single (D : Trial) (x : JointTimes 1) (r : Level → Level → Prop) :
    x ∈ jointDomain D 1 r ↔ r (x.1 0) x.2 ∧
      x.1 0 ∈ Ioo (0 : Level) 1 ∩ freeSupport D ∧ x.2 ∈ Ioo (0 : Level) 1 ∩ freeSupport D := by
  simp [jointDomain, List.ofFn_succ, and_assoc]

private theorem strict_subset_weak (D : Trial) :
    jointDomain D 1 (· < ·) ⊆ jointDomain D 1 (· ≤ ·) := by
  intro y hy
  obtain ⟨hqp, hq, hp⟩ := (jointDomain_single D y (· < ·)).mp hy
  exact (jointDomain_single D y (· ≤ ·)).mpr ⟨hqp.le, hq, hp⟩

private theorem strict_panelTrace_eqOn {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (ha : a ∈ Finset.Icc 3 4) (G : JointTest 1 d.D.N) :
    Set.EqOn (fun y : JointTimes 1 => d.f.T.terms 1 (y, G) (if a = 3 then 6 else 7))
      (fun y : JointTimes 1 => panelTrace d c G (y.1 0) y.2) (jointDomain d.D 1 (· < ·)) := by
  rintro ⟨v, p⟩ hy
  have hv : ![v 0] = v := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  obtain ⟨hqp, hq, _⟩ := (jointDomain_single d.D (v, p) (· < ·)).mp hy
  have hy' : (![v 0], p) ∈ jointDomain d.D 1 (· < ·) := by rw [hv]; exact hy
  have h := strict_panelTrace d c ha G (v 0) p hy' hq.1.1 hqp
  rw [hv] at h
  exact h

private theorem continuousOn_fixed_component {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {V : Set X}
    {F : X × Y → Fin 8 → ℝ} (hF : ContinuousOn F (V ×ˢ univ)) (G : Y) (i : Fin 8) :
    ContinuousOn (fun x => F (x, G) i) V := by
  have hpair : Continuous (fun x : X => (x, G)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun x : X => (x, G)) V (V ×ˢ univ) := fun _ h => ⟨h, mem_univ _⟩
  exact ((continuous_apply i).comp_continuousOn hF).comp hpair.continuousOn hmaps

private theorem continuous_jointTimes_one :
    Continuous (fun y : JointTimes 1 => (y.1 0, y.2)) := by
  exact ((continuous_apply (0 : Fin 1)).comp continuous_fst).prodMk continuous_snd

private theorem weak_panelTrace {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (ha : a ∈ Finset.Icc 3 4) (hν : ∀ q, d.ν {q} = 0) (G : JointTest 1 d.D.N)
    (x : JointTimes 1) (hx : x ∈ jointDomain d.D 1 (· ≤ ·)) :
    d.f.T.terms 1 (x, G) (if a = 3 then 6 else 7) = panelTrace d c G (x.1 0) x.2 := by
  have hf := continuousOn_fixed_component (d.f.ready 0).2.1 G (if a = 3 then 6 else 7)
  have hg := (panelTrace_continuous d c G hν).comp continuous_jointTimes_one
  exact (strict_panelTrace_eqOn d c ha G).of_subset_closure hf hg.continuousOn
    (strict_subset_weak d.D) (d.f.ready 0).1 hx

private theorem routeTrace_eq_panel {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (R : ShortOrderedRoute) (b : Bool) (z : ShortOrderedZ) :
    routeTrace d c R (d.G z) z.2 (shortOrderedEnd b z) =
      d.panel c R (Finset.range a) (shortOrderedEnd b) z := by
  simp only [routeTrace, Route.panel, tracePayoff, endpointCubicTest, ShortOrderedData.panel,
    ShortOrderedData.coeff, ShortOrderedData.phys, mul_assoc]

private theorem panelTrace_eq_table {s n a} (d : ShortOrderedData s n) (c : ShortOrderedChart a)
    (b : Bool) (z : ShortOrderedZ) :
    panelTrace d c (d.G z) z.2 (shortOrderedEnd b z) = d.table c false b z := by
  simp [panelTrace, ShortOrderedData.table, routeTrace_eq_panel d c]

private theorem orderedEnd_carrier {s n} {d : ShortOrderedData s n} {k : ℕ}
    (hd : d.Geometry k) (b : Bool) :
    ∀ᵐ z ∂d.χ, shortOrderedEnd b z ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D := by
  have hm : Measurable (shortOrderedEnd b) := by
    cases b
    · exact measurable_snd
    · exact measurable_fst
  exact ae_of_ae_map hm.aemeasurable
    ((hd.carrier.mono fun _ h => h.1).filter_mono (ae_mono (hd.dom b)))

public theorem ShortOrderedHighTrace : SKSharp.ShortOrderedHighTraceStatement := by
  intro normalize s n d k hd a ha c b
  have hν := (normalize.1 d.D d.f.m d.f.hm d.f.size d.f.ht d.f.hc
    d.x.geometry.2.2.1).2.2.1
  have hOrder : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    (d.pair.actual.pair.mono fun _ h => h.1.le).filter_mono (ae_mono d.pair.history.dominated)
  filter_upwards [orderedEnd_carrier hd.geom false, orderedEnd_carrier hd.geom b, hOrder]
    with z hq hp hqp
  have hx : (![z.2], shortOrderedEnd b z) ∈ jointDomain d.D 1 (· ≤ ·) := by
    apply (jointDomain_single d.D _ (· ≤ ·)).mpr
    exact ⟨by cases b <;> simp [shortOrderedEnd, hqp], hq, hp⟩
  exact (weak_panelTrace d c ha hν (d.G z) _ hx).trans (panelTrace_eq_table d c b z)

end
end SKSharp.Short.Proofs
