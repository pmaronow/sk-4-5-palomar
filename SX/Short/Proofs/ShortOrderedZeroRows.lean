module
public import SX.Short.Statements.OrderedZero
import SitesScalarTrim
import Mathlib.Topology.Order.LeftRightNhds

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology BigOperators
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactShape Cavity

noncomputable section

set_option maxHeartbeats 600000

private def renameMarks {O : Type} (π : Equiv.Perm ℕ) : Equiv.Perm (Name O) :=
  Equiv.sumCongr (Equiv.refl O) (Equiv.prodCongr π (Equiv.refl Bool))

@[simp] private theorem renameMarks_old {O : Type} (π : Equiv.Perm ℕ) (o : O) :
    renameMarks π (.inl o) = .inl o := rfl

@[simp] private theorem renameMarks_mark {O : Type} (π : Equiv.Perm ℕ) (i : ℕ) (b : Bool) :
    renameMarks (O := O) π (mark i b) = mark (π i) b := rfl

private theorem perm_pair {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ π : Equiv.Perm ℕ, π i = k ∧ π j = l := by
  let σ := Equiv.swap i k
  have hi : σ i = k := Equiv.swap_apply_left i k
  have hj : σ j ≠ k := by
    rw [← hi]
    exact σ.injective.ne hij.symm
  let τ := Equiv.swap (σ j) l
  refine ⟨σ.trans τ, ?_, Equiv.swap_apply_left (σ j) l⟩
  change τ (σ i) = k
  rw [hi]
  exact Equiv.swap_apply_of_ne_of_ne hj.symm hkl

private theorem markedFluctuation_relabel {O : Type} (D : Trial) (π : Equiv.Perm ℕ)
    (i : ℕ) (T : CompactTree (Name O)) (z : Name O → Configuration D.N) :
    markedFluctuation D (π i) (T.rename (renameMarks π)) z =
      markedFluctuation D i T (z ∘ renameMarks π) := by
  have hs := T.shareLeaf_rename (renameMarks π) (renameMarks π).injective
    (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (renameMarks π) (renameMarks π).injective
    (mark i false) (mark i true)
  simp only [renameMarks_mark] at hs hl
  simp only [markedFluctuation, hs, hl, atPair, Function.comp_apply, renameMarks_mark]

private theorem productMoment_relabel {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (π : Equiv.Perm ℕ) (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    productMoment D ht G (A.map π.toEmbedding) (T.rename (renameMarks π)) =
      productMoment D ht G A T := by
  unfold productMoment
  have h := T.namedEval_rename_on_range (Thermal.trialCompleted D ht) D.profile.val D.s
    (renameMarks π) (renameMarks π).injective hn
    (fun z => G (old z) * ∏ i ∈ A, markedFluctuation D i T z)
  rw [← h]
  congr 1
  funext z
  simp only [Finset.prod_map, Equiv.toEmbedding_apply, markedFluctuation_relabel]
  rfl

private theorem scalarMoment_relabel {O : Type} {m : ℕ} (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (π : Equiv.Perm ℕ) (L : (O → Bool) → ℝ) (b : Bool)
    (A : Labels) (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    Q.m μ L b (A.map π.toEmbedding) (T.rename (renameMarks π)) = Q.m μ L b A T := by
  rw [m_named, m_named, CompactTree.restore_rename]
  let U := Rearranged.restore Q.levelClock 0 T
  have hU : U.labels.Nodup := by simpa only [U, CompactTree.restore_labels] using hn
  have h := U.namedEval_rename_on_range Q.scalarModel (μ.map Q.levelClock) Q.floor
    (renameMarks π) (renameMarks π).injective hU
    (fun z => SKRow.Schedule.lastPart L b A (fun x => z x 0))
  rw [← h]
  congr 1
  funext z
  simp only [SKRow.Schedule.lastPart, SKRow.Schedule.lastPair, Finset.prod_map,
    Equiv.toEmbedding_apply, Function.comp_apply, renameMarks_old, renameMarks_mark]

private theorem scalarFactor_relabel {O : Type} {m : ℕ} (Q : CompactRow m)
    (μ : Paper.ParisiMeasure) (π : Equiv.Perm ℕ) (L : (O → Bool) → ℝ) {i j : ℕ}
    (hij : i ≠ j) (T : CompactTree (Name O)) (hn : T.labels.Nodup) :
    scalarFactor Q μ L {π i, π j} (T.rename (renameMarks π)) = scalarFactor Q μ L {i, j} T := by
  have h (b : Bool) (A : Labels) := scalarMoment_relabel Q μ π L b A T hn
  have hpair (b : Bool) := h b {i, j}
  have hi (b : Bool) := h b {i}
  have hj (b : Bool) := h b {j}
  have hnil (b : Bool) := h b ∅
  simp only [Finset.map_insert, Finset.map_singleton, Finset.map_empty,
    Equiv.toEmbedding_apply] at hpair hi hj hnil
  unfold scalarFactor
  rw [cumulant_two _ _ _ (π.injective.ne hij), cumulant_two _ _ _ hij]
  simp only [cumulant_one, hpair, hi, hj, hnil]

private theorem offGate_relabel {O : Type} (π : Equiv.Perm ℕ) (i : ℕ) (p : Level)
    (T : CompactTree (Name O)) :
    clockGateFactor (hardClockGate p) (pairClockGate (π i) false) (T.rename (renameMarks π)) =
      clockGateFactor (hardClockGate p) (pairClockGate i false) T := by
  have hs := T.shareLeaf_rename (renameMarks π) (renameMarks π).injective
    (mark i false) (mark i true)
  have hl := T.sharedLevel_rename (renameMarks π) (renameMarks π).injective
    (mark i false) (mark i true)
  simp only [renameMarks_mark] at hs hl
  simp only [clockGateFactor, pairClockGate, hs, hl]
  rfl

private theorem jointPast_single (q : Level) :
    jointPast (![q] : Fin 1 → Level) = [(q, .inl (some 0, false), .inl (some 0, true))] := by
  simp [jointPast, List.ofFn_succ]

private theorem jointTree_relabel (π : Equiv.Perm ℕ) (q p : Level) :
    (jointTree (![q], p)).rename (renameMarks π) = jointTree (![q], p) := by
  simp only [jointTree, jointPast_single, comb_cons, comb_empty, Scalar.scalarPairTree,
    CompactTree.rename, CompactForest.rename, CompactTree.rename_twig, renameMarks_old]

private theorem jointTree_strict {q p : Level} (hq : 0 < q) (hp : q < p) :
    StrictAt 0 (jointTree (![q], p)) := by
  rw [jointTree, comb_order]
  simp [jointPast_single, hq, hp, hq.trans hp]

private theorem offResponse_insertion_order {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (hν : ∀ p, d.ν {p} = 0) {i j : ℕ} (hij : i ≠ j) (q p : Level)
    (hT : (jointTree (![q], p)).orderedForks)
    (hL : (jointTree (![q], p)).labels = (active ∅).val) (hp₀ : 0 < p) (hp₁ : p < 1)
    (G : JointTest 1 d.D.N) :
    offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G i j p (jointTree (![q], p)) =
      gatedProductRun d.D d.f.ht.1 d.Q G (pair ShortOrderedFour.a ShortOrderedFour.b) {i, j} p
        (offGates (JointName 1) i j) (jointTree (![q], p)) (marks i ++ marks j) := by
  obtain ⟨C, hC, hG⟩ := finite_bound G
  exact gatedProductRun_perm d.D d.f.hm d.f.size d.f.ht d.f.hc hν G hC
    (fun w => by simpa only [Real.norm_eq_abs] using hG w) _ (fun w => (pair_abs _ _ w).le)
    _ p hp₀ hp₁ _ (gates_pair_mem i j false false) _ hT hL rfl (tags_pair_perm i j hij)

private theorem offResponse_relabel {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (hν : ∀ p, d.ν {p} = 0) {i j k l : ℕ} (hij : i ≠ j) (hkl : k ≠ l) (q p : Level)
    (hT : (jointTree (![q], p)).orderedForks)
    (hL : (jointTree (![q], p)).labels = (active ∅).val) (hp₀ : 0 < p) (hp₁ : p < 1)
    (G : JointTest 1 d.D.N) :
    offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G i j p (jointTree (![q], p)) =
      offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G k l p (jointTree (![q], p)) := by
  obtain ⟨π, hi, hj⟩ := perm_pair hij hkl
  subst k
  subst l
  rw [offResponse_insertion_order d hν hij q p hT hL hp₀ hp₁ G,
    offResponse_insertion_order d hν (π.injective.ne hij) q p hT hL hp₀ hp₁ G]
  let T := jointTree (![q], p)
  let F (i j : ℕ) (U : CompactTree (Name (JointName 1))) : ℝ :=
    clockGateProduct (hardClockGate p) (offGates (JointName 1) i j) U *
      (scalarFactor d.Q d.D.profile.val (pair ShortOrderedFour.a ShortOrderedFour.b) {i, j} U *
        productMoment d.D d.f.ht.1 G {i, j} U)
  change T.run d.weights 0 (marks i ++ marks j) (F i j) =
    T.run d.weights 0 (marks (π i) ++ marks (π j)) (F (π i) (π j))
  have hnames : (marks (O := JointName 1) i ++ marks j).map (renameMarks π) =
      marks (π i) ++ marks (π j) := by simp [marks]
  have hrename : T.rename (renameMarks π) = T := jointTree_relabel π q p
  conv_rhs => rw [← hnames, ← hrename, CompactTree.run_rename]
  apply Sites.run_congr (keep := fun _ => False) d.weights (fun _ _ => id) _ _ hT
  intro U _ _ hU
  have hn : U.labels.Nodup := by
    rw [hU, hL, ← Multiset.coe_eq_coe.mpr (tags_pair_perm (O := JointName 1) i j hij), tags_labels]
    exact (active _).nodup
  have hprod := productMoment_relabel d.D d.f.ht.1 π G {i, j} U hn
  simp only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply] at hprod
  simp only [F, offGates, clockGateProduct, List.map_cons, List.map_nil, List.prod_cons,
    offGate_relabel, scalarFactor_relabel _ _ _ _ hij U hn, hprod]

private theorem set_at_start (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne]

private theorem set_at_top (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ 1 = 1 := by
  simp [ShortOrderedChart.set, c.ht.ne', (c.hp.trans c.ht).ne']

private theorem set_at_old (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem set_at_current (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p := by
  simp [ShortOrderedChart.set]

private theorem retime_joint (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    (jointTree (![c.q], c.p)).retimeClocks (c.set q p σ) = jointTree (![q], p) := by
  simp only [jointTree, jointPast_single, comb_cons, comb_empty, Scalar.scalarPairTree,
    CompactTree.retimeClocks, CompactForest.retimeClocks, set_at_old, set_at_current]
  rfl

private theorem chart_slots (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) :
    0 ∉ R.freeSlots ∧ 1 ∉ R.freeSlots ∧ e.c.q ∉ R.freeSlots ∧ e.c.p ∉ R.freeSlots := by
  have hq : e.c.q ∈ (jointTree (![e.c.q], e.c.p)).forkNodes := by
    rw [jointTree, comb_forks]
    simp [jointPast_single]
  have hp : e.c.p ∈ (jointTree (![e.c.q], e.c.p)).forkNodes := history_pivot
  exact ⟨fun h => freeSlots_disjoint e.c.panel.fresh hR h (Finset.mem_insert_self _ _),
    e.c.panel.route_top hR,
    fun h => freeSlots_disjoint e.c.panel.fresh hR h (Finset.mem_insert_of_mem hq),
    fun h => freeSlots_disjoint e.c.panel.fresh hR h (Finset.mem_insert_of_mem hp)⟩

private def orderedExpansion {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (G : JointTest 1 d.D.N) (q p : Level) : ℝ :=
  stampedRun d.weights 0 e.c.slots (jointTree (![e.c.q], e.c.p)) (e.c.set q p id)
    e.c.p (offGates (JointName 1) e.i e.j)
    (pairTest d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G e.i e.j)

private theorem orderedExpansion_sum {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (G : JointTest 1 d.D.N) (q p : Level) :
    orderedExpansion d e G q p = (e.c.panels.map fun R =>
      if e.c.active R (Finset.range 2) then
        pairRoute d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G e.i e.j R
          (e.c.set q p id) else 0).sum := by
  unfold orderedExpansion stampedRun
  apply congrArg List.sum
  apply List.map_congr_left
  intro R _
  rw [ShortOrderedChart.active, e.pool]
  exact off_stamp d.D d.f.ht.1 d.Q d.weights R (e.c.set q p id)

private theorem panel_eq_pairRoute {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) (b : Bool) (z : ShortOrderedZ) :
    d.panel e.c R (Finset.range 2) (shortOrderedEnd b) z =
      pairRoute d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b (d.G z) e.i e.j R
        (e.c.set z.2 (shortOrderedEnd b z) id) := by
  obtain ⟨h0, h1, hq, hp⟩ := chart_slots e hR
  unfold ShortOrderedData.panel ShortOrderedData.coeff ShortOrderedData.phys
  rw [e.pool]
  simp only [mul_assoc]
  let F := R.panel d.weights
    (pairTest d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b (d.G z) e.i e.j)
  change integrateSlots d.ν (fun σ => F (e.c.set z.2 (shortOrderedEnd b z) σ)) R.freeSlots id =
    integrateSlots d.ν F R.freeSlots (e.c.set z.2 (shortOrderedEnd b z) id)
  unfold ShortOrderedChart.set
  rw [← integrateSlots_update _ _ _ hp, ← integrateSlots_update _ _ _ hq,
    ← integrateSlots_update _ _ _ h1, ← integrateSlots_update _ _ _ h0]

private theorem orderedExpansion_end {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (b : Bool) (z : ShortOrderedZ) :
    orderedExpansion d e (d.G z) z.2 (shortOrderedEnd b z) = d.routeSum e b z := by
  rw [orderedExpansion_sum, ShortOrderedData.routeSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  rw [panel_eq_pairRoute d e hR]

private theorem offResponse_eq_expansion {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (hν : ∀ p, d.ν {p} = 0) (G : JointTest 1 d.D.N) {q p : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G e.i e.j p (jointTree (![q], p)) =
      orderedExpansion d e G q p := by
  have hc : CombPanel ShortOrderedFour.a ShortOrderedFour.b e.c.p 0
      (jointPast ![e.c.q]) e.c.slots {e.i, e.j} := e.pool ▸ e.c.panel
  have ha : Assigned ShortOrderedFour.a ShortOrderedFour.b e.c.p 0 (jointPast ![e.c.q])
      (e.c.set q p id) := by
    refine ⟨set_at_start _ _ _ _, set_at_top _ _ _ _, ?_, ?_⟩
    · rw [set_at_current]
      exact hp
    · change StrictAt 0 ((jointTree (![e.c.q], e.c.p)).retimeClocks (e.c.set q p id))
      rw [retime_joint]
      exact jointTree_strict hq hqp
  have h := offResponse_routes d.D d.f.ht.1 d.Q hν hc ha G
  change offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G e.i e.j
      (e.c.set q p id e.c.p) ((jointTree (![e.c.q], e.c.p)).retimeClocks (e.c.set q p id)) = _ at h
  rw [set_at_current, retime_joint] at h
  rw [orderedExpansion_sum]
  simp only [ShortOrderedChart.active, e.pool]
  exact h

private theorem pool_at_pair {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (hν : ∀ p, d.ν {p} = 0) (G : JointTest 1 d.D.N) {q p : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    combZeroCurrent d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G
      (jointTree (![q], p)) p shortTiePool =
      d.Q.alpha ^ 2 / 8 * offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G
        e.i e.j p (jointTree (![q], p)) := by
  let T := jointTree (![q], p)
  let F (i j : ℕ) := offResponse d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G i j p T
  have hL : T.labels = (active ∅).val := by
    change (jointTree (![q], p)).labels = _
    rw [← retime_joint e.c q p id, CompactTree.retime_labels]
    exact e.c.panel.names
  have he : ∀ A ∈ shortTiePool.powersetCard 2,
      F (combMark A) (combMark (A.erase (combMark A))) = F e.i e.j := by
    intro A hA
    have hne := (combMark_pair (Finset.mem_powersetCard.mp hA).2).1
    exact offResponse_relabel d hν hne e.neq q p (jointTree_strict hq hqp).2 hL (hq.trans hqp) hp G
  change d.Q.alpha ^ 2 / 8 * poolAverage shortTiePool 2
      (fun A => F (combMark A) (combMark (A.erase (combMark A)))) = _
  congr 1
  calc
    _ = poolAverage shortTiePool 2 (fun _ => F e.i e.j) := by
      unfold poolAverage
      rw [Finset.sum_congr rfl he]
    _ = F e.i e.j := poolAverage_const _ (by simp [shortTiePool]) _

private def physicalSupport (D : Trial) : Set Level := Ioo (0 : Level) 1 ∩ freeSupport D

private theorem jointDomain_one (D : Trial) {q p : Level} {r : Level → Level → Prop}
    (hq : q ∈ physicalSupport D) (hp : p ∈ physicalSupport D) (hqp : r q p) :
    ((![q], p) : JointTimes 1) ∈ jointDomain D 1 r := by
  refine ⟨by simpa [List.ofFn_succ] using hqp, ?_⟩
  intro u hu
  have hu' : u = q ∨ u = p := by simpa [List.ofFn_succ] using hu
  rcases hu' with rfl | rfl
  · exact hq
  · exact hp

private theorem row_eq_strict {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (hν : ∀ p, d.ν {p} = 0) (G : JointTest 1 d.D.N) {q p : Level}
    (hq : q ∈ physicalSupport d.D) (hp : p ∈ physicalSupport d.D) (hqp : q < p) :
    d.f.T.terms 1 ((![q], p), G) 3 = d.Q.alpha ^ 2 / 8 * orderedExpansion d e G q p := by
  obtain ⟨_, _, _, _, _, hs, _, _, _⟩ := d.f.ready 0
  rw [(hs _ (jointDomain_one d.D hq hp hqp) G).1]
  change combZeroCurrent d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G
    (jointTree (![q], p)) p shortTiePool = _
  rw [pool_at_pair d e hν G hq.1.1 hqp hp.1.2, offResponse_eq_expansion d e hν G hq.1.1 hqp hp.1.2]

private theorem productEndpoint_continuous (D : Trial) (G : JointTest 1 D.N) (A : Labels)
    (P : CompactShape (Name (JointName 1))) (w : Outcome (Configuration D.N) P) :
    Continuous (fun t : clocks P => productEndpointFamily D id G A P t w) := by
  have hMean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  simp only [productEndpointFamily, id_eq, markedFluctuation, shareLeaf_realize]
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  by_cases hi : coincide (mark i false) (mark i true) P
  · simp only [hi, ite_true]
    exact continuous_const
  · simp only [hi, ite_false]
    exact continuous_const.sub (hMean.comp (continuous_sharedLevel _ _ P))

private theorem pairTest_continuous {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (G : JointTest 1 d.D.N) (i j : ℕ) (P : CompactShape (Name (JointName 1))) :
    Continuous (fun t : clocks P =>
      pairTest d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G i j (P.realize t)) := by
  let _ := clockSecondCountable P
  unfold pairTest endpointCubicTest
  apply Continuous.mul
  · apply continuous_iff_continuousAt.mpr
    intro t
    unfold scalarFactor
    apply cumulant_tendsto
    intro b U _
    let F := scalarObservable (pair ShortOrderedFour.a ShortOrderedFour.b) b U
    exact endpointValue_tendsto d.Q.scalarModel d.Q.floor tendsto_const_nhds
      d.Q.levelClock_mono d.Q.levelClock_zero d.Q.levelClock_continuous (fun _ => F) F P
      ((clockTendsto_iff P _ _).mpr tendsto_id) (fun _ => tendsto_const_nhds)
  · apply continuous_iff_continuousAt.mpr
    intro t
    unfold endpointProductMoment
    let F := productEndpointFamily d.D id G {i, j}
    exact endpointValue_tendsto (Thermal.trialCompleted d.D d.f.ht.1) d.D.s tendsto_const_nhds
      monotone_id rfl continuous_id (fun _ => F) F P ((clockTendsto_iff P _ _).mpr tendsto_id)
      (fun w => (productEndpoint_continuous d.D G {i, j} P w).continuousAt.tendsto)

private theorem orderedExpansion_continuous {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (hν : ∀ p, d.ν {p} = 0) (G : JointTest 1 d.D.N) (q : Level) :
    Continuous (orderedExpansion d e G q) := by
  let _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  obtain ⟨C, hC, hG⟩ := finite_bound G
  let T := jointTree (![e.c.q], e.c.p)
  let F := pairTest d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b G e.i e.j
  have hp : e.c.p ∈ T.forkNodes := history_pivot
  have h := continuous_stampedRun_update d.D.s d.ν hν 0 e.c.slots T e.c.panel.fresh
    (e.c.set q e.c.p id) e.c.p hp (offGates (JointName 1) e.i e.j) F
    (pairTest_continuous d G e.i e.j) _ (mul_nonneg (by unfold cumulantBound; positivity) (by positivity))
    (pairTest_bound d.D d.f.ht.1 d.Q ShortOrderedFour.a ShortOrderedFour.b hC hG e.i e.j)
  have hset (p : Level) : Function.update (e.c.set q e.c.p id) e.c.p p = e.c.set q p id := by
    simp only [ShortOrderedChart.set, Function.update_idem]
  change Continuous (fun p : Level =>
    stampedRun d.weights 0 e.c.slots T (e.c.set q p id) e.c.p (offGates (JointName 1) e.i e.j) F)
  simpa only [hset] using h

private theorem row_eq_diagonal {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) (hν : ∀ p, d.ν {p} = 0) (G : JointTest 1 d.D.N) {q : Level}
    (hq : q ∈ physicalSupport d.D) (hlimit : (𝓝[physicalSupport d.D ∩ Ioi q] q).NeBot) :
    d.f.T.terms 1 ((![q], q), G) 3 = d.Q.alpha ^ 2 / 8 * orderedExpansion d e G q q := by
  obtain ⟨_, hcont, _, _, _, _, _, _, _⟩ := d.f.ready 0
  let U := physicalSupport d.D ∩ Ioi q
  let y (p : Level) : JointTimes 1 × JointTest 1 d.D.N := ((![q], p), G)
  let f (p : Level) := d.f.T.terms 1 (y p) 3
  let g (p : Level) := d.Q.alpha ^ 2 / 8 * orderedExpansion d e G q p
  have hy : Continuous y := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hmaps : MapsTo y U (jointDomain d.D 1 (· ≤ ·) ×ˢ univ) := fun p hp =>
    ⟨jointDomain_one d.D hq hp.1 (le_of_lt hp.2), mem_univ _⟩
  have hyq : y q ∈ jointDomain d.D 1 (· ≤ ·) ×ˢ univ :=
    ⟨jointDomain_one d.D hq hq le_rfl, mem_univ _⟩
  have hcomp := (hcont (y q) hyq).comp hy.continuousWithinAt hmaps
  have hf : ContinuousWithinAt f U q :=
    (continuous_apply (3 : Fin 8)).continuousAt.comp_continuousWithinAt hcomp
  have hg : Continuous g := continuous_const.mul (orderedExpansion_continuous d e hν G q)
  have heq : f =ᶠ[𝓝[U] q] g := by
    filter_upwards [self_mem_nhdsWithin (s := U) (a := q)] with p hp
    exact row_eq_strict d e hν G hq hp.1 hp.2
  let _ : (𝓝[U] q).NeBot := hlimit
  exact tendsto_nhds_unique_of_eventuallyEq hf.tendsto hg.continuousWithinAt.tendsto heq

private theorem ae_earlier_limit {s : ShortScope} {n k : ℕ} (d : ShortOrderedData s n)
    (hg : d.Geometry k) (hν : ∀ p, d.ν {p} = 0) :
    ∀ᵐ q ∂d.x.η, q ∈ physicalSupport d.D ∧ (𝓝[physicalSupport d.D ∩ Ioi q] q).NeBot := by
  let _ : NullSingletonClass d.ν := ⟨hν⟩
  have hbad := (countable_setOfPred_isolated_right_within (s := physicalSupport d.D)).ae_notMem d.ν
  filter_upwards [hg.carrier, hbad.filter_mono (ae_mono hg.νdom)] with q hq hn
  exact ⟨hq.1, ⟨fun hb => hn ⟨hq.1, hb⟩⟩⟩

private theorem ae_endpoint {s : ShortScope} {n k : ℕ} (d : ShortOrderedData s n)
    (hg : d.Geometry k) (b : Bool) {P : Level → Prop} (hP : ∀ᵐ q ∂d.x.η, P q) :
    ∀ᵐ z ∂d.χ, P (shortOrderedEnd b z) := by
  have hm : Measurable (shortOrderedEnd b) := by
    cases b
    · exact measurable_snd
    · exact measurable_fst
  exact ae_of_ae_map hm.aemeasurable (hP.filter_mono (ae_mono (hg.dom b)))

public theorem ShortOrderedZeroRows : SKSharp.ShortOrderedZeroRowsStatement := by
  intro hNorm s n d k hg e b
  have hν : ∀ p, d.ν {p} = 0 :=
    (hNorm.1 d.D d.f.m d.f.hm d.f.size d.f.ht d.f.hc d.x.geometry.2.2.1).2.2.1
  have hq := ae_endpoint d hg.geom false (ae_earlier_limit d hg.geom hν)
  have hp := ae_endpoint d hg.geom true (hg.geom.carrier.mono fun _ h => h.1)
  have hord := d.pair.actual.pair.filter_mono (ae_mono d.pair.history.dominated)
  filter_upwards [hq, hp, hord] with z hq hp hz
  rw [← orderedExpansion_end d e b z]
  cases b
  · exact row_eq_diagonal d e hν (d.G z) hq.1 hq.2
  · exact row_eq_strict d e hν (d.G z) hq.1 hp hz.1

end

end SKSharp.Short.Proofs
