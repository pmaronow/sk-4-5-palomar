module
public import SX.Short.Statements.OrderedHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open Cavity
open scoped Classical

noncomputable section

private abbrev JointTree := CompactTree (Name (JointName 1))

private abbrev currentPair : (JointName 1 → Bool) → ℝ :=
  Heat.Sites.pair (none, false) (none, true)

private def masked (I : Labels) (q p : Level) (F : JointTree → ℝ) (U : JointTree) : ℝ :=
  if ∀ i ∈ I, U.sharedLevel (mark i false) (mark i true) ∉ [q, p] then F U else 0

private theorem masked_measurable (I : Labels) (q p : Level) {F : JointTree → ℝ}
    (hF : TreeTestMeasurable (fun _ : Unit => F)) :
    TreeTestMeasurable (fun _ : Unit => masked I q p F) := by
  intro t
  let _ := clockBorel t
  have hlevel (i : ℕ) : Measurable (fun y : Unit × clocks t =>
      (CompactShape.realize t y.2).sharedLevel (mark i false) (mark i true)) :=
    (continuous_sharedLevel _ _ t).measurable.comp measurable_snd
  let S : Finset Level := {q, p}
  have hset : {y : Unit × clocks t |
      ∀ i ∈ I, (CompactShape.realize t y.2).sharedLevel (mark i false) (mark i true) ∉ [q, p]} =
      ⋂ i ∈ I, (fun y : Unit × clocks t =>
        (CompactShape.realize t y.2).sharedLevel (mark i false) (mark i true)) ⁻¹' (S : Set Level)ᶜ := by
    ext y
    simp [S]
  unfold masked
  apply Measurable.ite _ (hF t) measurable_const
  rw [hset]
  exact Finset.measurableSet_biInter _ fun i _ => (hlevel i) (S.measurableSet.compl)

private theorem run_congr_weak {X : Type} (w : CompactWeights) (xs : List X)
    (T : CompactTree X) (f g : CompactTree X → ℝ) (hT : Deletion.Ordered 0 T)
    (h : ∀ U, Deletion.Ordered 0 U → f U = g U) : T.run w 0 xs f = T.run w 0 xs g := by
  induction xs generalizing T with
  | nil => exact h T hT
  | cons x xs ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x 0 T hT _ _ (fun U hU => ih U hU)

private theorem endpointMoment_weak (D : Trial) (ht : 0 < D.ρ) (G : JointTest 1 D.N)
    (I : Labels) (U : JointTree) (hU : Deletion.Ordered 0 U) :
    endpointProductMoment D ht id G I U = productMoment D ht G I U := by
  unfold endpointProductMoment endpointValue productMoment CompactTree.namedEval
  dsimp only
  rw [clip_eq _ _ _ (Heat.Sites.forward 0 U hU), mapClocks_id]
  simp only [productEndpointFamily, realize_shapeOf, id_eq]

private theorem endpointMoment_share (D : Trial) (ht : 0 < D.ρ) (G : JointTest 1 D.N)
    {I : Labels} {U : JointTree} {i : ℕ} (hi : i ∈ I)
    (h : U.shareLeaf (mark i false) (mark i true)) : endpointProductMoment D ht id G I U = 0 := by
  have hprod (w : Name (JointName 1) → Configuration D.N) :
      ∏ j ∈ I, markedFluctuation D j U w = 0 :=
    Finset.prod_eq_zero hi (ite_eq_left h)
  simp only [endpointProductMoment, endpointValue, productEndpointFamily, realize_shapeOf,
    id_eq, hprod, mul_zero, integral_zero]

private theorem jointTree_weak (q p : Level) (hqp : q ≤ p) :
    Deletion.Ordered 0 (jointTree (![q], p)) := by
  have hq : (0 : Level) ≤ q := bot_le
  simp [jointTree, jointPast, comb_cons, comb_empty, Scalar.scalarPairTree,
    CompactTree.twig, Deletion.Ordered, Deletion.OrderedForest, hq, hqp]

private theorem jointTree_retime (q p : Level) (σ : Times) :
    (jointTree (![q], p)).retimeClocks σ = jointTree (![σ q], σ p) := by
  rfl

private theorem chart_forkNodes {a : ℕ} (c : ShortOrderedChart a) :
    (jointTree (![c.q], c.p)).forkNodes = {c.q, c.p} := by
  ext u
  simp [jointTree, jointPast, comb_forks]

private theorem set_stamps {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 ∧ c.set q p σ 1 = 1 ∧ c.set q p σ c.q = q ∧ c.set q p σ c.p = p := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne, (c.hp.trans c.ht).ne', c.ht.ne', c.hp.ne]

private theorem free_avoids_stamps {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) : 0 ∉ R.freeSlots ∧ 1 ∉ R.freeSlots ∧ c.q ∉ R.freeSlots ∧ c.p ∉ R.freeSlots := by
  have hout (u : Level) (hu : u ∈ R.freeSlots) : u ∉ insert 0 ({c.q, c.p} : Finset Level) := by
    rw [← chart_forkNodes c]
    exact freeSlots_disjoint c.panel.fresh hR hu
  exact ⟨fun h => hout 0 h (by simp), c.panel.route_top hR,
    fun h => hout c.q h (by simp), fun h => hout c.p h (by simp)⟩

private theorem integrateSlots_set {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (ν : Measure Level) (F : Times → ℝ) (q p : Level) (σ : Times) :
    integrateSlots ν (fun τ => F (c.set q p τ)) R.freeSlots σ =
      integrateSlots ν F R.freeSlots (c.set q p σ) := by
  obtain ⟨h0, h1, hq, hp⟩ := free_avoids_stamps c hR
  unfold ShortOrderedChart.set
  rw [integrateSlots_update _ (fun τ => F (Function.update (Function.update (Function.update τ 1 1) c.q q) c.p p)) _ h0,
    integrateSlots_update _ (fun τ => F (Function.update (Function.update τ c.q q) c.p p)) _ h1,
    integrateSlots_update _ (fun τ => F (Function.update τ c.p p)) _ hq,
    integrateSlots_update _ F _ hp]

private theorem live_split {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (hLive : shortOrderedLive R (Finset.range a)) {i : ℕ}
    (hi : i ∈ Finset.range a) :
    let u := R.tree.sharedLevel (mark i false) (mark i true)
    u ∈ R.freeSlots ∨ u = c.q ∨ u = c.p := by
  have hlab := c.panel.route_labels hR
  have hnd : R.tree.labels.Nodup := by
    rw [hlab]
    exact (active _).nodup
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hlab, Finset.mem_val, active_mark]
    exact hi
  have hfork := sharedLevel_mem hnd (hm false) (hm true) (hLive i hi)
  simpa only [chart_forkNodes c, Finset.mem_insert, Finset.mem_singleton] using
    (route_has_slot hR _).mp hfork

private theorem mask_iff_fresh {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (hLive : shortOrderedLive R (Finset.range a)) (q p : Level) (σ : Times)
    (hσ : ∀ u ∈ R.freeSlots, σ u ∉ [q, p]) :
    (∀ i ∈ Finset.range a, (R.tree.retimeClocks (c.set q p σ)).sharedLevel
      (mark i false) (mark i true) ∉ [q, p]) ↔ ShortOrderedChart.fresh R (Finset.range a) := by
  obtain ⟨_, ht, hsq, hsp⟩ := set_stamps c q p σ
  obtain ⟨h0, h1, hq, hp⟩ := free_avoids_stamps c hR
  constructor
  · intro h i hi
    have hn := h i hi
    rw [retime_sharedLevel _ ht] at hn
    rcases live_split c hR hLive hi with hf | he | he
    · exact hf
    · exact False.elim (hn (by simp [he, hsq]))
    · exact False.elim (hn (by simp [he, hsp]))
  · intro h i hi
    let u := R.tree.sharedLevel (mark i false) (mark i true)
    have hu : u ∈ R.freeSlots := h i hi
    have hne (t : Level) (hn : t ∉ R.freeSlots) : u ≠ t := fun he => hn (he ▸ hu)
    have hsu : c.set q p σ u = σ u := by
      simp only [ShortOrderedChart.set, Function.update_of_ne (hne _ hp),
        Function.update_of_ne (hne _ hq), Function.update_of_ne (hne _ h1),
        Function.update_of_ne (hne _ h0)]
    rw [retime_sharedLevel _ ht, hsu]
    exact hσ u hu

variable {s : ShortScope} {n a : ℕ}

private abbrev terminal (d : ShortOrderedData s n) (a : ℕ) (q : Level) : JointTree → ℝ :=
  endpointCubicTest d.D d.f.ht.1 d.Q id (shortTieClip d.D d.H q) currentPair (Finset.range a)

private theorem freshTerm_run (d : ShortOrderedData s n) (q p : Level) (hqp : q ≤ p) :
    shortFreshTerm d.D d.f.ht.1 d.Q (![q], p) (shortTieClip d.D d.H q) a =
      (d.Q.alpha / 2)^a / (a.factorial : ℝ) *
        (jointTree (![q], p)).run d.weights 0 (tags marks (Finset.range a))
          (masked (Finset.range a) q p (terminal d a q)) := by
  unfold shortFreshTerm
  apply congrArg ((d.Q.alpha / 2)^a / (a.factorial : ℝ) * ·)
  refine run_congr_weak _ _ _ _ _ (jointTree_weak q p hqp) ?_
  intro U hU
  change masked (Finset.range a) q p (fun V => scalarFactor d.Q d.D.profile.val currentPair
    (Finset.range a) V * productMoment d.D d.f.ht.1 (shortTieClip d.D d.H q) (Finset.range a) V) U = _
  unfold masked
  split_ifs
  · simp only [terminal, endpointCubicTest, endpointMoment_weak d.D d.f.ht.1 _ _ _ hU]
  · rfl

private theorem masked_run_panels (d : ShortOrderedData s n) (c : ShortOrderedChart a) (q p : Level) :
    (jointTree (![q], p)).run d.weights 0 (tags marks (Finset.range a))
      (masked (Finset.range a) q p (terminal d a q)) =
    (c.panels.map fun R => integrateSlots d.ν
      (fun σ => R.panel d.weights (masked (Finset.range a) q p (terminal d a q)) (c.set q p σ))
      R.freeSlots id).sum := by
  have : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have : IsFiniteMeasure d.weights.free := ‹IsFiniteMeasure d.ν›
  let G := shortTieClip d.D d.H q
  have hL : ∀ w, |currentPair w| ≤ 1 := fun w => (pair_abs _ _ w).le
  obtain ⟨C, hC, hG⟩ := finite_bound G
  have hm := endpointCubicTest_measurable d.D d.f.ht.1 d.Q id measurable_id
    (fun _ : Unit => G) (fun _ => measurable_const) currentPair hL (Finset.range a)
  let K := |cumulantBound (Finset.range a) * (C * 2 ^ (Finset.range a).card)|
  have hK : 0 ≤ K := abs_nonneg _
  have hb (U : JointTree) : ‖masked (Finset.range a) q p (terminal d a q) U‖ ≤ K := by
    unfold masked
    split_ifs
    · exact (endpointCubicTest_bound d.D d.f.ht.1 d.Q id zero_le_two hC (fun _ hx => hx)
        G hG currentPair hL (Finset.range a) U).trans (le_abs_self _)
    · rw [norm_zero]
      exact hK
  have hrun := run_panels (w := d.weights) (T := jointTree (![c.q], c.p))
    (CompactWeights.ofFree_bounded d.D.s d.ν)
    (CompactWeights.ofFree_left_measurable d.D.s d.ν) (CompactWeights.ofFree_right_measurable d.D.s d.ν)
    (masked_measurable (Finset.range a) q p hm) hK hb c.panel.fresh (c.set q p id)
  obtain ⟨h0, _, hq, hp⟩ := set_stamps c q p id
  rw [jointTree_retime, hq, hp, h0, c.panel.tags_eq] at hrun
  rw [hrun]
  apply congrArg List.sum
  exact List.map_congr_left fun R hR => (integrateSlots_set c hR d.ν _ q p id).symm

private theorem masked_panel (d : ShortOrderedData s n) (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (b : Bool) (z : ShortOrderedZ) :
    integrateSlots d.ν (fun σ => R.panel d.weights
        (masked (Finset.range a) z.2 (shortOrderedEnd b z) (terminal d a z.2))
        (c.set z.2 (shortOrderedEnd b z) σ)) R.freeSlots id =
      if shortOrderedLive R (Finset.range a) ∧ ShortOrderedChart.fresh R (Finset.range a)
      then d.panel c R (Finset.range a) (shortOrderedEnd b) z else 0 := by
  let q := z.2
  let p := shortOrderedEnd b z
  let I := Finset.range a
  change integrateSlots d.ν (fun σ => R.panel d.weights (masked I q p (terminal d a q))
    (c.set q p σ)) R.freeSlots id =
      if shortOrderedLive R I ∧ ShortOrderedChart.fresh R I
      then d.panel c R I (shortOrderedEnd b) z else 0
  have : NullSingletonClass d.ν := ⟨actualFree_atomless d.x.geometry.2.1 d.x.geometry.2.2.1⟩
  have hAE : ∀ᵐ u ∂d.ν, u ∈ {v : Level | v ∉ [q, p]} := (List.finite_toSet [q, p]).countable.ae_notMem _
  calc
    _ = integrateSlots d.ν (fun σ =>
        if shortOrderedLive R I ∧ ShortOrderedChart.fresh R I then
          R.panel d.weights (terminal d a q) (c.set q p σ) else 0) R.freeSlots id := by
      apply integrateSlots_congr_good d.ν R.freeSlots hAE
      intro σ hσ
      by_cases hLive : shortOrderedLive R I
      · have he := mask_iff_fresh c hR hLive q p σ hσ
        unfold Route.panel masked
        by_cases hf : ShortOrderedChart.fresh R I
        · rw [ite_eq_left (he.mpr hf), ite_eq_left ⟨hLive, hf⟩]
        · have hout : ¬(shortOrderedLive R I ∧ ShortOrderedChart.fresh R I) := fun h => hf h.2
          rw [ite_eq_right (fun hm => hf (he.mp hm)), ite_eq_right hout, mul_zero]
      · have hdead := hLive
        unfold shortOrderedLive at hdead
        push Not at hdead
        obtain ⟨i, hi, hs⟩ := hdead
        have hs' := (retime_shareLeaf (c.set q p σ) _ _ R.tree).mpr hs
        have hzero := endpointMoment_share d.D d.f.ht.1 (shortTieClip d.D d.H q)
          (I := Finset.range a) hi hs'
        have hz : terminal d a q (R.tree.retimeClocks (c.set q p σ)) = 0 := by
          simp only [terminal, endpointCubicTest, hzero, mul_zero]
        simp only [hLive, false_and, Route.panel, masked, hz, ite_self, mul_zero]
    _ = _ := by
      by_cases h : shortOrderedLive R I ∧ ShortOrderedChart.fresh R I
      · simp only [ite_eq_left h, Route.panel, terminal, endpointCubicTest, ShortOrderedData.panel,
          ShortOrderedData.coeff, ShortOrderedData.phys, currentPair, q, p, I, mul_assoc]
      · simp only [ite_eq_right h, integrateSlots_zero]

private theorem trace_at (d : ShortOrderedData s n) (c : ShortOrderedChart a) (b : Bool)
    (z : ShortOrderedZ) (hqp : z.2 ≤ shortOrderedEnd b z) :
    d.freshTerm a b z = d.table c true b z := by
  unfold ShortOrderedData.freshTerm ShortOrderedData.table
  rw [freshTerm_run d z.2 (shortOrderedEnd b z) hqp, masked_run_panels d c]
  apply congrArg ((d.Q.alpha / 2)^a / (a.factorial : ℝ) * ·)
  apply congrArg List.sum
  refine List.map_congr_left fun R hR => ?_
  have hf : (True → ShortOrderedChart.fresh R (Finset.range a)) ↔
      ShortOrderedChart.fresh R (Finset.range a) := ⟨fun h => h trivial, fun h _ => h⟩
  simpa only [Bool.true_eq, hf] using masked_panel d c hR b z

public theorem ShortOrderedFreshTrace : SKSharp.ShortOrderedFreshTraceStatement := by
  intro _ s n d k _ a _ c b
  change d.freshTerm a b =ᵐ[d.χ] d.table c true b
  have horder : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun _ hz => hz.1.le)
  filter_upwards [horder] with z hz
  apply trace_at d c b z
  cases b with
  | false => exact le_rfl
  | true => exact hz

end
end SKSharp.Short.Proofs
