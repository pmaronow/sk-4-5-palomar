module
public import SX.Short.Statements.OrderedZero
import HeatTwoBoxPrice
import HeatCombPrefix

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Cubic Heat.Spine
open Scalar Cavity UpperFlank Moving Thermal
open scoped Classical Topology BigOperators

noncomputable section

variable {s : ShortScope} {n : ℕ}

private theorem stamp_q_ne_zero (c : ShortOrderedChart 2) : c.q ≠ 0 := ne_of_gt c.hq
private theorem stamp_p_ne_zero (c : ShortOrderedChart 2) : c.p ≠ 0 :=
  ne_of_gt (c.hq.trans c.hp)

private theorem set_q (c : ShortOrderedChart 2) (q t : Level) (σ : Times) :
    c.set q t σ c.q = q := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem set_p (c : ShortOrderedChart 2) (q t : Level) (σ : Times) :
    c.set q t σ c.p = t := by
  simp [ShortOrderedChart.set]

private theorem set_zero (c : ShortOrderedChart 2) (q t : Level) (σ : Times) :
    c.set q t σ 0 = 0 := by
  simp [ShortOrderedChart.set, (stamp_q_ne_zero c).symm, (stamp_p_ne_zero c).symm, zero_ne_one]

private theorem set_move (c : ShortOrderedChart 2) (q t t' : Level) (σ : Times) :
    Function.update (c.set q t σ) c.p t' = c.set q t' σ := by
  simp only [ShortOrderedChart.set, Function.update_idem]

private theorem set_measurable (c : ShortOrderedChart 2) (q t : Level) :
    Measurable (c.set q t) := by
  have hm (a b : Level) : Measurable (fun σ : Times => Function.update σ a b) :=
    measurable_update_left
  exact (hm c.p t).comp ((hm c.q q).comp ((hm 1 1).comp (hm 0 0)))

private theorem set_strict (c : ShortOrderedChart 2) {q t : Level} (hq : 0 < q) (ht : q < t)
    (σ : Times) : StrictAt (c.set q t σ 0)
      ((jointTree (![c.q], c.p)).retimeClocks (c.set q t σ)) := by
  have he : (jointTree (![c.q], c.p)).retimeClocks (c.set q t σ) = jointTree (![q], t) := by
    simp only [jointTree, jointPast, List.ofFn_succ, List.ofFn_zero,
      Matrix.cons_val_zero, comb_cons, comb_empty, CompactTree.retimeClocks,
      CompactForest.retimeClocks, CompactTree.twig, scalarPairTree, set_q, set_p]
  rw [set_zero, he, jointTree, comb_order]
  simp [jointPast, hq, ht, hq.trans ht]

private theorem free_ne_stamps (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {u : Level} (hu : u ∈ R.freeSlots) :
    u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
  have h := (c.panel.fresh.2 a ha).2
  have h' : a.2 ≠ c.q ∧ a.2 ≠ c.p := by
    change a.2 ∉ (combTree _ _ _ _).forkNodes at h
    rw [comb_forks] at h
    simpa [jointPast] using h
  exact ⟨(c.panel.fresh.2 a ha).1, c.panel.slots_top a ha, h'.1, h'.2⟩

private theorem set_pair (c : ShortOrderedChart 2) {u v : Level}
    (hu : u ≠ 0 ∧ u ≠ 1 ∧ u ≠ c.q ∧ u ≠ c.p)
    (hv : v ≠ 0 ∧ v ≠ 1 ∧ v ≠ c.q ∧ v ≠ c.p)
    (q t : Level) (σ : Times) (x y : Level) :
    c.set q t (pairTimes σ u v x y) = pairTimes (c.set q t σ) u v x y := by
  unfold ShortOrderedChart.set pairTimes
  rw [Function.update_comm hv.1, Function.update_comm hv.2.1,
    Function.update_comm hv.2.2.1, Function.update_comm hv.2.2.2,
    Function.update_comm hu.1, Function.update_comm hu.2.1,
    Function.update_comm hu.2.2.1, Function.update_comm hu.2.2.2]

private theorem free_order (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q t : Level} (hq : 0 < q) (ht : q < t) (σ : Times) :
    StrictAt 0 (R.tree.retimeClocks (c.set q t σ)) ↔ c.legal R q t σ := by
  have h := order_route (c.set q t σ) hR
  have hbase := set_strict c hq ht σ
  rw [set_zero] at h hbase
  rw [and_iff_right hbase] at h
  exact h

private theorem legal_measurable (c : ShortOrderedChart 2) (R : ShortOrderedRoute) (q t : Level) :
    MeasurableSet {σ : Times | c.legal R q t σ} := by
  have one (e : Draw) : MeasurableSet {σ : Times | e.Allows (c.set q t σ)} := by
    cases e with
    | stay | join => simp [Draw.Allows]
    | birth u a b =>
      exact (Draw.measurableDomain a b).preimage ((set_measurable c q t).prodMk
        ((measurable_pi_apply u).comp (set_measurable c q t)))
  change MeasurableSet {σ : Times | ∀ e ∈ R.draws, e.Allows (c.set q t σ)}
  induction R.draws with
  | nil => simp
  | cons e es ih =>
    simpa only [List.forall_mem_cons, Set.ofPred_and] using (one e).inter ih

private theorem hit_measurable (R : ShortOrderedRoute) (z : ShortOrderedZ) :
    MeasurableSet {σ : Times | ShortOrderedChart.hit R z σ} := by
  have he : {σ : Times | ShortOrderedChart.hit R z σ} =
      ⋃ a ∈ R.freeSlots.toFinset, (fun σ : Times => σ a) ⁻¹' Icc z.2 z.1 := by
    ext σ
    simp only [ShortOrderedChart.hit, Set.mem_ofPred_eq, Set.mem_iUnion,
      List.mem_toFinset, Set.mem_preimage, exists_prop]
  rw [he]
  exact Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc.preimage (measurable_pi_apply a)

private theorem clip_bound (d : ShortOrderedData s n) (hH : 0 ≤ d.H) (z : ShortOrderedZ) :
    ∀ w, |d.G z w| ≤ 2 * d.H :=
  fun w => centeredPairClipAt_bound d.D hH z.2 (w (some 0, false)) (w (some 0, true))

private theorem phys_bound (d : ShortOrderedData s n) (hH : 0 ≤ d.H)
    (c : ShortOrderedChart 2) (R : ShortOrderedRoute) (z : ShortOrderedZ) (t : Level) (σ : Times) :
    |d.phys c R (Finset.range 2) id z.2 t σ| ≤ 8 * d.H := by
  have h := endpointProductMoment_bound d.D d.f.ht.1 id (B := 2) (C := 2*d.H)
    (by norm_num) (by positivity) (fun _ hx => hx) (d.G z) (clip_bound d hH z)
    (Finset.range 2) (R.tree.retimeClocks (c.set z.2 t σ))
  simpa [ShortOrderedData.phys, Real.norm_eq_abs, show 2 * d.H * (2:ℝ)^2 = 8 * d.H by ring] using h

private theorem phys_measurable (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (t : Level) :
    Measurable (d.phys c R (Finset.range 2) id z.2 t) := by
  have hm := times_eval _ (endpointProductMoment_measurable d.D d.f.ht.1 id measurable_id
    (fun _ : Unit => d.G z) (fun _ => measurable_const) (Finset.range 2)) R.tree
  exact hm.comp (set_measurable c z.2 t)

private theorem coeff_measurable (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) : Measurable (d.coeff c R z.2 z.1) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite _ _
  have hf := R.factor_measurable (CompactWeights.ofFree_left_measurable d.D.s d.ν)
    (CompactWeights.ofFree_right_measurable d.D.s d.ν)
  have hs := times_eval _ (fun t => ((scalar_admissible d.Q d.D.profile.val
    (Heat.Sites.pair (none,false) (none,true)) (fun w => (pair_abs _ _ w).le)
    (Finset.range 2)).meas t).comp measurable_snd) R.tree
  exact (hf.mul hs).comp (set_measurable c z.2 z.1)

private def maskedChange (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (t : Level) (σ : Times) :=
  if ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ then
    d.coeff c R z.2 z.1 σ * (d.phys c R (Finset.range 2) id z.2 t σ -
      d.phys c R (Finset.range 2) id z.2 z.1 σ)
  else 0

private theorem delta_eq_masked (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) :
    d.delta c R (Finset.range 2) Prod.fst z = maskedChange d c R z z.2 := by
  have hc : d.clipIns (Finset.range 2).card = id := by simp [ShortOrderedData.clipIns]
  unfold ShortOrderedData.delta maskedChange
  rw [hc]

private theorem masked_regular (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (t : Level) (k : ℕ) (hH : 0 ≤ d.H)
    (hk : ∀ σ, |d.coeff c R z.2 z.1 σ| ≤ k) :
    Measurable (maskedChange d c R z t) ∧ ∀ σ, ‖maskedChange d c R z t σ‖ ≤ k * (16 * d.H) := by
  refine ⟨?_, fun σ => ?_⟩
  · exact ((coeff_measurable d c R z).mul ((phys_measurable d c R z t).sub
      (phys_measurable d c R z z.1))).ite
      ((hit_measurable R z).compl.inter ((legal_measurable c R z.2 z.2).inter
        (legal_measurable c R z.2 z.1))) measurable_const
  · unfold maskedChange
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hk σ) ((abs_sub _ _).trans ?_) (abs_nonneg _) (Nat.cast_nonneg k)
      linarith only [phys_bound d hH c R z t σ, phys_bound d hH c R z z.1 σ]
    · simpa using mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hH)

mutual
  private theorem continuous_clock_map {X : Type} {a : Level → Times}
      (ha : ∀ u, Continuous fun t => a t u) (S : CompactShape X) (q : clocks S) :
      Continuous (fun t => mapClocks (a t) S q) := by
    cases S with
    | leaf => exact continuous_const
    | fork S => exact (ha q.1).prodMk (continuous_forest_clock_map ha S q.2)
  termination_by structural S

  private theorem continuous_forest_clock_map {X : Type} {a : Level → Times}
      (ha : ∀ u, Continuous fun t => a t u) (S : CompactForestShape X) (q : forestClocks S) :
      Continuous (fun t => mapForestClocks (a t) S q) := by
    cases S with
    | nil => exact continuous_const
    | cons U V => exact (continuous_clock_map ha U q.1).prodMk (continuous_forest_clock_map ha V q.2)
  termination_by structural S
end

private theorem phys_continuous (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) :
    Continuous (fun t => d.phys c R (Finset.range 2) id z.2 t σ) := by
  let S := (shapeOf R.tree).1
  let a (t : Level) := mapClocks (c.set z.2 t σ) S (shapeOf R.tree).2
  have ha : Continuous a := by
    apply continuous_clock_map
    intro u
    by_cases hu : u = c.p
    · subst u
      simp only [set_p]
      exact continuous_id
    · simp only [ShortOrderedChart.set, Function.update_of_ne hu]
      exact continuous_const
  let F := productEndpointFamily d.D id (d.G z) (Finset.range 2)
  have hm (w : Outcome (Configuration d.D.N) S) : Continuous (fun b => F S b w) := by
    have hE := continuous_vectorMeanOverlap (n := d.D.N) d.D.profile.val d.D.β (oldTime d.D) d.D.s (oldTimeBound d.D)
    unfold F productEndpointFamily
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i _
    simp only [id_eq, markedFluctuation, shareLeaf_realize]
    split
    · exact continuous_const
    · exact continuous_const.sub (hE.comp (continuous_sharedLevel _ _ S))
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := endpointValue_tendsto (trialCompleted d.D d.f.ht.1) d.D.s
    (μ := d.D.profile.val) tendsto_const_nhds monotone_id rfl continuous_id (fun _ : Level => F) F S
    ((clockTendsto_iff S a (a t)).mpr ha.continuousAt.tendsto)
    (fun w => (hm w).continuousAt.tendsto.comp ha.continuousAt.tendsto)
  simpa only [a, S, realize_mapClocks_retime, CompactShape.realize_shapeOf, F, ShortOrderedData.phys,
    endpointProductMoment, ContinuousAt] using h

private theorem masked_continuous (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) :
    Continuous (fun t => maskedChange d c R z t σ) := by
  unfold maskedChange
  split_ifs
  · exact continuous_const.mul ((phys_continuous d c R z σ).sub continuous_const)
  · exact continuous_const

private theorem masked_slots_continuous (d : ShortOrderedData s n) (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) (z : ShortOrderedZ) (k : ℕ) (hH : 0 ≤ d.H)
    (hk : ∀ σ, |d.coeff c R z.2 z.1 σ| ≤ k) (u v : Level) (σ : Times) :
    Continuous (fun t => integrateSlots d.ν (maskedChange d c R z t) [v,u] σ) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite _ _
  let B : ℝ := k * (16*d.H)
  have hB (t : Level) : Regular (maskedChange d c R z t) :=
    let h := masked_regular d c R z t k hH hk
    ⟨h.1, B, mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hH), h.2⟩
  simp only [integrateSlots]
  apply continuous_of_dominated (bound := fun _ => B * d.ν.real univ)
  · intro t
    exact (((hB t).integrateSlots d.ν [u]).meas.comp (measurable_update σ)).aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun y => norm_integral_le_of_norm_le_const
      (ae_of_all _ fun x => (masked_regular d c R z t k hH hk).2 _)
  · exact integrable_const _
  · refine ae_of_all _ fun y => continuous_of_dominated (bound := fun _ => B) ?_ ?_
      (integrable_const _) (ae_of_all _ fun x => masked_continuous d c R z _)
    · intro t
      exact ((hB t).meas.comp (measurable_update (Function.update σ v y))).aestronglyMeasurable
    · intro t
      exact ae_of_all _ fun x => (masked_regular d c R z t k hH hk).2 _

private theorem data_size (d : ShortOrderedData s n) : 2 ≤ d.D.N := by
  rw [d.f.size]
  have := d.f.hm
  omega

private theorem height_pos (d : ShortOrderedData s n) : 0 < d.H := by
  have hN : 0 < d.D.N := by have := data_size d; omega
  exact mul_pos (SKSharp.radius_pos hN) (Real.rpow_pos_of_pos (zero_lt_one.trans_le d.x.one) _)

private theorem price_pos (d : ShortOrderedData s n) {k : ℕ} (hk : 0 < k) : 0 < d.P k := by
  have hW : 0 < d.W k := mul_pos (Nat.cast_pos.mpr hk)
    (by linarith only [Real.log_nonneg d.x.one])
  have hN : 0 < d.D.N := by have := data_size d; omega
  have hM : 0 < d.x.M :=
    mul_pos (Nat.cast_pos.mpr hN) (mul_pos (sq_pos_of_pos d.D.positiveBeta) d.f.ht.1)
  exact div_pos (pow_pos hW _) hM

private theorem pivot_mem (c : ShortOrderedChart 2) : c.p ∈ (jointTree (![c.q],c.p)).forkNodes :=
  history_pivot

private theorem clip_side (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (f : e.Fork R) (z : ShortOrderedZ) (σ : Times) : SideTest d.D (f.S.retimeClocks σ) (d.G z) := by
  let U : Finset (JointName 1) := {(some 0,false),(some 0,true)}
  have hG : PriorTest (none,false) (none,true) U (d.G z) := by
    refine ⟨by simp [U], by simp [U], fun w w' hw => ?_⟩
    change centeredPairClipAt d.D d.H z.2 (w (some 0,false)) (w (some 0,true)) =
      centeredPairClipAt d.D d.H z.2 (w' (some 0,false)) (w' (some 0,true))
    rw [hw _ (by simp [U]), hw _ (by simp [U])]
  exact hG.side d.D (e.c.panel.exterior d.D f.frame hG σ)

private theorem tail_rank (d : ShortOrderedData s n) {k : ℕ} (h : d.Good k) :
    ∀ᵐ z ∂d.χ, d.x.v ≤ cdf d.D z.1 := by
  let B := closedBand d.D s.top d.x.A d.x.v
  let μ := fineMeasure d.x.O d.D d.x.v
  have hη : d.x.η ≤ μ.restrict B := by
    calc
      d.x.η ≤ d.x.η₀ := Measure.restrict_le_self
      _ ≤ coarseRetainedBand d.x.O d.D s.top d.x.A d.x.W d.x.i d.x.U := Measure.restrict_le_self
      _ ≤ baseBand d.x.O d.D s.top d.x.A d.x.i := Measure.restrict_le_self.trans Measure.restrict_le_self
      _ ≤ μ.restrict B := Measure.restrict_mono inter_subset_right le_rfl
  have hd : d.χ.map Prod.fst ≤ μ.restrict B := (h.geom.dom true).trans hη
  have hc : Measurable (fun q : Level => cdf d.D q) :=
    (Paper.parisiCDF_measurable d.D.profile.val).comp measurable_subtype_coe
  have hB : MeasurableSet B := (hc measurableSet_Icc).inter
    (measurableSet_le (measurable_subtype_coe.add_const _) measurable_const)
  have hz : ∀ᵐ q ∂μ.restrict B, q ∈ B := ae_restrict_mem hB
  exact (ae_of_ae_map measurable_fst.aemeasurable (ae_mono hd hz)).mono (fun _ hz => hz.1.1)

private theorem point_price (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (f : e.Fork R) {i j : ℕ} {r w : Fin f.m} (hi : BothInside f.T i j r w) (hr : r < w)
    (hNames : R.tree.labels = (active {i,j}).val)
    (σ : Times) (b : Level) (hb : σ e.c.p ≤ b) (B : Set Level) (hB : ∀ q, b ≤ q → q ∈ B)
    (G : JointTest 1 d.D.N) (hG : SideTest d.D (f.S.retimeClocks σ) G) (hG1 : ∀ x, |G x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    |integrateSlots d.ν (pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) G R i j e.c.p b)
        [internalTime (f.T w) j, internalTime (f.T r) i] σ| ≤
      192 * panelCap d.Q {i,j} R (f.T r) (f.T w) *
        payment 1 0 1 (∫ q in B, scoreRate d.D q ∂d.ν) ε := by
  let χ : Measure Level := Measure.dirac 0
  have hχ : χ.real univ ≤ 1 := by simp [χ, measureReal_def]
  have hc : Moving.Cost (Path.law d.D) χ (fun _ _ => 1) 1 0 := Moving.Cost.one hχ
  have hw : Weight (Path.law d.D) χ (fun _ _ => 1) 1 0 :=
    hc.toWeight (.of_forall fun _ => ⟨memLp_const _, .of_forall fun _ => zero_le_one,
      .of_forall fun _ => by norm_num⟩)
  have hm : VarianceClockMassTransport d.D := d.x.geometry.2.2.1
  have h := pairMovement_inner_price d.D (data_size d) d.f.hm d.f.ht d.f.hc hm
    (by decide : ((none,false) : JointName 1) ≠ (none,true)) f.frame (pivot_mem e.c) hNames hi hr
    (τ := σ) (γ := fun _ => σ) (g := fun _ => G) (t := fun _ => b) (B := B)
    hw hχ le_rfl hε (Or.inl ⟨b,rfl⟩)
    (.of_forall fun _ => ⟨fun _ _ => rfl, hb, hB, hG, stronglyMeasurable_const,
      fun _ _ _ => .of_forall fun ω => by
        simpa only [Real.norm_eq_abs] using rawPrefixRead_bound d.D (f.S.retimeClocks σ) G
          (fun a => (Real.norm_eq_abs _).trans_le (hG1 a)) ω⟩)
  have hp := h.bound (.of_forall fun _ => abs_nonneg _)
  simpa only [χ, integral_dirac] using hp

private theorem movement_scale {m : ℕ} {D : Trial} (ht : 0 < D.ρ) (Q : CompactRow m)
    (G : JointTest 1 D.N) (C : ℝ) (R : ShortOrderedRoute) (i j : ℕ) (p b : Level) (σ : Times) :
    pairMovement D ht Q (none,false) (none,true) (fun x => C * G x) R i j p b σ =
      C * pairMovement D ht Q (none,false) (none,true) G R i j p b σ := by
  have hM (V : CompactTree (Name (JointName 1))) :
      productMoment D ht (fun x => C * G x) {i,j} V = C * productMoment D ht G {i,j} V := by
    simp only [productMoment, mul_assoc, CompactTree.namedEval_const_mul]
  unfold pairMovement
  dsimp only
  split_ifs
  · rw [hM, hM]
    ring
  · simp

private def boxCap (β : ℝ) : ℝ :=
  let B := scalarMovingSlopeCap β 14 14 * 3
  4 * ((4:ℝ)^4 * (45:ℝ)^4) * cumulantRectangleCap (scalarArmRectangleCap B B) 2

private theorem draw_cap (a : Draw) (ha : a.degree ≤ 14) : 0 ≤ a.coefficientCap ∧ a.coefficientCap ≤ 45 := by
  cases a with
  | stay | birth => norm_num [Draw.coefficientCap]
  | join q j =>
    have hj : (j:ℝ) ≤ 14 := by exact_mod_cast ha
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    simp only [Draw.coefficientCap, max_le_iff]
    exact ⟨zero_le_one.trans (le_max_left _ _), by norm_num,
      by have := abs_le.mpr (show -(15:ℝ) ≤ 1 - j ∧ 1 - (j:ℝ) ≤ 15 from ⟨by linarith, by linarith⟩)
         linarith⟩

private theorem draw_prod_cap (L : List Draw) (h : ∀ a ∈ L, a.degree ≤ 14) :
    (L.map Draw.coefficientCap).prod ≤ (45:ℝ)^L.length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, ha'⟩ := draw_cap a (h a (List.mem_cons_self ..))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul ha' (ih fun _ hj => h _ (List.mem_cons_of_mem _ hj))
      (List.prod_nonneg (fun x hx => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        exact (draw_cap j (h j (List.mem_cons_of_mem _ hj))).1)) (by norm_num)

private theorem rectangle_cap_mono {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) (m : ℕ) :
    cumulantRectangleCap A m ≤ cumulantRectangleCap B m := by
  induction m with
  | zero => exact hAB
  | succ m ih =>
    simp only [cumulantRectangleCap]
    have h0 := cumulantRectangleCap_nonneg (zero_le_one.trans hA) m
    have hB := cumulantRectangleCap_nonneg (zero_le_one.trans (hA.trans hAB)) m
    gcongr

private theorem cap_bound (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) (f : e.Fork R) (i j : ℕ) (r w : Fin f.m)
    (hI : (Finset.range 2 : Labels) = {i,j}) :
    panelCap d.Q {i,j} R (f.T r) (f.T w) ≤ boxCap s.β := by
  have hsize : (jointTree (![e.c.q], e.c.p)).size = 6 := by
    unfold jointTree
    rw [comb_size]
    simp [jointPast]
  have hlen : e.c.slots.length = 4 := by
    have h := congrArg List.length e.order
    simpa [marks] using h
  obtain ⟨hRsize, hdraws, hdegree⟩ := route_size hR
  rw [hsize, hlen] at hRsize hdegree
  rw [hlen] at hdraws
  have hchild (t : Fin f.m) : (f.T t).size ≤ 14 := by
    have h := f.S.size_le_plug (.fork e.c.p (indexedForest f.T))
    rw [← f.frame.plug, CompactTree.size, size_indexedForest] at h
    have h' := Finset.single_le_sum (f := fun i => (f.T i).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  have hβ : d.Q.beta = s.β := d.x.time.2.1
  have hb2 : (Real.sqrt d.Q.scalarRate)^2 ≤ s.β^2 := by
    rw [Real.sq_sqrt d.Q.scalarRate_pos.le, ← hβ]
    exact Heat.Sites.scalarRate_le d.Q
  have hslope : scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) 14 14 ≤ scalarMovingSlopeCap s.β 14 14 := by
    unfold scalarMovingSlopeCap scalarTreeSlopeCap
    gcongr
  let u (t : Fin f.m) := scalarMovingSlopeCap (Real.sqrt d.Q.scalarRate) (f.T t).size (f.T t).size * 3
  let B := scalarMovingSlopeCap s.β 14 14 * 3
  have hu (t : Fin f.m) : u t ≤ B :=
    mul_le_mul_of_nonneg_right ((scalarMovingSlopeCap_mono _ (hchild t) (hchild t)).trans hslope) (by norm_num)
  have hu0 (t : Fin f.m) : 0 ≤ u t := mul_nonneg (scalarMovingSlopeCap_nonneg _ _ _) (by norm_num)
  have hB : 0 ≤ B := (hu0 r).trans (hu r)
  have ha : scalarArmRectangleCap (u r) (u w) ≤ scalarArmRectangleCap B B := by
    unfold scalarArmRectangleCap
    exact max_le_max le_rfl (max_le_max (hu r) (max_le_max (hu w) (mul_le_mul (hu r) (hu w) (hu0 w) hB)))
  have h₁ : 1 ≤ scalarArmRectangleCap (u r) (u w) := le_max_left _ _
  have hcard : ({i,j} : Labels).card = 2 := by rw [←hI, Finset.card_range]
  have hp := draw_prod_cap R.draws hdegree
  rw [hdraws] at hp
  unfold panelCap boxCap
  rw [hdraws, hcard]
  change 4 * ((4:ℝ)^4 * (R.draws.map Draw.coefficientCap).prod) *
    cumulantRectangleCap (scalarArmRectangleCap (u r) (u w)) 2 ≤ _
  refine mul_le_mul ?_ (rectangle_cap_mono h₁ ha 2) ?_ (by positivity)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num)
  · exact cumulantRectangleCap_nonneg (zero_le_one.trans h₁) _

private theorem pair_above (e : ShortOrderedFour) (R : ShortOrderedRoute) (f : e.Fork R)
    {i j : ℕ} {r w : Fin f.m} (hi : BothInside f.T i j r w)
    {u v : Level} (hu : internalTime (f.T r) i = u) (hv : internalTime (f.T w) j = v) (huv : u ≠ v)
    (z : ShortOrderedZ) (σ : Times) (x y : Level) (hR : R ∈ e.c.panels)
    (hum : u ∈ R.freeSlots) (hvm : v ∈ R.freeSlots)
    (ho : StrictAt 0 (R.tree.retimeClocks (e.c.set z.2 z.1 (pairTimes σ u v x y)))) :
    z.1 < x ∧ z.1 < y := by
  let τ := e.c.set z.2 z.1 (pairTimes σ u v x y)
  have he : R.tree.retimeClocks τ = (f.S.retimeClocks τ).plug
      (.fork z.1 (indexedForest fun a => (f.T a).retimeClocks τ)) := by
    simpa only [τ, set_move] using f.frame.single_move (pivot_mem e.c) τ z.1
  have hord := ho.2
  change (R.tree.retimeClocks τ).orderedForks at hord
  rw [he] at hord
  have hc (a : Fin f.m) : StrictAt z.1 ((f.T a).retimeClocks τ) := by
    have h := CompactForest.ordered_indexed_child z.1 _ (Cubic.plug_ordered _ _ hord) a
    exact ⟨h.1,h.2.1⟩
  have hU := strict_node τ z.1 (f.T r) (hc r) (hu ▸ frame_slot f.frame hi.left)
  have hV := strict_node τ z.1 (f.T w) (hc w) (hv ▸ frame_slot f.frame hi.right)
  dsimp only [τ] at hU hV
  rw [set_pair e.c (free_ne_stamps e.c hR hum) (free_ne_stamps e.c hR hvm), pairTimes.left huv] at hU
  rw [set_pair e.c (free_ne_stamps e.c hR hum) (free_ne_stamps e.c hR hvm), pairTimes.right] at hV
  exact ⟨hU,hV⟩

private def otherHit (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) (u v : Level) :=
  ∃ a ∈ R.freeSlots, a ≠ u ∧ a ≠ v ∧ σ a ∈ Icc z.2 z.1

private theorem phys_strict (d : ShortOrderedData s n) (c : ShortOrderedChart 2) (R : ShortOrderedRoute)
    (z : ShortOrderedZ) (t : Level) (σ : Times)
    (h : StrictAt 0 (R.tree.retimeClocks (c.set z.2 t σ))) :
    d.phys c R (Finset.range 2) id z.2 t σ =
      productMoment d.D d.f.ht.1 (d.G z) (Finset.range 2) (R.tree.retimeClocks (c.set z.2 t σ)) := by
  unfold ShortOrderedData.phys
  rw [endpointProductMoment_ordered d.D d.f.ht.1 id _ _ _ h.2]
  rfl

private theorem coefficient_strict (d : ShortOrderedData s n) (c : ShortOrderedChart 2) (R : ShortOrderedRoute)
    (z : ShortOrderedZ) (σ : Times) (h : c.legal R z.2 z.1 σ) :
    d.coeff c R z.2 z.1 σ = panelCoefficient d.D d.Q (none,false) (none,true) (Finset.range 2) R
      (c.set z.2 z.1 σ) := by
  unfold ShortOrderedData.coeff panelCoefficient
  dsimp only
  rw [Route.factor_eq, ite_eq_left (show R.allowed (c.set z.2 z.1 σ) from h)]

private theorem masked_at_pair (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) (f : e.Fork R) {i j : ℕ} {r w : Fin f.m}
    (hi : BothInside f.T i j r w) (hI : (Finset.range 2 : Labels) = {i,j})
    {u v : Level} (hu : internalTime (f.T r) i = u) (hv : internalTime (f.T w) j = v)
    (huv : u ≠ v) (hum : u ∈ R.freeSlots) (hvm : v ∈ R.freeSlots)
    (z : ShortOrderedZ) (hq : 0 < z.2) {t : Level} (ht : t ∈ Ioc z.2 z.1)
    (hLegal : ∀ b ∈ Icc z.2 z.1, ∀ σ, ¬ShortOrderedChart.hit R z σ →
      (e.c.legal R z.2 z.2 σ ↔ e.c.legal R z.2 b σ))
    (σ : Times) (hm : ¬ otherHit R z σ u v) (x y : Level) :
    maskedChange d e.c R z t (pairTimes σ u v x y) =
      -pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) (d.G z) R i j e.c.p z.1
        (pairTimes (e.c.set z.2 t σ) u v x y) := by
  let τ := pairTimes σ u v x y
  have hqp : z.2 < z.1 := ht.1.trans_le ht.2
  rw [← set_pair e.c (free_ne_stamps e.c hR hum) (free_ne_stamps e.c hR hvm)]
  change maskedChange d e.c R z t τ = -pairMovement d.D d.f.ht.1 d.Q (none,false)
    (none,true) (d.G z) R i j e.c.p z.1 (e.c.set z.2 t τ)
  unfold pairMovement
  dsimp only
  rw [set_move]
  by_cases hU : e.c.legal R z.2 z.1 τ
  · have ho := (free_order e.c hR hq hqp τ).mpr hU
    obtain ⟨hx,hy⟩ := pair_above e R f hi hu hv huv z σ x y hR hum hvm ho
    have hmiss : ¬ShortOrderedChart.hit R z τ := by
      rintro ⟨a,ha,haw⟩
      have hau : a ≠ u := by
        rintro rfl
        exact hx.not_ge ((pairTimes.left huv σ x y) ▸ haw.2)
      have hav : a ≠ v := by
        rintro rfl
        exact hy.not_ge ((pairTimes.right σ x y) ▸ haw.2)
      exact hm ⟨a,ha,hau,hav,(pairTimes.fixed hau hav σ x y) ▸ haw⟩
    have h0 := (hLegal z.1 ⟨hqp.le,le_rfl⟩ τ hmiss).mpr hU
    have hL := (hLegal t (Ioc_subset_Icc_self ht) τ hmiss).mp h0
    have hl := (free_order e.c hR hq ht.1 τ).mpr hL
    rw [ite_eq_left ⟨hl,ho⟩, maskedChange, ite_eq_left ⟨hmiss,h0,hU⟩,
      coefficient_strict d e.c R z τ hU, phys_strict d e.c R z t τ hl,
      phys_strict d e.c R z z.1 τ ho, hI]
    ring
  · have h0 : ¬ (¬ShortOrderedChart.hit R z τ ∧ e.c.legal R z.2 z.2 τ ∧ e.c.legal R z.2 z.1 τ) :=
      fun h => hU h.2.2
    rw [maskedChange, ite_eq_right h0, ite_eq_right (fun h => hU ((free_order e.c hR hq hqp τ).mp h.2)), neg_zero]

private theorem masked_strict_integral (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) (f : e.Fork R) {i j : ℕ} {r w : Fin f.m}
    (hi : BothInside f.T i j r w) (hI : (Finset.range 2 : Labels) = {i,j})
    {u v : Level} (hu : internalTime (f.T r) i = u) (hv : internalTime (f.T w) j = v)
    (huv : u ≠ v) (hum : u ∈ R.freeSlots) (hvm : v ∈ R.freeSlots)
    (z : ShortOrderedZ) (hq : 0 < z.2) {t : Level} (ht : t ∈ Ioc z.2 z.1)
    (hLegal : ∀ b ∈ Icc z.2 z.1, ∀ σ, ¬ShortOrderedChart.hit R z σ →
      (e.c.legal R z.2 z.2 σ ↔ e.c.legal R z.2 b σ)) (σ : Times) :
    integrateSlots d.ν (maskedChange d e.c R z t) [v,u] σ =
      if otherHit R z σ u v then 0 else
        -integrateSlots d.ν (pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) (d.G z) R i j e.c.p z.1)
          [v,u] (e.c.set z.2 t σ) := by
  by_cases hm : otherHit R z σ u v
  · rw [ite_eq_left hm]
    obtain ⟨a,ha,hau,hav,haw⟩ := hm
    simp only [integrateSlots]
    refine integral_eq_zero_of_ae (.of_forall fun y => integral_eq_zero_of_ae (.of_forall fun x => ?_))
    dsimp only
    rw [Function.update_comm huv.symm y x σ]
    change maskedChange d e.c R z t (pairTimes σ u v x y) = 0
    have hhit : ShortOrderedChart.hit R z (pairTimes σ u v x y) :=
      ⟨a,ha, (pairTimes.fixed hau hav σ x y).symm ▸ haw⟩
    rw [maskedChange, ite_eq_right (fun h => h.1 hhit)]
  · rw [ite_eq_right hm]
    simp only [integrateSlots, ← integral_neg]
    refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
    dsimp only
    rw [Function.update_comm huv.symm y x σ, Function.update_comm huv.symm y x (e.c.set z.2 t σ)]
    exact masked_at_pair d e R hR f hi hI hu hv huv hum hvm z hq ht hLegal σ hm x y

private theorem strict_movement_bound (d : ShortOrderedData s n) (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (hR : R ∈ e.c.panels) (f : e.Fork R) {i j : ℕ} {r w : Fin f.m}
    (hi : BothInside f.T i j r w) (hr : r < w) (hI : (Finset.range 2 : Labels) = {i,j})
    {k : ℕ} (hk : 0 < k) (hK : 2 * 192 * 201 * boxCap s.β ≤ (k:ℝ)^3) (hGood : d.Good k)
    (z : ShortOrderedZ) (hz : d.x.v ≤ cdf d.D z.1) (σ : Times) (t : Level) (ht : t ≤ z.1) :
    |integrateSlots d.ν (pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) (d.G z) R i j e.c.p z.1)
        [internalTime (f.T w) j, internalTime (f.T r) i] (e.c.set z.2 t σ)| ≤ (k:ℝ)^3 * d.H * d.P k := by
  let τ := e.c.set z.2 t σ
  let B : Set Level := {q | d.x.v ≤ cdf d.D q}
  let C := 2 * d.H
  have hC : 0 < C := mul_pos (by norm_num) (height_pos d)
  let G : JointTest 1 d.D.N := fun x => C⁻¹ * d.G z x
  have hG : SideTest d.D (f.S.retimeClocks τ) G :=
    fun a b hab => congrArg (C⁻¹ * ·) (clip_side d e R f z τ a b hab)
  have hG1 (a) : |G a| ≤ 1 := by
    simp only [G, abs_mul, abs_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (mul_le_mul_of_nonneg_left (clip_bound d (height_pos d).le z a)
      (inv_nonneg.mpr hC.le)).trans_eq (inv_mul_cancel₀ hC.ne')
  have he : (fun a => C * G a) = d.G z := by
    funext a
    simp only [G, ← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have hNames : R.tree.labels = (active {i,j}).val := by
    rw [← hI]
    exact e.c.panel.route_labels hR
  have hp := point_price d e R f hi hr hNames τ z.1 ((set_p e.c z.2 t σ).trans_le ht) B
    (fun q hq => hz.trans (Paper.parisiCDF_monotone d.D.profile.val hq)) G hG hG1 (price_pos d hk)
  have hp' : payment 1 0 1 (∫ q in B, scoreRate d.D q ∂d.ν) (d.P k) ≤ 201 * d.P k := by
    unfold payment
    linarith only [hGood.tail.later.2]
  let slots := [internalTime (f.T w) j, internalTime (f.T r) i]
  have hsc : integrateSlots d.ν (pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) (d.G z)
      R i j e.c.p z.1) slots τ = C * integrateSlots d.ν
        (pairMovement d.D d.f.ht.1 d.Q (none,false) (none,true) G R i j e.c.p z.1) slots τ := by
    have hh (b : Times) := movement_scale (D := d.D) d.f.ht.1 d.Q G C R i j e.c.p z.1 b
    simp only [he] at hh
    rw [funext hh]
    exact integrateSlots_factor d.ν slots (fun _ => C) _ (fun _ _ _ _ => rfl) τ
  change |integrateSlots _ _ slots τ| ≤ _
  rw [hsc, abs_mul, abs_of_nonneg hC.le]
  refine (mul_le_mul_of_nonneg_left hp hC.le).trans ?_
  have hcap := cap_bound d e R hR f i j r w hI
  have hcap0 := panelCap_nonneg d.Q {i,j} R (f.T r) (f.T w)
  calc
    C * (192 * panelCap d.Q {i,j} R (f.T r) (f.T w) *
        payment 1 0 1 (∫ q in B, scoreRate d.D q ∂d.ν) (d.P k)) ≤
      C * (192 * boxCap s.β * (201 * d.P k)) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact (mul_le_mul_of_nonneg_left hp' (mul_nonneg (by norm_num) hcap0)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num))
            (mul_nonneg (by norm_num) (price_pos d hk).le))
    _ = (2 * 192 * 201 * boxCap s.β) * d.H * d.P k := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (height_pos d).le)
      (price_pos d hk).le

private theorem fixed_route_box (d : ShortOrderedData s n) {k : ℕ} (hk : 0 < k)
    (hK : 2 * 192 * 201 * boxCap s.β ≤ (k:ℝ)^3) (hGood : d.Good k) (hScalar : d.Scalar k)
    (e : ShortOrderedFour) (R : ShortOrderedRoute) (hR : R ∈ e.c.panels) (f : e.Fork R)
    {i j : ℕ} {r w : Fin f.m} (hi : BothInside f.T i j r w) (hr : r < w)
    (hI : (Finset.range 2 : Labels) = {i,j}) :
    ∃ u ∈ R.freeSlots, ∃ v ∈ R.freeSlots, u ≠ v ∧
      ∀ᵐ z ∂d.χ, ∀ σ, Regular (d.delta e.c R (Finset.range 2) Prod.fst z) ∧
        |integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) [u,v] σ| ≤
          (k:ℝ)^3*d.H*d.P k := by
  let u := internalTime (f.T r) i
  let v := internalTime (f.T w) j
  have hu : u ∈ (f.T r).forkNodes := frame_slot f.frame hi.left
  have hv : v ∈ (f.T w).forkNodes := frame_slot f.frame hi.right
  have hum : u ∈ R.freeSlots := f.frame.slot hR hu
  have hvm : v ∈ R.freeSlots := f.frame.slot hR hv
  obtain ⟨L,M,N,he,hs⟩ := f.frame.separate hr hu hv
  have huv : u ≠ v := fun h => hs.tv (h ▸ hu)
  refine ⟨v,hvm,u,hum,huv.symm,?_⟩
  have hq : ∀ᵐ z ∂d.χ, 0 < z.2 := by
    have hc := hGood.geom.carrier.mono fun _ h => h.1.1.1
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_mono (hGood.geom.dom false) hc)
  have hlt : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun _ h => h.1)
  filter_upwards [hScalar e.c (by simp) R hR, hq, hlt, tail_rank d hGood] with z hS hq hlt hz
  have hCoeff (σ) := (hS z.1 ⟨hlt.le,le_rfl⟩ σ).1
  have hLegal (b) (hb : b ∈ Icc z.2 z.1) (σ) (hn : ¬ShortOrderedChart.hit R z σ) :=
    ((hS b hb σ).2 hn).1
  have hH := (height_pos d).le
  intro σ
  rw [delta_eq_masked]
  have hReg := masked_regular d e.c R z z.2 k hH hCoeff
  refine ⟨⟨hReg.1,_,mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hH),hReg.2⟩,?_⟩

  have hc := (masked_slots_continuous d e.c R z k hH hCoeff u v σ).abs.continuousAt (x := z.2)
  let _ : (𝓝[Ioc z.2 z.1] z.2).NeBot := left_nhdsWithin_Ioc_neBot hlt
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioc z.2 z.1)))
  filter_upwards [self_mem_nhdsWithin (s := Ioc z.2 z.1) (a := z.2)] with t ht
  rw [masked_strict_integral d e R hR f hi hI rfl rfl huv hum hvm z hq ht hLegal σ]
  split_ifs
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hH) (price_pos d hk).le
  · rw [abs_neg]
    exact strict_movement_bound d e R hR f hi hr hI hk hK hGood z hz σ t ht.2

public theorem ShortOrderedBox : SKSharp.ShortOrderedBoxStatement := by
  intro s
  obtain ⟨K,hK⟩ := exists_nat_ge (2 * 192 * 201 * boxCap s.β)
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop (0:ℕ)] with k hKk hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (k:ℝ) ≤ (k:ℝ)^3 := by
    calc
      (k:ℝ) ≤ (k:ℝ) * (k:ℝ)^2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hk1)
      _ = _ := by ring
  have hK' := (hK.trans (Nat.cast_le.mpr hKk)).trans hk3
  filter_upwards with n d _ hGood hScalar e R hOrd f hBoth
  obtain ⟨r,w,hBoth⟩ := hBoth
  rcases lt_or_gt_of_ne hBoth.diff with hr | hr
  · exact fixed_route_box d hk hK' hGood hScalar e R hOrd.1 f hBoth hr e.pool
  · exact fixed_route_box d hk hK' hGood hScalar e R hOrd.1 f hBoth.swap hr
      (e.pool.trans (Finset.pair_comm _ _))

end
end SKSharp.Short.Proofs
