module
public import SX.Short.Statements.OrderedSlope
import HeatCubicTrialFamily
import KScalarSpineFubini
import ShortMixedRightRow
import PlacementSlotsOrder

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity Thermal

noncomputable section

variable {s : ShortScope} {n : ℕ}

private theorem past_one (q : Level) :
    jointPast (![q] : Fin 1 → Level) = [(q, .inl (some 0, false), .inl (some 0, true))] := by
  simp [jointPast, List.ofFn_succ]

private theorem joint_forks (q t u : Level) :
    u ∈ (jointTree (![q], t)).forkNodes ↔ u = q ∨ u = t := by
  simp [jointTree, comb_forks, past_one]

private theorem joint_retime (q t : Level) (σ : Times) :
    (jointTree (![q], t)).retimeClocks σ = jointTree (![σ q], σ t) := by
  simp only [jointTree, past_one, comb_cons, comb_empty, scalarPairTree, CompactTree.twig,
    CompactTree.retimeClocks, CompactForest.retimeClocks]

private theorem joint_ordered {q t : Level} (hq : 0 < q) (hqt : q < t) :
    (jointTree (![q], t)).orderedForks := by
  suffices StrictAt 0 (jointTree (![q], t)) from this.2
  rw [jointTree, comb_order, past_one]
  simp [hq, hqt, hq.trans hqt]

private theorem free_slots_avoid (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) :
    0 ∉ R.freeSlots ∧ 1 ∉ R.freeSlots ∧ c.q ∉ R.freeSlots ∧ c.p ∉ R.freeSlots := by
  have hs : ∀ u ∈ R.freeSlots, u ≠ 0 ∧ u ∉ (jointTree (![c.q], c.p)).forkNodes := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hu)
    exact c.panel.fresh.2 z hz
  exact ⟨fun h => (hs 0 h).1 rfl, c.panel.route_top hR,
    fun h => (hs c.q h).2 ((joint_forks c.q c.p c.q).2 (Or.inl rfl)),
    fun h => (hs c.p h).2 ((joint_forks c.q c.p c.p).2 (Or.inr rfl))⟩

private theorem integrate_set (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (ν : Measure Level) (q t : Level) (F : Times → ℝ) :
    integrateSlots ν F R.freeSlots (Function.update (Function.update id c.q q) c.p t) =
      integrateSlots ν (fun σ => F (c.set q t σ)) R.freeSlots id := by
  obtain ⟨h0, h1, hq, hp⟩ := free_slots_avoid c hR
  have hId : Function.update (Function.update (id : Times) 0 0) 1 1 = id := by
    rw [show Function.update (id : Times) 0 0 = id from Function.update_eq_self _ _]
    exact Function.update_eq_self _ _
  rw [integrateSlots_updateOutside ν F _ _ _ _ hp,
    integrateSlots_updateOutside ν _ _ _ _ _ hq]
  conv_lhs => rw [← hId]
  rw [integrateSlots_updateOutside ν _ _ _ _ _ h1,
    integrateSlots_updateOutside ν _ _ _ _ _ h0]
  rfl

private def rowTest (d : ShortOrderedData s n) (i : ℕ) (q : Level)
    (U : CompactTree (Name (JointName 1))) : ℝ :=
  scalarFactor d.Q d.D.profile.val (Heat.Sites.pair (none, false) (none, true))
      (Finset.range 2) U *
    endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H q) {i} U

private theorem row_test_continuous (d : ShortOrderedData s n) (i : ℕ) (q : Level)
    (S : CompactShape (Name (JointName 1))) :
    Continuous (fun σ : clocks S => rowTest d i q (S.realize σ)) := by
  let _ := clockSecondCountable S
  apply Continuous.mul
  · refine continuous_iff_continuousAt.mpr fun σ => ?_
    unfold scalarFactor
    apply cumulant_tendsto
    intro b I _
    let L : (JointName 1 → Bool) → ℝ := Heat.Sites.pair (none, false) (none, true)
    exact endpointValue_tendsto d.Q.scalarModel d.Q.floor tendsto_const_nhds
      d.Q.levelClock_mono d.Q.levelClock_zero d.Q.levelClock_continuous
      (fun _ => scalarObservable L b I) (scalarObservable L b I) S
      ((clockTendsto_iff S _ _).mpr tendsto_id) (fun _ => tendsto_const_nhds)
  · refine continuous_iff_continuousAt.mpr fun σ => ?_
    let G := shortTieClip d.D d.H q
    have he : productEndpointFamily d.D id G {i} = jointPhysicalTest d.D G {i} := by
      funext T τ z
      rw [jointPhysicalTest_realize]
      rfl
    change ContinuousAt (fun τ => endpointValue (trialCompleted d.D d.f.ht.1)
      d.D.profile.val d.D.s id (productEndpointFamily d.D id G {i}) (S.realize τ)) σ
    rw [he]
    exact endpointValue_tendsto (trialCompleted d.D d.f.ht.1) d.D.s
      tendsto_const_nhds monotone_id rfl continuous_id
      (fun _ => jointPhysicalTest d.D G {i}) (jointPhysicalTest d.D G {i}) S
      ((clockTendsto_iff S _ _).mpr tendsto_id)
      (fun z => (jointPhysicalTest_continuous d.D G {i} S z).continuousAt.tendsto)

private theorem row_test_bounded (d : ShortOrderedData s n) (i : ℕ) (q : Level) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, ‖rowTest d i q U‖ ≤ C := by
  let G := shortTieClip d.D d.H q
  obtain ⟨B, hB⟩ := (Set.finite_range (fun w => |G w|)).bddAbove
  have hG (w : JointName 1 → Configuration d.D.N) : |G w| ≤ max B 0 :=
    (hB (Set.mem_range_self w)).trans (le_max_left _ _)
  refine ⟨cumulantBound (Finset.range 2) * (max B 0 * 2), by positivity, fun U => ?_⟩
  unfold rowTest
  rw [norm_mul, Real.norm_eq_abs (scalarFactor _ _ _ _ _)]
  apply mul_le_mul (abs_scalarFactor _ _ _ (fun w => (pair_abs _ _ w).le) _ _)
    _ (norm_nonneg _) (by positivity)
  simpa only [Finset.card_singleton, pow_one] using endpointProductMoment_bound
    d.D d.f.ht.1 id (B := 2) (C := max B 0) (by norm_num) (le_max_right _ _)
    (fun _ hx => hx) G hG {i} U

private theorem endpoint_div (d : ShortOrderedData s n) (G : JointTest 1 d.D.N) (i : ℕ)
    (U : CompactTree (Name (JointName 1))) :
    endpointProductMoment d.D d.f.ht.1 id (fun w => G w / d.H) {i} U =
      endpointProductMoment d.D d.f.ht.1 id G {i} U / d.H := by
  unfold endpointProductMoment endpointValue
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with w
  unfold productEndpointFamily
  ring

private theorem row_test_zero (d : ShortOrderedData s n) (i : ℕ) (q : Level)
    {U : CompactTree (Name (JointName 1))} (h : U.shareLeaf (mark i false) (mark i true)) :
    rowTest d i q U = 0 := by
  simp [rowTest, endpointProductMoment, endpointValue, productEndpointFamily,
    realize_shapeOf, markedFluctuation, h]

private def stampedRow (d : ShortOrderedData s n) (e : ShortOrderedFour) (q t : Level) : ℝ :=
  d.Q.alpha / 2 * (d.Q.scalarRate / 2) *
    stampedRun d.weights 0 e.c.slots (jointTree (![e.c.q], e.c.p))
      (Function.update (Function.update id e.c.q q) e.c.p t) e.c.p
      (mixedSplitGates e.i e.j) (rowTest d e.i q)

private theorem stamped_continuous (d : ShortOrderedData s n) (e : ShortOrderedFour)
    (hν : ∀ p, d.ν {p} = 0) (q : Level) : Continuous (stampedRow d e q) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite _ _
  obtain ⟨C, hC, hB⟩ := row_test_bounded d e.i q
  have h := continuous_stampedRun_update d.D.s d.ν hν 0 e.c.slots
    (jointTree (![e.c.q], e.c.p)) e.c.panel.fresh (Function.update id e.c.q q) e.c.p
    ((joint_forks e.c.q e.c.p e.c.p).2 (Or.inr rfl)) (mixedSplitGates e.i e.j)
    (rowTest d e.i q) (row_test_continuous d e.i q) C hC hB
  exact h.const_mul _

private theorem route_gate (e : ShortOrderedFour) (R : ShortOrderedRoute)
    (hi : ¬ R.tree.shareLeaf (mark e.i false) (mark e.i true)) :
    clockGateProduct (hardClockGate e.c.p) (mixedSplitGates e.i e.j) R.tree =
      if e.onSlope R then 1 else 0 := by
  have ha : e.c.active R {e.i} ↔ R.tree.sharedLevel (mark e.i false) (mark e.i true) ≠ e.c.p := by
    simp [ShortOrderedChart.active, OffPair, hi]
  rw [ShortOrderedFour.onSlope, ha]
  by_cases hi' : R.tree.sharedLevel (mark e.i false) (mark e.i true) = e.c.p <;>
    by_cases hj : R.tree.shareLeaf (mark e.j false) (mark e.j true) <;>
    by_cases hj' : R.tree.sharedLevel (mark e.j false) (mark e.j true) = e.c.p <;>
    norm_num [clockGateProduct, mixedSplitGates, clockGateFactor, hardClockGate, hi, hi', hj, hj']

private theorem stamped_eq_panels (d : ShortOrderedData s n) (e : ShortOrderedFour)
    (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :
    stampedRow d e z.2 (p z) = d.stamped e p z := by
  unfold stampedRow ShortOrderedData.stamped stampedRun
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  rw [integrate_set e.c hR]
  have hPanel : integrateSlots d.weights.free
      (fun σ => R.panel d.weights (rowTest d e.i z.2) (e.c.set z.2 (p z) σ)) R.freeSlots id =
      d.panel e.c R {e.i} p z := by
    unfold ShortOrderedData.panel
    congr 1
    funext σ
    simp only [Route.panel, ShortOrderedData.coeff, ShortOrderedData.phys, rowTest, mul_assoc]
  rw [hPanel]
  by_cases hs : R.tree.shareLeaf (mark e.i false) (mark e.i true)

  · have hOff : ¬ e.onSlope R := by
      intro h
      exact (h.1 e.i (Finset.mem_singleton_self _)).1 hs
    have hzero : d.panel e.c R {e.i} p z = 0 := by
      rw [← hPanel, ← integrateSlots_zero d.weights.free R.freeSlots id]
      congr 1
      funext σ
      let τ := e.c.set z.2 (p z) σ
      have hs' : (R.tree.retimeClocks τ).shareLeaf (mark e.i false) (mark e.i true) := by
        rwa [CompactTree.retime_shareLeaf]
      change R.factor d.weights τ * rowTest d e.i z.2 (R.tree.retimeClocks τ) = 0
      rw [row_test_zero d e.i z.2 hs', mul_zero]
    simp [hOff, hzero]
  · rw [route_gate e R hs]
    split <;> simp

private theorem run_eq_stamped_row (d : ShortOrderedData s n) (e : ShortOrderedFour)
    (hν : ∀ p, d.ν {p} = 0) {q t : Level} (hqt : q < t) (ht : t < 1) :
    (jointTree (![q], t)).run d.weights 0 (marks e.i ++ marks e.j) (fun U =>
      clockGateProduct (hardClockGate t) (mixedSplitGates e.i e.j) U * rowTest d e.i q U) =
      stampedRun d.weights 0 e.c.slots (jointTree (![e.c.q], e.c.p))
        (Function.update (Function.update id e.c.q q) e.c.p t) e.c.p
        (mixedSplitGates e.i e.j) (rowTest d e.i q) := by
  let _ : IsFiniteMeasure d.ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure d.weights.free := inferInstanceAs (IsFiniteMeasure d.ν)
  let σ : Times := Function.update (Function.update id e.c.q q) e.c.p t
  have h₀ : σ 0 = 0 := by
    simp [σ, Function.update_of_ne e.c.hq.ne, Function.update_of_ne (e.c.hq.trans e.c.hp).ne]
  have h₁ : σ 1 = 1 := by
    simp [σ, Function.update_of_ne e.c.ht.ne', Function.update_of_ne (e.c.hp.trans e.c.ht).ne']
  have hq : σ e.c.q = q := by simp [σ, Function.update_of_ne e.c.hp.ne]
  have hp : σ e.c.p = t := Function.update_self _ _ _
  have htop : 1 ∉ e.c.slots.map Prod.snd := by
    intro h
    obtain ⟨z, hz, hz₁⟩ := List.mem_map.mp h
    exact e.c.panel.slots_top z hz hz₁
  have hUnique (u : Level) (hu : u ∈ insert 1 (jointTree (![e.c.q], e.c.p)).forkNodes)
      (hne : u ≠ e.c.p) : σ u ≠ σ e.c.p := by
    rw [hp]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rw [h₁]
      exact ht.ne'
    · rcases (joint_forks _ _ _).1 hu with rfl | he
      · rw [hq]
        exact hqt.ne
      · exact (hne he).elim
  obtain ⟨C, hC, hB⟩ := row_test_bounded d e.i q
  have hMeas : TreeTestMeasurable (fun _ : Unit => rowTest d e.i q) := fun S => by
    let _ := clockBorel S
    exact (row_test_continuous d e.i q S).measurable.comp measurable_snd
  have hW := ofFree_continuous d.D.s hν
  have he := run_eq_stamped d.weights hν (CompactWeights.ofFree_bounded d.D.s d.ν)
    hW.1.measurable hW.2.measurable 0 e.c.slots (jointTree (![e.c.q], e.c.p))
    e.c.panel.fresh σ h₁ e.c.p ((joint_forks _ _ _).2 (Or.inr rfl)) htop hUnique
    (mixedSplitGates e.i e.j) (rowTest d e.i q) hMeas C hC hB
  rw [joint_retime, hq, hp, h₀, e.order] at he
  exact he

private theorem rescaled_second (d : ShortOrderedData s n) (e : ShortOrderedFour)
    {q t : Level} (hq : 0 < q) (hqt : q < t) (hH : d.H ≠ 0) :
    d.H * jointSecond d.D d.f.ht.1 d.Q (fun w => shortTieClip d.D d.H q w / d.H)
        (none, false) (none, true) (jointPast ![q]) e.i e.j t =
      d.Q.alpha / 2 * (d.Q.scalarRate / 2) *
        (jointTree (![q], t)).run d.weights 0 (marks e.i ++ marks e.j) (fun U =>
          clockGateProduct (hardClockGate t) (mixedSplitGates e.i e.j) U * rowTest d e.i q U) := by
  let T := jointTree (![q], t)
  let G := shortTieClip d.D d.H q
  let gate := clockGateProduct (hardClockGate t) (mixedSplitGates (O := JointName 1) e.i e.j)
  let f (U : CompactTree (Name (JointName 1))) := gate U * rowTest d e.i q U
  have hRun : T.run d.weights 0 (marks e.i ++ marks e.j) (fun U => gate U *
      (observedCharge d.D d.f.ht.1 (fun w => G w / d.H) e.i U *
        scalarFactor d.Q d.D.profile.val (Heat.Sites.pair (none, false) (none, true)) {e.i, e.j} U)) =
      T.run d.weights 0 (marks e.i ++ marks e.j) (fun U => d.H⁻¹ * f U) := by
    apply T.run_congr_ordered d.weights 0 (marks e.i ++ marks e.j) (joint_ordered hq hqt)
    intro U hU
    have hm := endpointProductMoment_ordered d.D d.f.ht.1 id (fun w => G w / d.H) {e.i} U hU
    have he : endpointProductMoment d.D d.f.ht.1 id (fun w => G w / d.H) {e.i} U =
        observedCharge d.D d.f.ht.1 (fun w => G w / d.H) e.i U := by
      rw [← productMoment_one_eq_observedCharge]
      simpa only [productMoment, id_eq] using hm
    rw [← he, endpoint_div]
    unfold f rowTest
    rw [e.pool]
    ring
  change d.H * (d.Q.alpha / 2 * (d.Q.scalarRate / 2 * T.run d.weights 0 (marks e.i ++ marks e.j)
    (fun U => gate U * (observedCharge d.D d.f.ht.1 (fun w => G w / d.H) e.i U *
      scalarFactor d.Q d.D.profile.val (Heat.Sites.pair (none, false) (none, true)) {e.i, e.j} U)))) =
      d.Q.alpha / 2 * (d.Q.scalarRate / 2) * T.run d.weights 0 (marks e.i ++ marks e.j) f
  rw [hRun, CompactTree.run_mulConst]
  calc
    _ = d.Q.alpha / 2 * (d.Q.scalarRate / 2) *
        ((d.H * d.H⁻¹) * T.run d.weights 0 (marks e.i ++ marks e.j) f) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hH, one_mul]

private theorem cont_mem (D : Trial) {q t : Level} (rel : Level → Level → Prop)
    (hq : q ∈ Ioo (0 : Level) 1 ∩ freeSupport D) (hqt : q ≤ t) (ht : t < 1) :
    (![q], t) ∈ jointContinuation D 0 rel := by
  simpa [jointContinuation, List.ofFn_succ] using And.intro hq (And.intro hqt ht)

private def slopeAt (d : ShortOrderedData s n) (q t : Level) : ℝ :=
  d.H * d.f.T.slope 1 ((![q], t), fun w => shortTieClip d.D d.H q w / d.H)

private theorem strict_slope (d : ShortOrderedData s n) (e : ShortOrderedFour)
    (hν : ∀ p, d.ν {p} = 0) (hH : d.H ≠ 0) {q t : Level}
    (hq : q ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D) (hqt : q < t) (ht : t < 1) :
    slopeAt d q t = stampedRow d e q t := by
  let G : JointTest 1 d.D.N := fun w => shortTieClip d.D d.H q w / d.H
  have hG : shortTieIgnores d.D G := by
    intro w w' h
    have hl := h (some 0, false) (by simp) (by simp)
    have hr := h (some 0, true) (by simp) (by simp)
    simp only [G, shortTieClip, hl, hr]
  have h := ((d.f.ready 0).2.2.2.2.2.2.1
    (![q], t) (cont_mem d.D (· < ·) hq hqt.le ht) hqt G hG e.i e.j e.neq).2
  unfold slopeAt
  change d.H * d.f.T.slope 1 ((![q], t), G) = _
  rw [h, rescaled_second d e hq.1.1 hqt hH, run_eq_stamped_row d e hν hqt ht]
  rfl

private theorem slope_eq_stamped_row (d : ShortOrderedData s n) (e : ShortOrderedFour)
    (hν : ∀ p, d.ν {p} = 0) (hH : d.H ≠ 0) {q t : Level}
    (hq : q ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D) (hqt : q ≤ t) (ht : t < 1) :
    slopeAt d q t = stampedRow d e q t := by
  rcases hqt.lt_or_eq with hlt | rfl
  · exact strict_slope d e hν hH hq hlt ht
  let G : JointTest 1 d.D.N := fun w => shortTieClip d.D d.H q w / d.H
  let f (v : Level) : JointTimes 1 × JointTest 1 d.D.N := ((![q], v), G)
  let S := jointContinuation d.D 0 (· ≤ ·) ×ˢ (univ : Set (JointTest 1 d.D.N))
  have hf : Continuous f := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hZ : ContinuousOn (d.f.T.slope 1) S := (d.f.ready 0).2.2.2.2.1
  have hS : ∀ᶠ v : Level in 𝓝[>] q, q < v ∧ v < 1 := by
    have hAbove : ∀ᶠ v : Level in 𝓝[>] q, q < v := self_mem_nhdsWithin
    have hBelow : ∀ᶠ v : Level in 𝓝[>] q, v < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
    exact hAbove.and hBelow
  have hfLim : Tendsto f (𝓝[>] q) (𝓝[S] f q) :=
    tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      hS.mono fun v hv => ⟨cont_mem d.D (· ≤ ·) hq hv.1.le hv.2, mem_univ _⟩⟩
  have hSlope : Tendsto (slopeAt d q) (𝓝[>] q) (𝓝 (slopeAt d q q)) :=
    ((hZ (f q) ⟨cont_mem d.D (· ≤ ·) hq le_rfl ht, mem_univ _⟩).tendsto.comp hfLim).const_mul _
  have hStamp : Tendsto (stampedRow d e q) (𝓝[>] q) (𝓝 (stampedRow d e q q)) :=
    (stamped_continuous d e hν q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hAgree : ∀ᶠ v in 𝓝[>] q, stampedRow d e q v = slopeAt d q v :=
    hS.mono fun v hv => (strict_slope d e hν hH hq hv.1 hv.2).symm
  let _ : (𝓝[>] q).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht⟩
  exact tendsto_nhds_unique hSlope (hStamp.congr' hAgree)

public theorem ShortOrderedSlopeRows : SKSharp.ShortOrderedSlopeRowsStatement := by
  intro hNorm _ s n d k hGood e p hp
  have hν : ∀ q, d.ν {q} = 0 :=
    (hNorm.1 d.D d.f.m d.f.hm d.f.size d.f.ht d.f.hc d.x.geometry.2.2.1).2.2.1
  have hH : d.H ≠ 0 :=
    (mul_pos (radius_pos d.D.positiveSize) (Real.rpow_pos_of_pos (zero_lt_one.trans_le d.x.one) _)).ne'
  have hEnd (b : Bool) : ∀ᵐ z ∂d.χ, shortOrderedEnd b z ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D := by
    have hm : Measurable (shortOrderedEnd b) := by
      cases b
      · exact measurable_snd
      · exact measurable_fst
    exact ae_of_ae_map hm.aemeasurable (ae_mono (hGood.geom.dom b)
      (hGood.geom.carrier.mono fun _ hq => hq.1))
  filter_upwards [hp.2, hEnd false, hEnd true] with z hz hq ht
  change slopeAt d z.2 (p z) = d.stamped e p z
  rw [← stamped_eq_panels d e p z]
  exact slope_eq_stamped_row d e hν hH hq hz.1 (hz.2.trans_lt ht.1.2)

end
end SKSharp.Short.Proofs
