module
public import SX.Short.Statements.OrderedZero
import HeatCubicSlotCharge
import PlacementInnerSlots
import ShortMixedAnchorRetime
import UQClipExterior

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open Scalar Cavity UpperFlank Thermal BudgetScale
open scoped Classical Topology

set_option maxHeartbeats 800000
set_option maxRecDepth 1200

private theorem set_pivot (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p :=
  Function.update_self ..

private theorem update_pivot (c : ShortOrderedChart 2) (q p t : Level) (σ : Times) :
    Function.update (c.set q p σ) c.p t = c.set q t σ := by
  simp only [ShortOrderedChart.set, Function.update_idem]

private theorem set_free (c : ShortOrderedChart 2) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {v : Level} (hv : v ∈ R.freeSlots) (q p : Level) (σ : Times) :
    c.set q p σ v = σ v := by
  have hdis := freeSlots_disjoint c.panel.fresh hR hv
  have hp : c.p ∈ (jointTree (![c.q], c.p)).forkNodes := history_pivot
  have hq : c.q ∈ (jointTree (![c.q], c.p)).forkNodes := by
    unfold jointTree
    apply (comb_forks _).2
    left
    simp [jointPast, List.ofFn_succ]
  have hvp : v ≠ c.p := fun h => hdis (Finset.mem_insert_of_mem (h.symm ▸ hp))
  have hvq : v ≠ c.q := fun h => hdis (Finset.mem_insert_of_mem (h.symm ▸ hq))
  have hv0 : v ≠ 0 := fun h => hdis (Finset.mem_insert.mpr (Or.inl h))
  have hv1 : v ≠ 1 := fun h => c.panel.route_top hR (h ▸ hv)
  simp only [ShortOrderedChart.set, Function.update_of_ne hvp, Function.update_of_ne hvq,
    Function.update_of_ne hv1, Function.update_of_ne hv0]

private theorem legal_strict (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hqp : q < p)
    (σ : Times) (hlegal : c.legal R q p σ) :
    StrictAt 0 (R.tree.retimeClocks (c.set q p σ)) := by
  have h0 : c.set q p σ 0 = 0 := by
    simp [ShortOrderedChart.set, (c.hq.trans c.hp).ne, c.hq.ne, zero_ne_one]
  have hq' : c.set q p σ c.q = q := by
    simp [ShortOrderedChart.set, c.hp.ne]
  rw [← h0, order_route (c.set q p σ) hR]
  refine ⟨?_, hlegal⟩
  rw [h0]
  simp [jointTree, jointPast, List.ofFn_succ, comb_cons, comb_empty, scalarPairTree,
    CompactTree.retimeClocks, CompactForest.retimeClocks, twig, strict_fork,
    orderedForks, orderedForest, hq', set_pivot, hq, hqp]

private theorem clip_prior (D : Trial) (H : ℝ) (q : Level) :
    PriorTest (none, false) (none, true)
      {((some 0, false) : JointName 1), (some 0, true)} (shortTieClip D H q) := by
  refine ⟨by simp, by simp, ?_⟩
  intro f g h
  unfold shortTieClip
  rw [h (some 0, false) (by simp), h (some 0, true) (by simp)]

private theorem endpoint_continuous_at_slot (D : Trial) (ht : 0 < D.ρ)
    (G : JointTest 1 D.N) (I : Labels) (T : ShortOrderedFour.Tree) (σ : Times) (v : Level) :
    Continuous (fun t : Level =>
      endpointProductMoment D ht id G I (T.retimeClocks (Function.update σ v t))) := by
  let S := (shapeOf T).1
  let a := (shapeOf T).2
  let F := productEndpointFamily D id G I
  have hF (ω : Outcome (Configuration D.N) S) : Continuous (fun b : clocks S => F S b ω) := by
    simpa only [F, productEndpointFamily, jointPhysicalTest, markedFluctuation,
      shareLeaf_realize, id_eq] using jointPhysicalTest_continuous D G I S ω
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hClocks : clockTendsto (𝓝 t) S (fun u => mapClocks (Function.update σ v u) S a)
      (mapClocks (Function.update σ v t) S a) := by
    apply treeClockTendsto_retime
    intro w
    have hUpdate : Continuous (fun u : Level => Function.update σ v u) :=
      continuous_const.update v continuous_id
    exact ((continuous_apply w).comp hUpdate).continuousAt.tendsto
  have hLim := endpointValue_tendsto (trialCompleted D ht) D.s (μ := D.profile.val) tendsto_const_nhds
    monotone_id rfl continuous_id (fun _ => F) F S hClocks
    (fun ω => (hF ω).continuousAt.tendsto.comp ((clockTendsto_iff S _ _).mp hClocks))
  simpa only [ContinuousAt, S, a, F, realize_mapClocks_retime, realize_shapeOf,
    endpointProductMoment] using hLim

private theorem clip_measurable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (w : JointName 1 → Configuration d.D.N) :
    Measurable (fun z : ShortOrderedZ => d.G z w) := by
  have hMean := (continuous_vectorMeanOverlap (n := d.D.N) d.D.profile.val d.D.β (oldTime d.D)
    d.D.s (oldTimeBound d.D)).measurable
  have hClip : Continuous (SKUpper.clip d.H) :=
    continuous_const.max (continuous_const.min continuous_id)
  change Measurable (fun z : ShortOrderedZ => shortTieClip d.D d.H z.2 w)
  unfold shortTieClip centeredPairClipAt
  exact (hClip.measurable.comp (measurable_const.sub (hMean.comp measurable_snd))).sub
    ((clipMeanAt_measurable d.D d.f.ht.1 d.H).comp measurable_snd)

private theorem set_measurable {Z : Type*} [MeasurableSpace Z] (c : ShortOrderedChart 2)
    {q p : Z → Level} {σ : Z → Times} (hq : Measurable q) (hp : Measurable p)
    (hσ : Measurable σ) : Measurable (fun z => c.set (q z) (p z) (σ z)) := by
  unfold ShortOrderedChart.set
  have h0 := (measurable_update' (a := (0 : Level))).comp
    (hσ.prodMk (measurable_const (a := (0 : Level))))
  have h1 := (measurable_update' (a := (1 : Level))).comp
    (h0.prodMk (measurable_const (a := (1 : Level))))
  have hq' := (measurable_update' (a := c.q)).comp (h1.prodMk hq)
  exact (measurable_update' (a := c.p)).comp (hq'.prodMk hp)

private theorem draw_allows_measurable (e : Draw) : MeasurableSet {σ : Times | e.Allows σ} := by
  cases e with
  | stay | join => simp [Draw.Allows]
  | birth v a b =>
    exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply v))

private theorem legal_measurable {Z : Type*} [MeasurableSpace Z] (c : ShortOrderedChart 2)
    (R : ShortOrderedRoute) {q p : Z → Level} {σ : Z → Times} (hq : Measurable q)
    (hp : Measurable p) (hσ : Measurable σ) :
    MeasurableSet {z | c.legal R (q z) (p z) (σ z)} := by
  have he : {τ : Times | R.allowed τ} = ⋂ e ∈ R.draws.toFinset, {τ | e.Allows τ} := by
    ext τ
    simp [Route.allowed]
  have hm : MeasurableSet {τ : Times | R.allowed τ} := by
    rw [he]
    exact Finset.measurableSet_biInter _ (fun e _ => draw_allows_measurable e)
  exact hm.preimage (set_measurable c hq hp hσ)

private theorem hit_measurable (R : ShortOrderedRoute) :
    MeasurableSet {w : ShortOrderedZ × Times | ShortOrderedChart.hit R w.1 w.2} := by
  have he : {w : ShortOrderedZ × Times | ShortOrderedChart.hit R w.1 w.2} =
      ⋃ v ∈ R.freeSlots.toFinset, {w : ShortOrderedZ × Times | w.2 v ∈ Icc w.1.2 w.1.1} := by
    ext w
    simp only [Set.mem_ofPred_eq, ShortOrderedChart.hit, Set.mem_iUnion, List.mem_toFinset, exists_prop]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun v _ => ?_
  have hv : Measurable (fun w : ShortOrderedZ × Times => w.2 v) :=
    (measurable_pi_apply v).comp measurable_snd
  have hlo : Measurable (fun w : ShortOrderedZ × Times => w.1.2) := measurable_fst.snd
  have hhi : Measurable (fun w : ShortOrderedZ × Times => w.1.1) := measurable_fst.fst
  exact (measurableSet_le (α := Level) hlo hv).inter (measurableSet_le (α := Level) hv hhi)

private theorem delta_measurable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart 2) (R : ShortOrderedRoute) :
    Measurable (fun w : ShortOrderedZ × Times => d.delta c R (Finset.range 2) Prod.fst w.1 w.2) := by
  let I := Finset.range 2
  let γ (w : ShortOrderedZ × Times) := c.set w.1.2 w.1.1 w.2
  let γ₀ (w : ShortOrderedZ × Times) := c.set w.1.2 w.1.2 w.2
  have hγ : Measurable γ := set_measurable c measurable_fst.snd measurable_fst.fst measurable_snd
  have hγ₀ : Measurable γ₀ := set_measurable c measurable_fst.snd measurable_fst.snd measurable_snd
  have hν : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have hcoeff : Measurable (fun τ : Times => R.factor d.weights τ *
      scalarFactor d.Q d.D.profile.val (pair (none, false) (none, true)) I (R.tree.retimeClocks τ)) := by
    refine (R.factor_measurable (CompactWeights.ofFree_left_measurable d.D.s d.ν)
      (CompactWeights.ofFree_right_measurable d.D.s d.ν)).mul (times_eval _ ?_ _)
    intro t
    exact ((scalar_admissible d.Q d.D.profile.val (pair (none, false) (none, true))
      (fun w => (pair_abs _ _ w).le) I).meas t).comp measurable_snd
  have hmom := times_family_eval _ (endpointProductMoment_measurable d.D d.f.ht.1 id
    measurable_id d.G (clip_measurable d) I) R.tree
  have hbody := (hcoeff.comp hγ).mul
    ((hmom.comp (measurable_fst.prodMk hγ₀)).sub (hmom.comp (measurable_fst.prodMk hγ)))
  have hlo := legal_measurable c R measurable_fst.snd measurable_fst.snd
    (measurable_snd (α := ShortOrderedZ))
  have hhi := legal_measurable c R measurable_fst.snd measurable_fst.fst
    (measurable_snd (α := ShortOrderedZ))
  unfold ShortOrderedData.delta
  simp only [ShortOrderedData.clipIns, Finset.card_range, le_refl, ite_true]
  exact Measurable.ite ((hit_measurable R).compl.inter (hlo.inter hhi)) hbody measurable_const

private theorem delta_bounded {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart 2) {R : ShortOrderedRoute} (hR : R ∈ c.panels) (hH : 0 ≤ d.H) :
    ∃ B ≥ 0, ∀ (z : ShortOrderedZ) (σ : Times),
      ‖d.delta c R (Finset.range 2) Prod.fst z σ‖ ≤ B := by
  let I := Finset.range 2
  let A := jointTree (![c.q], c.p)
  have hν : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let K := (1 + (1 + ((A.size + 2 * c.slots.length : ℕ) : ℝ)) *
    (‖d.D.s‖ + d.ν.real univ)) ^ c.slots.length
  have hK : 0 ≤ K := by unfold K; positivity
  have hCum : 0 ≤ cumulantBound I := by unfold cumulantBound; positivity
  let L := (2 * d.H) * 2 ^ I.card
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨K * cumulantBound I * (L + L), by positivity, ?_⟩
  intro z σ
  have hm (p : Level) : ‖d.phys c R I id z.2 p σ‖ ≤ L :=
    endpointProductMoment_bound d.D d.f.ht.1 id zero_le_two (by positivity) (fun _ h => h)
      (d.G z) (fun w => centeredPairClipAt_bound d.D hH z.2 (w (some 0, false)) (w (some 0, true))) I _
  unfold ShortOrderedData.delta
  simp only [ShortOrderedData.clipIns, Finset.card_range, le_refl, ite_true]
  split_ifs with h
  · rw [norm_mul]
    refine mul_le_mul ?_ ((norm_sub_le _ _).trans (add_le_add (hm _) (hm _)))
      (norm_nonneg _) (mul_nonneg hK hCum)
    unfold ShortOrderedData.coeff
    dsimp only
    rw [norm_mul, R.factor_eq, ite_eq_left (show R.allowed _ from h.2.2), Real.norm_eq_abs]
    exact mul_le_mul (route_coeff_bound (CompactWeights.ofFree_bounded d.D.s d.ν) hR _)
      (abs_scalarFactor d.Q _ _ (fun w => (pair_abs _ _ w).le) I _) (abs_nonneg _) hK
  · rw [norm_zero]
    positivity

private theorem delta_energy {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hN : 2 ≤ d.D.N) (hH : 0 ≤ d.H)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) (f : e.Fork R)
    {r l : Fin f.m} {x y : ShortOrderedFour.X} (hrl : r ≠ l)
    (hx : OutsideOne f.S f.T e.i r x) (hy : OutsideOne f.S f.T e.j l y)
    (hsame : exteriorDeparture 0 f.S x = exteriorDeparture 0 f.S y)
    (hfree : exteriorDeparture 0 f.S x ∈ R.freeSlots)
    (z : ShortOrderedZ) (hz0 : 0 < z.2) (hz : z.2 < z.1) (σ : Times)
    (hcap : |d.coeff e.c R z.2 z.1 σ| ≤ k)
    (hlegal : ¬ShortOrderedChart.hit R z σ → e.c.legal R z.2 z.2 σ →
      ∀ t ∈ Ioc z.2 z.1, e.c.legal R z.2 t σ) :
    |d.delta e.c R (Finset.range 2) Prod.fst z σ| ≤ (k * (2 * d.H)) *
      (exteriorEnergyClock d.D hN d.f.ht.1 (σ (exteriorDeparture 0 f.S x))).measure.real
        (Ioc z.2 z.1) := by
  let M (t : Level) := d.phys e.c R (Finset.range 2) id z.2 t σ
  let E := (exteriorEnergyClock d.D hN d.f.ht.1 (σ (exteriorDeparture 0 f.S x))).measure
  let C := d.coeff e.c R z.2 z.1 σ
  let A := (k : ℝ) * (2 * d.H)
  have hA : 0 ≤ A := by unfold A; positivity
  unfold ShortOrderedData.delta
  simp only [ShortOrderedData.clipIns, Finset.card_range, le_refl, ite_true]
  split_ifs with hgate
  · change |C * (M z.2 - M z.1)| ≤ A * E.real (Ioc z.2 z.1)
    have htop := legal_strict e.c hR hz0 hz σ hgate.2.2
    have hcoeff : panelCoefficient d.D d.Q (none, false) (none, true) {e.i, e.j} R
        (e.c.set z.2 z.1 σ) = C := by
      unfold C ShortOrderedData.coeff panelCoefficient
      dsimp only
      rw [e.pool, R.factor_eq, ite_eq_left (show R.allowed _ from hgate.2.2)]
    have hp : e.c.p ∈ (jointTree (![e.c.q], e.c.p)).forkNodes := history_pivot
    have hprice (t : Level) (ht : t ∈ Ioc z.2 z.1) :
        |C * (M t - M z.1)| ≤ A * E.real (Ioc t z.1) := by
      let γ := e.c.set z.2 t σ
      have hγp : γ e.c.p = t := set_pivot _ _ _ _
      have hγtop : Function.update γ e.c.p z.1 = e.c.set z.2 z.1 σ := update_pivot _ _ _ _ _
      have hγfree : γ (exteriorDeparture 0 f.S x) = σ (exteriorDeparture 0 f.S x) :=
        set_free e.c hR hfree _ _ _
      have hleg := hlegal hgate.1 hgate.2.1 t ht
      have hlo : StrictAt 0 (R.tree.retimeClocks γ) := legal_strict e.c hR hz0 ht.1 σ hleg
      have hhi : StrictAt 0 (R.tree.retimeClocks (Function.update γ e.c.p z.1)) := hγtop ▸ htop
      have hP := clip_prior d.D d.H z.2
      have hSide := hP.side d.D (e.c.panel.exterior d.D f.frame hP γ)
      have hG (w : JointName 1 → Configuration d.D.N) : |d.G z w| ≤ 2 * d.H :=
        centeredPairClipAt_bound d.D hH z.2 (w (some 0, false)) (w (some 0, true))
      have hBound : |panelCoefficient d.D d.Q (none, false) (none, true) {e.i, e.j} R
          (Function.update γ e.c.p z.1)| ≤ k := by
        rw [hγtop, hcoeff]
        exact hcap
      have h := pairMovement_exterior_repeated_price d.D hN d.f.ht.1 d.Q (none, false)
        (none, true) f.frame hp γ (hγp.trans_le ht.2) (d.G z) hSide (by positivity) hG
        hrl hx hy hsame (Nat.cast_nonneg k) hBound
      dsimp only at h
      rw [pairMovement, ite_eq_left ⟨hlo, hhi⟩, hγtop, hcoeff, hγp, hγfree] at h
      have hm₀ : M t = productMoment d.D d.f.ht.1 (d.G z) {e.i, e.j} (R.tree.retimeClocks γ) := by
        simp only [M, ShortOrderedData.phys, e.pool,
          endpointProductMoment_ordered _ _ _ _ _ _ hlo.2, productMoment, id_eq, γ]
      have hm₁ : M z.1 = productMoment d.D d.f.ht.1 (d.G z) {e.i, e.j}
          (R.tree.retimeClocks (e.c.set z.2 z.1 σ)) := by
        simp only [M, ShortOrderedData.phys, e.pool,
          endpointProductMoment_ordered _ _ _ _ _ _ htop.2, productMoment, id_eq]
      rw [hm₀, hm₁, ← neg_sub, mul_neg, abs_neg]
      exact h
    have hM : Continuous M := by
      have h := endpoint_continuous_at_slot d.D d.f.ht.1 (d.G z) (Finset.range 2) R.tree
        (e.c.set z.2 z.2 σ) e.c.p
      simpa only [M, ShortOrderedData.phys, update_pivot] using h
    have hcont : Continuous (fun t => |C * (M t - M z.1)|) :=
      (continuous_const.mul (hM.sub continuous_const)).abs
    refine le_of_tendsto (hx := left_nhdsWithin_Ioc_neBot hz) hcont.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hprice t ht).trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (Ioc_subset_Ioc_left ht.1.le)) hA)
  · rw [abs_zero]
    exact mul_nonneg hA measureReal_nonneg

private theorem integrate_energy_slot (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (χ : Measure ShortOrderedZ) [IsFiniteMeasure χ]
    (L : List Level) (hL : L.Nodup) {u : Level} (hu : u ∈ L)
    (F : ShortOrderedZ × Times → ℝ) (hF : Measurable F)
    {B C H : ℝ} (hB : 0 ≤ B) (hBound : ∀ w, ‖F w‖ ≤ B) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hSweep : ∀ q : Level, χ.real {z | z.2 ≤ q ∧ q ≤ z.1} ≤ H)
    (hPoint : ∀ᵐ z ∂χ, ∀ σ, |F (z, σ)| ≤ C *
      (exteriorEnergyClock D hN hρ (σ u)).measure.real (Ioc z.2 z.1)) :
    (∫ z, |integrateSlots (freeMeasure D) (fun σ => F (z, σ)) L id| ∂χ) ≤
      (C * H) * ∫ q, physicalThermalSquare D q ∂freeMeasure D := by
  let ν := freeMeasure D
  have hν : IsFiniteMeasure ν := freeMeasure_finite_reserve D
  have hm : ν.real univ ≤ 1 := free_submeasure_mass_le_one le_rfl
  let f (σ : Times) := ∫ z, |F (z, σ)| ∂χ
  let g (q : Level) := (C * H) * physicalThermalSquare D q
  have hG₀ (q : Level) : 0 ≤ g q :=
    mul_nonneg (mul_nonneg hC hH) (Energy.physicalThermalSquare_mem D q).1
  have hG : Regular (fun σ : Times => g (σ u)) := by
    refine ⟨?_, (C * H) * 4, by positivity, ?_⟩
    · exact (measurable_const.mul (Energy.physicalThermalSquare_measurable D hN hρ)).comp
        (measurable_pi_apply u)
    · intro σ
      rw [Real.norm_of_nonneg (hG₀ _)]
      exact mul_le_mul_of_nonneg_left (Energy.physicalThermalSquare_mem D (σ u)).2 (mul_nonneg hC hH)
  have hfg (σ : Times) : f σ ≤ g (σ u) := by
    have hCross (q : Level) : χ.real {z : ShortOrderedZ | z.2 < q ∧ q ≤ z.1} ≤ H := by
      have hsub : {z : ShortOrderedZ | z.2 < q ∧ q ≤ z.1} ⊆ {z | z.2 ≤ q ∧ q ≤ z.1} :=
        fun _ hz => ⟨hz.1.le, hz.2⟩
      exact (measureReal_mono hsub).trans (hSweep q)
    exact (repeated_exterior_majorant χ D hN hρ (σ u) measurable_snd measurable_fst
      hH hC hCross (hPoint.mono fun z hz => hz σ)).bound (.of_forall fun _ => abs_nonneg _)
  have hInt := (Energy.physicalThermalSquare_integrable D hN hρ ν).const_mul (C * H)
  calc
    _ ≤ integrateSlots ν f L id :=
      integrateSlots_abs_fubini (ν := ν) χ L F hF hB hBound id
    _ ≤ integrateSlots ν (fun σ => g (σ u)) L id :=
      integrateSlots_mono ν L _ _ (fun _ => integral_nonneg fun _ => abs_nonneg _) hG hfg id
    _ ≤ ∫ q, g q ∂ν := integrateSlots_pay_slot ν hm L hL u hu g hG₀ hInt id
    _ = _ := integral_const_mul _ _

private theorem shared_paid {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hgood : d.Good k) (hH : 0 ≤ d.H) :
    (k * (2 * d.H) * d.H) * ((ell d.D.N)^100 / (d.x.M * d.D.s)) ≤ d.paid k := by
  have hk : (2 : ℝ) ≤ k := by
    exact_mod_cast (show 2 ≤ k from (by decide : 2 ≤ 100000).trans hgood.geom.large)
  have hL : 1 ≤ d.L := by
    have h := Real.log_nonneg d.x.one
    change 1 ≤ 1 + Real.log d.x.A
    linarith
  have hkW : (k : ℝ) ≤ d.W k := le_mul_of_one_le_right (Nat.cast_nonneg k) hL
  have hW : 1 ≤ d.W k := (by norm_num : (1 : ℝ) ≤ 2).trans (hk.trans hkW)
  have hW0 : 0 ≤ d.W k := zero_le_one.trans hW
  have hk₂ : 2 * (k : ℝ) ≤ (k : ℝ)^2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg k)
  have hW₁₀ : 2 * (k : ℝ) ≤ (d.W k)^10 := hk₂.trans
    ((pow_le_pow_left₀ (Nat.cast_nonneg k) hkW 2).trans (pow_le_pow_right₀ hW (by decide)))
  have hM : 0 ≤ d.x.M := (Energy.clockMass_pos d.D d.f.ht.1).le
  have hP : 0 ≤ d.P k := div_nonneg (pow_nonneg hW0 _) hM
  have hOther : 0 ≤ d.H * (d.J k ^ 2 + d.P k) := mul_nonneg hH (add_nonneg (sq_nonneg _) hP)
  let T := d.H^2 * (ell d.D.N)^100 / (d.x.M * d.D.s)
  have hT : 0 ≤ T := div_nonneg
    (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (⟨50, by norm_num⟩ : Even 100) _))
    (mul_nonneg hM d.D.floorRange.1.le)
  calc
    _ = (2 * (k : ℝ)) * T := by unfold T; ring
    _ ≤ (d.W k)^10 * T := mul_le_mul_of_nonneg_right hW₁₀ hT
    _ ≤ d.paid k := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hOther)
      (pow_nonneg hW0 10)

public theorem ShortOrderedShared : SKSharp.ShortOrderedSharedStatement := by
  intro s n d k hgood hpan hscalar e R hR f hf
  obtain ⟨r, l, hrl, x, y, hx, hy, hsame, hfree⟩ := hf
  have hN : 2 ≤ d.D.N := by
    rw [show d.D.N = d.f.m + 1 from d.f.size]
    exact Nat.succ_le_succ d.f.hm
  have hν : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have hχ : IsFiniteMeasure d.χ := hgood.geom.finite
  have hH : 0 ≤ d.H :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (zero_le_one.trans d.x.one) _)
  have hC : 0 ≤ (k : ℝ) * (2 * d.H) := mul_nonneg (Nat.cast_nonneg k) (by positivity)
  have hord : ∀ᵐ z ∂d.χ, z.2 < z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun z hz => hz.1)
  have hlow : ∀ᵐ z ∂d.χ, 0 < z.2 := by
    have hη : ∀ᵐ q ∂d.x.η, 0 < q := hgood.geom.carrier.mono fun q hq => hq.1.1.1
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_mono (hgood.geom.dom false) hη)
  have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R :=
    ⟨by simp, hR.1, subset_rfl, ⟨0, by simp⟩, rfl, hR.2.1, fun h => absurd h (by simp)⟩
  have hbetween : d.between Prod.fst :=
    ⟨measurable_fst, hord.mono fun _ hz => ⟨hz.le, le_rfl⟩⟩
  refine ⟨(hpan e.c R (Finset.range 2) hiso Prod.fst hbetween).2.1, ?_⟩
  let F (w : ShortOrderedZ × Times) := d.delta e.c R (Finset.range 2) Prod.fst w.1 w.2
  obtain ⟨B, hB, hBound⟩ := delta_bounded d e.c hR.1 hH
  have hpoint : ∀ᵐ z ∂d.χ, ∀ σ, |F (z, σ)| ≤ (k * (2 * d.H)) *
      (exteriorEnergyClock d.D hN d.f.ht.1 (σ (exteriorDeparture 0 f.S x))).measure.real
        (Ioc z.2 z.1) := by
    filter_upwards [hord, hlow, hscalar e.c (by simp) R hR.1] with z hz hz0 hsc
    intro σ
    refine delta_energy d k hN hH e hR.1 f hrl hx hy hsame hfree z hz0 hz σ
      (hsc z.1 ⟨hz.le, le_rfl⟩ σ).1 ?_
    intro hno hlo t ht
    exact ((hsc t ⟨ht.1.le, ht.2⟩ σ).2 hno).1.mp hlo
  have hcost := integrate_energy_slot d.D hN d.f.ht.1 d.χ R.freeSlots
    (freeSlots_unique e.c.panel.fresh hR.1) hfree F (delta_measurable d e.c R) hB
    (fun w => hBound w.1 w.2) hC hH hgood.geom.sweep hpoint
  change (∫ z, |integrateSlots d.ν (fun σ => F (z, σ)) R.freeSlots id| ∂d.χ) ≤ d.paid k
  exact hcost.trans ((mul_le_mul_of_nonneg_left hgood.tail.global (mul_nonneg hC hH)).trans
    (shared_paid d k hgood hH))

end SKSharp.Short.Proofs
