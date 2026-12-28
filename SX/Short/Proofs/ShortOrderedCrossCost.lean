module
public import SX.Short.Statements.OrderedDelay
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatCubicFrozen
import HeatFarFubini
import PlacementInnerSlots
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp UpperFlank Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine
open Heat.CompactShape Heat.CompactTree Cavity History Thermal SKSharp.Path

noncomputable section

private theorem comb_weak {X : Type} (x y : X) (p : Level) (γ : Times)
    (l : List (Level × X × X)) (a : Level)
    (h : List.Pairwise (· ≤ ·) (a :: (l.map (γ ∘ Prod.fst) ++ [γ p]))) :
    Deletion.Ordered a ((combTree x y p l).retimeClocks γ) := by
  induction l generalizing a with
  | nil =>
    have hp : a ≤ γ p := by simpa using h
    simp [comb_empty, Scalar.scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks,
      twig, Deletion.Ordered, Deletion.OrderedForest, hp]
  | cons z l ih =>
    obtain ⟨q, c, d⟩ := z
    have hq : a ≤ γ q := (List.pairwise_cons.mp h).1 _ (by simp)
    have hl := (List.pairwise_cons.mp h).2
    rw [comb_cons]
    exact ⟨hq, trivial, trivial, ih (γ q) hl, trivial⟩

mutual
  private theorem step_weak {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {S : Step (CompactTree X)} (hS : S ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.Ordered (σ a) (S.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · trivial
      · have ha : σ a < σ u := (show σ u ∈ Ioc (σ a) 1 from h).1
        exact ⟨ha.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hS
      rcases hS with ⟨S, hS, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_weak σ x u p cs hS hT.2 h⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have ha : σ u ∈ Ioo (σ a) (σ p) := h
        exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_weak {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {S : Step (CompactForest X)} (hS : S ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (h : S.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (S.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hS
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · exact ⟨step_weak σ x u a T hS hT.1 h, hT.2⟩
      · exact ⟨hT.1, forest_step_weak σ x u a cs hS hT.2 h⟩
  termination_by structural cs
end

private theorem route_weak {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (h : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[], T⟩ := by simpa [routes] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨S, hS, hRS⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hRS
    exact ih (R := R') hR' (step_weak σ x u a T hS hT (h _ List.mem_cons_self))
      (fun d hd => h d (List.mem_cons_of_mem _ hd))

private theorem set_q {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  unfold ShortOrderedChart.set
  rw [Function.update_of_ne c.hp.ne, Function.update_self]

private theorem set_p {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p := Function.update_self _ _ _

private theorem set_zero {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  unfold ShortOrderedChart.set
  rw [Function.update_of_ne (c.hq.trans c.hp).ne, Function.update_of_ne c.hq.ne,
    Function.update_of_ne (by norm_num : (0 : Level) ≠ 1), Function.update_self]

private theorem set_one {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 1 = 1 := by
  unfold ShortOrderedChart.set
  rw [Function.update_of_ne c.ht.ne', Function.update_of_ne (c.hp.trans c.ht).ne',
    Function.update_self]

private theorem chart_ordered {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hR : R ∈ c.panels) (q p : Level) (σ : Times) (hqp : q ≤ p) (hl : c.legal R q p σ) :
    Deletion.Ordered 0 (R.tree.retimeClocks (c.set q p σ)) := by
  let γ := c.set q p σ
  have he : (jointPast ![c.q]).map (γ ∘ Prod.fst) = [q] := by
    simp [jointPast, γ, set_q]
  have hOld : Deletion.Ordered 0 ((jointTree (![c.q], c.p)).retimeClocks γ) := by
    unfold jointTree
    apply comb_weak _ _ c.p γ _ 0
    rw [he, show γ c.p = p from set_p c q p σ]
    refine List.pairwise_cons.mpr ⟨fun x _ => x.property.1, ?_⟩
    simp [hqp]
  have hz : γ 0 = 0 := set_zero c q p σ
  exact hz ▸ route_weak γ hR (hz.symm ▸ hOld) hl

private theorem measurable_allowed {X : Type} (R : Route X) :
    MeasurableSet {γ : Times | R.allowed γ} := by
  have hd (d : Draw) : MeasurableSet {γ : Times | d.Allows γ} := by
    cases d with
    | stay | join => simp [Draw.Allows]
    | birth q a b =>
      exact (Draw.measurableDomain a b).preimage (measurable_id.prodMk (measurable_pi_apply q))
  unfold Route.allowed
  induction R.draws with
  | nil => simp
  | cons d l ih =>
    simp only [List.forall_mem_cons, Set.ofPred_and]
    exact (hd d).inter ih

private theorem centered_bound (D : Trial) (q : Level) (v w : Configuration D.N) :
    |overlap D.N v w - expectedSelfOverlap D q| ≤ 2 := by
  have h := abs_vectorOverlap_le_one D.positiveSize v w
  have hm := Path.mean01 D q
  exact (abs_sub _ _).trans ((add_le_add h ((abs_of_nonneg hm.1).trans_le hm.2)).trans_eq (by norm_num))

private theorem marked_bound {O : Type} (D : Trial) (T : CompactTree (Name O)) (i : ℕ)
    (ω : Name O → Configuration D.N) : |markedFluctuation D i T ω| ≤ 2 := by
  unfold markedFluctuation
  split
  · norm_num
  · exact centered_bound D _ _ _

private theorem measurable_center (D : Trial) : Measurable (expectedSelfOverlap D) :=
  (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable

private theorem measurable_marked {Y O : Type} [MeasurableSpace Y] (D : Trial)
    (T : CompactTree (Name O)) (γ : Y → Times) (hγ : Measurable γ)
    (h₁ : ∀ y, γ y 1 = 1) (i : ℕ) (ω : Name O → Configuration D.N) :
    Measurable (fun y => markedFluctuation D i (T.retimeClocks (γ y)) ω) := by
  have he (y : Y) : markedFluctuation D i (T.retimeClocks (γ y)) ω =
      if T.shareLeaf (mark i false) (mark i true) then 0 else
        atPair i ω - expectedSelfOverlap D (γ y (T.sharedLevel (mark i false) (mark i true))) := by
    unfold markedFluctuation
    rw [propext (retime_shareLeaf _ _ _ _), retime_sharedLevel _ (h₁ y)]
  simp_rw [he]
  split_ifs
  · exact measurable_const
  · exact measurable_const.sub ((measurable_center D).comp ((measurable_pi_apply _).comp hγ))

private theorem measurable_end (b : Bool) : Measurable (shortOrderedEnd b) := by
  cases b
  · have h : shortOrderedEnd false = Prod.snd := funext fun z => by simp [shortOrderedEnd]
    rw [h]; exact measurable_snd
  · have h : shortOrderedEnd true = Prod.fst := funext fun z => by simp [shortOrderedEnd]
    rw [h]; exact measurable_fst

private theorem measurable_set_clock {a : ℕ} (c : ShortOrderedChart a) (b : Bool) :
    Measurable (fun p : ShortOrderedZ × Times => c.set p.1.2 (shortOrderedEnd b p.1) p.2) := by
  have upd {q : Level} {v : ShortOrderedZ × Times → Level} {g : ShortOrderedZ × Times → Times}
      (hg : Measurable g) (hv : Measurable v) :
      Measurable (fun p => Function.update (g p) q (v p)) :=
    (measurable_update' (a := q)).comp (hg.prodMk hv)
  unfold ShortOrderedChart.set
  exact upd (upd (upd (upd measurable_snd measurable_const) measurable_const)
    measurable_fst.snd) ((measurable_end b).comp measurable_fst)

private theorem representative {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hR : R ∈ c.panels) (i j : ℕ) (b : Bool) :
    ∃ P : ShortOrderedZ × Times → ℝ, Measurable P ∧ (∀ p, P p ∈ Icc 0 16) ∧
      ∀ z : ShortOrderedZ, z.2 ≤ z.1 → ∀ σ, P (z, σ) = d.mixedSquare c R i j b σ z := by
  let γ (p : ShortOrderedZ × Times) := c.set p.1.2 (shortOrderedEnd b p.1) p.2
  let H (p : ShortOrderedZ × Times) : EndpointObservable d.D.N (Name (JointName 1)) :=
    fun T _ ω => (markedFluctuation d.D i (R.tree.retimeClocks (γ p)) (readName T ω))^2 *
      (markedFluctuation d.D j (R.tree.retimeClocks (γ p)) (readName T ω))^2
  let E (p : ShortOrderedZ × Times) :=
    endpointValue (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s id (H p)
      (R.tree.retimeClocks (γ p))
  have hγ : Measurable γ := measurable_set_clock c b
  have h1 (p : ShortOrderedZ × Times) : γ p 1 = 1 := set_one c _ _ _
  have hH : ∀ T ω, Measurable (fun p : (ShortOrderedZ × Times) × clocks T => H p.1 T p.2 ω) := by
    intro T ω
    have hmi := measurable_marked d.D R.tree γ hγ h1 i (readName T ω)
    have hmj := measurable_marked d.D R.tree γ hγ h1 j (readName T ω)
    exact ((hmi.comp measurable_fst).pow_const 2).mul ((hmj.comp measurable_fst).pow_const 2)
  have hE : Measurable E :=
    (times_family_eval _ (endpointValue_family_measurable _ _ _ H hH) R.tree).comp
      (measurable_id.prodMk hγ)
  have hsq (x : ℝ) (hx : |x| ≤ 2) : x^2 ≤ 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hHbd (p : ShortOrderedZ × Times) (T : CompactShape (Name (JointName 1))) (q : clocks T) (ω) :
      H p T q ω ∈ Icc 0 16 := by
    dsimp only [H]
    refine ⟨by positivity, ?_⟩
    have ha := hsq _ (marked_bound d.D (R.tree.retimeClocks (γ p)) i (readName T ω))
    have hb := hsq _ (marked_bound d.D (R.tree.retimeClocks (γ p)) j (readName T ω))
    nlinarith [sq_nonneg (markedFluctuation d.D i (R.tree.retimeClocks (γ p)) (readName T ω)),
      sq_nonneg (markedFluctuation d.D j (R.tree.retimeClocks (γ p)) (readName T ω))]
  have hEbd (p : ShortOrderedZ × Times) : E p ∈ Icc 0 16 := by
    let T := R.tree.retimeClocks (γ p)
    let S := (shapeOf T).1
    let q := (shapeOf T).2
    let P := spinLaw (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))
    let _ := outcomeSingleton (S := Configuration d.D.N) S
    let _ := spinLaw_probability (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))
    change (∫ ω, H p S q ω ∂P) ∈ Icc 0 16
    refine ⟨integral_nonneg (fun ω => (hHbd p S q ω).1), ?_⟩
    calc
      _ ≤ ∫ _ω, (16 : ℝ) ∂P :=
        integral_mono Integrable.of_finite (integrable_const _) (fun ω => (hHbd p S q ω).2)
      _ = 16 := by rw [integral_const, probReal_univ, one_smul]
  have hLegal : MeasurableSet
      {p : ShortOrderedZ × Times | c.legal R p.1.2 (shortOrderedEnd b p.1) p.2} :=
    (measurable_allowed R).preimage hγ
  refine ⟨fun p => if c.legal R p.1.2 (shortOrderedEnd b p.1) p.2 then E p else 0,
    Measurable.ite hLegal hE measurable_const, ?_, ?_⟩
  · intro p
    dsimp only
    split
    · exact hEbd p
    · exact ⟨le_rfl, by norm_num⟩
  · intro z hz σ
    have hzt : z.2 ≤ shortOrderedEnd b z := by
      cases b
      · exact le_rfl
      · exact hz
    simp only [ShortOrderedData.mixedSquare]
    split_ifs with h
    · have ho := chart_ordered c R hR z.2 (shortOrderedEnd b z) σ hzt h
      let T := R.tree.retimeClocks (c.set z.2 (shortOrderedEnd b z) σ)
      let S := (shapeOf T).1
      let q := (shapeOf T).2
      let D := trialCompleted d.D d.f.ht.1
      change (∫ ω, H (z, σ) S q ω ∂spinLaw D d.D.profile.val d.D.s S
          (mapClocks id S (CompactShape.clip 0 S q))) =
        ∫ ω, H (z, σ) S q ω ∂spinLaw D d.D.profile.val d.D.s S q
      have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
      rw [he, mapClocks_id]
    · rfl

private theorem integrate_slots_mono_ae (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (L : List ClockLevel) (σ : Times) (F G : Times → ℝ) (hF : ∀ τ, 0 ≤ F τ)
    (hG : Regular G) (h : SlotsAE ν (fun τ => F τ ≤ G τ) L σ) :
    integrateSlots ν F L σ ≤ integrateSlots ν G L σ := by
  induction L generalizing σ with
  | nil => exact h
  | cons q L ih =>
    rw [integrateSlots, integrateSlots]
    change ∀ᵐ r ∂ν, SlotsAE ν (fun τ => F τ ≤ G τ) L (Function.update σ q r) at h
    exact integral_mono_of_nonneg
      (.of_forall fun r => integrateSlots_nonneg ν L F hF (Function.update σ q r))
      ((hG.integrateSlots ν L).integrable σ q)
      (h.mono fun r hr => ih (Function.update σ q r) hr)

private theorem slot_integrable {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    [IsFiniteMeasure χ] (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (L : List ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖F p‖ ≤ C) :
    Integrable (fun z => integrateSlots ν (fun σ => F (z, σ)) L id) χ := by
  have hm := (measurable_integrateSlots_family ν L F hF).comp
    (measurable_id.prodMk (measurable_const (a := (id : Times))))
  exact Integrable.of_bound hm.aestronglyMeasurable _
    (.of_forall fun z => integrateSlots_norm_le ν L _ hC (fun σ => hb (z, σ)) id)

private theorem replica_eq (D : Trial) (q : Level) :
    replicaMoment D q 1 2 = evenReplicaCharge D 1 q :=
  replicaMoment_even_eq D 1 q

public theorem ShortOrderedCrossCost : SKSharp.ShortOrderedCrossCostStatement := by
  intro s n d k hG hSC a c R i j hdbl b
  have hπ : IsFiniteMeasure d.π := d.pair.actual.finite
  have : IsFiniteMeasure d.χ := isFiniteMeasure_of_le d.π d.pair.history.dominated
  have : IsFiniteMeasure d.ν := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hSec := hSC c R i j hdbl b
  obtain ⟨_, hR, _, _, _, _, hloc⟩ := hdbl
  have hy : R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots := not_not.mp hloc
  have hL : R.freeSlots.Nodup := freeSlots_unique c.panel.fresh hR
  have hm : d.ν.real univ ≤ 1 := freeReal_mass d.D le_rfl
  obtain ⟨P, hP, hPb, hPe⟩ := representative d c R hR i j b
  have hord : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    ae_mono d.pair.history.dominated (d.pair.actual.pair.mono fun _ h => h.1.le)
  have he : ∀ᵐ z ∂d.χ, ∀ σ, P (z, σ) = d.mixedSquare c R i j b σ z :=
    hord.mono fun z hz => hPe z hz
  have hPn : ∀ p, ‖P p‖ ≤ 16 := fun p =>
    (Real.norm_of_nonneg (hPb p).1).trans_le (hPb p).2
  have heq : (fun z => integrateSlots d.ν (fun σ => P (z, σ)) R.freeSlots id) =ᵐ[d.χ]
      (fun z => integrateSlots d.ν (fun σ => d.mixedSquare c R i j b σ z) R.freeSlots id) :=
    he.mono fun z hz => congrArg (fun g => integrateSlots d.ν g R.freeSlots id) (funext hz)
  refine ⟨(slot_integrable d.ν R.freeSlots P hP (by norm_num) hPn).congr heq, ?_⟩
  unfold listAbs
  have h1 : (∫ z, |integrateSlots d.ν (fun σ => d.mixedSquare c R i j b σ z) R.freeSlots id| ∂d.χ)
      = ∫ z, integrateSlots d.ν (fun σ => P (z, σ)) R.freeSlots id ∂d.χ := by
    refine integral_congr_ae (heq.mono fun z hz => ?_)
    dsimp only at hz ⊢
    rw [← hz, abs_of_nonneg (integrateSlots_nonneg _ _ _ (fun σ => (hPb _).1) _)]
  rw [h1, integrateSlots_fubini d.ν d.χ R.freeSlots P hP (by norm_num) hPn id]
  set y := R.tree.sharedLevel (mark j false) (mark j true) with hydef
  set K : ℝ := (k:ℝ)^5 with hK
  have hK0 : 0 ≤ K := by positivity
  let f : Level → ℝ := fun r => K * (d.scale^2 * replicaMoment d.D r 1 2 + d.x.r^12)
  have hrep_nn (r : Level) : 0 ≤ replicaMoment d.D r 1 2 := by
    rw [replica_eq]; exact evenReplicaCharge_nonneg d.D 1 r
  have hr12 : 0 ≤ d.x.r^12 := by
    have : 0 ≤ d.x.r^12 := by
      rw [show (12:ℕ) = 2*6 from rfl, pow_mul]; positivity
    exact this
  have hf0 (r : Level) : 0 ≤ f r := by
    dsimp only [f]; have := hrep_nn r; positivity
  have hrepm : Measurable (fun r : Level => replicaMoment d.D r 1 2) := by
    have : (fun r : Level => replicaMoment d.D r 1 2) = evenReplicaCharge d.D 1 :=
      funext fun r => replica_eq d.D r
    rw [this]; exact evenReplicaCharge_measurable d.D d.f.ht.1 1
  have hrepb (r : Level) : ‖replicaMoment d.D r 1 2‖ ≤ 4 := by
    rw [replica_eq, Real.norm_eq_abs]
    have h := evenReplicaCharge_bound d.D 1 r
    rw [Real.norm_eq_abs] at h
    exact h.trans_eq (by norm_num)
  have hrepi : Integrable (fun r : Level => replicaMoment d.D r 1 2) d.ν :=
    Integrable.of_bound hrepm.aestronglyMeasurable 4 (.of_forall hrepb)
  have hfm : Measurable f := by
    dsimp only [f]
    exact measurable_const.mul ((measurable_const.mul hrepm).add measurable_const)
  have hfb (r : Level) : ‖f r‖ ≤ K * (d.scale^2 * 4 + d.x.r^12) := by
    rw [Real.norm_of_nonneg (hf0 r)]
    dsimp only [f]
    have h4 : replicaMoment d.D r 1 2 ≤ 4 := (le_abs_self _).trans (hrepb r)
    have hs : 0 ≤ d.scale^2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK0
  have hfi : Integrable f d.ν :=
    Integrable.of_bound hfm.aestronglyMeasurable _ (.of_forall hfb)
  have hReg : Regular (fun σ : Times => f (σ y)) :=
    ⟨hfm.comp (measurable_pi_apply y), _, (norm_nonneg _).trans (hfb 0), fun σ => hfb (σ y)⟩
  have hle : SlotsAE d.ν (fun σ => (∫ z, P (z, σ) ∂d.χ) ≤ f (σ y)) R.freeSlots id := by
    refine SlotsAE.mono R.freeSlots id hSec (fun σ hσ => ?_)
    obtain ⟨_, hσ2⟩ := hσ
    have hI : (∫ z, P (z, σ) ∂d.χ) = listAbs d.χ (d.mixedSquare c R i j b σ) := by
      unfold listAbs
      refine integral_congr_ae (he.mono fun z hz => ?_)
      dsimp only
      rw [← hz σ, abs_of_nonneg (hPb _).1]
    rw [hI]
    exact hσ2
  refine (integrate_slots_mono_ae d.ν R.freeSlots id _ _
    (fun σ => integral_nonneg fun z => (hPb (z, σ)).1) hReg hle).trans ?_
  refine (integrateSlots_pay_slot d.ν hm R.freeSlots hL y hy f hf0 hfi id).trans ?_
  dsimp only [f]
  rw [integral_const_mul, integral_add (hrepi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have : d.ν.real univ * d.x.r^12 ≤ d.x.r^12 := mul_le_of_le_one_left hr12 hm
  linarith

end
end SKSharp.Short.Proofs
