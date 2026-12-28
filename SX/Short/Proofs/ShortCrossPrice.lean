module
public import SX.Short.Statements.Higher
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatFarFubini
import PlacementMultiplicity
import ShortMixedStampedRun
import UNearMaskReceipts
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open UpperFlank Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Spine
open Heat.CompactShape Heat.CompactTree Cavity History Thermal

noncomputable section

private abbrev prescribed {h : ℕ} (t : JointTimes h) := List.ofFn t.1 ++ [t.2]

private theorem mem_prescribed {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ prescribed t ↔ ∃ i, q = ShortPanel.localMark t i := by
  simp only [prescribed, List.mem_append, List.mem_ofFn, List.mem_singleton]
  constructor
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ prescribed t := by
  unfold jointTree
  rw [comb_forks]
  simp [prescribed, jointPast, List.map_ofFn, Function.comp_def]

private theorem fold_clock_at {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h)
    (hi : Function.Injective c.v) (i : Fin h) (l : List (Fin h)) (σ : Times)
    (hm : i ∈ l ∨ σ (c.v i) = t.1 i) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t.1 j)) σ) (c.v i) = t.1 i := by
  induction l generalizing σ with
  | nil => simpa using hm
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases h : i = j
    · subst j
      exact Or.inr (Function.update_self _ _ _)
    · rw [Function.update_of_ne (fun he => h (hi he))]
      simpa only [List.mem_cons, h, false_or] using hm

private theorem clock_stamp {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (i : Option (Fin h)) :
    c.clock t σ (ShortPanel.localMark (c.v, c.p) i) = ShortPanel.localMark t i := by
  have hmem (i : Option (Fin h)) : ShortPanel.localMark (c.v, c.p) i ∈ prescribed (c.v, c.p) :=
    (mem_prescribed _ _).2 ⟨i, rfl⟩
  have hi (i : Option (Fin h)) := c.interior _ (hmem i)
  have hvp (j : Fin h) : c.v j < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ (by simp)
  have hinj : Function.Injective c.v := by
    have hv := List.pairwise_ofFn.mp (List.pairwise_append.mp c.ordered).1
    intro j k he
    rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact ((hv hjk).ne he).elim
    · exact hjk
    · exact ((hv hjk).ne he.symm).elim
  have h0 : ShortPanel.localMark (c.v, c.p) i ≠ 0 := (hi i).1.ne'
  have h1 : ShortPanel.localMark (c.v, c.p) i ≠ 1 := (hi i).2.ne
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0]
  cases i with
  | none => exact Function.update_self _ _ _
  | some j =>
    change Function.update ((List.finRange h).foldl
      (fun τ i => Function.update τ (c.v i) (t.1 i)) σ : Times) c.p t.2 (c.v j) = t.1 j
    rw [Function.update_of_ne (hvp j).ne]
    exact fold_clock_at c t hinj j _ σ (Or.inl (List.mem_finRange j))

private theorem clock_top {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := Function.update_self _ _ _

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (by norm_num : (0 : ClockLevel) ≠ 1), Function.update_self]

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

private theorem panel_ordered {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (hl : c.legal R t σ) :
    Deletion.Ordered 0 (c.tree R t σ) := by
  let γ := c.clock t σ
  have hp : γ c.p = t.2 := clock_stamp c t σ none
  have hv (i : Fin h) : γ (c.v i) = t.1 i := clock_stamp c t σ (some i)
  have he : (jointPast c.v).map (γ ∘ Prod.fst) = List.ofFn t.1 := by
    simp only [jointPast, List.map_ofFn, Function.comp_def, hv]
  have hOld : Deletion.Ordered 0 ((jointTree (c.v, c.p)).retimeClocks γ) :=
    comb_weak _ _ c.p γ _ 0 (by
      rw [he, hp]
      exact List.pairwise_cons.mpr ⟨fun q _ => q.property.1, ht⟩)
  have hz : γ 0 = 0 := clock_zero c t σ
  exact hz ▸ route_weak γ hR (hz.symm ▸ hOld) hl

private theorem uncharged_mark {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (hl : c.live R) (i : ℕ) (hi : i ∈ Finset.range a)
    (hn : ¬c.charged R i) :
    ∃ k : Option (Fin h), ∀ t σ,
      (c.tree R t σ).sharedLevel (mark i false) (mark i true) = ShortPanel.localMark t k := by
  have hLabels := c.valid.route_labels hR
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hLabels]
    exact (active_mark _ _ _).2 hi
  let q := R.tree.sharedLevel (mark i false) (mark i true)
  have hq := sharedLevel_mem (hLabels ▸ (active (O := JointName h) (Finset.range a)).nodup)
    (hm false) (hm true) (hl i hi)
  have ho := ((route_has_slot hR q).mp hq).resolve_left (fun h => hn ⟨hi, h⟩)
  obtain ⟨k, hk⟩ := (mem_prescribed (c.v, c.p) q).mp ((joint_forks _ _).mp ho)
  refine ⟨k, fun t σ => ?_⟩
  unfold ShortPanel.tree
  rw [retime_sharedLevel _ (clock_top c t σ)]
  change c.clock t σ q = ShortPanel.localMark t k
  rw [hk, clock_stamp]

private theorem measurable_clock {Z : Type} [MeasurableSpace Z] {h a : ℕ}
    (c : ShortPanel h a) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i)) :
    Measurable (fun p : Z × Times => c.clock (t p.1) p.2) := by
  have upd {q : ClockLevel} {v : Z × Times → ClockLevel} {g : Z × Times → Times}
      (hg : Measurable g) (hv : Measurable v) :
      Measurable (fun p => Function.update (g p) q (v p)) :=
    (measurable_update' (a := q)).comp (hg.prodMk hv)
  have fold (l : List (Fin h)) (g : Z × Times → Times) (hg : Measurable g) :
      Measurable (fun p : Z × Times =>
        l.foldl (fun τ i => Function.update τ (c.v i) ((t p.1).1 i)) (g p)) := by
    induction l generalizing g with
    | nil => exact hg
    | cons i l ih => exact ih _ (upd hg ((ht (some i)).comp measurable_fst))
  exact upd (upd (upd (fold _ _ measurable_snd) ((ht none).comp measurable_fst))
    measurable_const) measurable_const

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

private abbrev PanelSpins {s : ShortScope} {n : ℕ} (x : ShortCase s n) (h : ℕ) :=
  Name (JointName h) → Configuration x.D.N

private def maskedProduct {s : ShortScope} {n h a : ℕ} {x : ShortCase s n} {Z : Type}
    (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h) (t : Z → JointTimes h)
    (j e : ℕ) (X : Z × Times → PanelSpins x h → ℝ) (p : Z × Times) : ℝ :=
  if c.legal R (t p.1) p.2 then
    (c.tree R (t p.1) p.2).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun ω => |X p ω / x.W|^e * (markedFluctuation x.D j (c.tree R (t p.1) p.2) ω)^2)
  else 0

private theorem product_representative {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (f : ShortFrame x) (c : ShortPanel h a)
    (R : ShortRoute h) (hR : R ∈ c.rs) (t : Z → JointTimes h)
    (ht : ∀ i, Measurable (fun z => ShortPanel.localMark (t z) i))
    (j e : ℕ) (X : Z × Times → PanelSpins x h → ℝ)
    (hm : ∀ ω, Measurable (fun p => X p ω)) (hb : ∀ p ω, |X p ω| ≤ 2) :
    ∃ (P : Z × Times → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable P ∧
      (∀ p, P p ∈ Icc 0 C) ∧
      ∀ z, (prescribed (t z)).Pairwise (· ≤ ·) →
        ∀ σ, P (z, σ) = maskedProduct f c R t j e X (z, σ) := by
  let γ (p : Z × Times) := c.clock (t p.1) p.2
  let H (p : Z × Times) : EndpointObservable x.D.N (Name (JointName h)) :=
    fun T _ ω => |X p (readName T ω) / x.W|^e *
      (markedFluctuation x.D j (R.tree.retimeClocks (γ p)) (readName T ω))^2
  let E (p : Z × Times) :=
    endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id (H p)
      (R.tree.retimeClocks (γ p))
  let C := (2 / |x.W|)^e * (2 : ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hγ : Measurable γ := measurable_clock c t ht
  have hH : ∀ T ω, Measurable (fun p : (Z × Times) × clocks T => H p.1 T p.2 ω) := by
    intro T ω
    have hmj := measurable_marked x.D R.tree γ hγ (fun p => clock_top c (t p.1) p.2)
      j (readName T ω)
    exact (((hm (readName T ω)).comp measurable_fst).div_const x.W).abs.pow_const e |>.mul
      ((hmj.comp measurable_fst).pow_const 2)
  have hE : Measurable E :=
    (times_family_eval _ (endpointValue_family_measurable _ _ _ H hH) R.tree).comp
      (measurable_id.prodMk hγ)
  have hHbd (p : Z × Times) (T : CompactShape (Name (JointName h))) (q : clocks T) (ω) :
      H p T q ω ∈ Icc 0 C := by
    dsimp only [H, C]
    refine ⟨by positivity, mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)⟩
    · rw [abs_div]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hb p _) (abs_nonneg _)) _
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (marked_bound x.D _ _ _) _
  have hEbd (p : Z × Times) : E p ∈ Icc 0 C := by
    let T := R.tree.retimeClocks (γ p)
    let S := (shapeOf T).1
    let q := (shapeOf T).2
    let P := spinLaw (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))
    let _ := outcomeSingleton (S := Configuration x.D.N) S
    let _ := spinLaw_probability (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s S
      (mapClocks id S (CompactShape.clip 0 S q))
    change (∫ ω, H p S q ω ∂P) ∈ Icc 0 C
    refine ⟨integral_nonneg (fun ω => (hHbd p S q ω).1), ?_⟩
    calc
      _ ≤ ∫ _ω, C ∂P :=
        integral_mono Integrable.of_finite (integrable_const _) (fun ω => (hHbd p S q ω).2)
      _ = C := by rw [integral_const, probReal_univ, one_smul]
  have hLegal : MeasurableSet {p : Z × Times | c.legal R (t p.1) p.2} :=
    (measurable_allowed R).preimage hγ
  refine ⟨fun p => if c.legal R (t p.1) p.2 then E p else 0, C, hC,
    Measurable.ite hLegal hE measurable_const, ?_, ?_⟩
  · intro p
    dsimp only
    split
    · exact hEbd p
    · exact ⟨le_rfl, hC⟩
  · intro z hz σ
    simp only [maskedProduct]
    split_ifs with h
    · have ho := panel_ordered c R hR (t z) σ hz h
      let T := c.tree R (t z) σ
      let S := (shapeOf T).1
      let q := (shapeOf T).2
      let D := trialCompleted x.D f.ht.1
      change (∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S
          (mapClocks id S (CompactShape.clip 0 S q))) =
        ∫ ω, H (z, σ) S q ω ∂spinLaw D x.D.profile.val x.D.s S q
      have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
      rw [he, mapClocks_id]
    · rfl

private theorem free_slots_data {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (hR : R ∈ c.rs) (ha : a ≤ 4) :
    R.freeSlots.Nodup ∧ (0 : ClockLevel) ∉ R.freeSlots ∧ R.freeSlots.length ≤ 8 := by
  have hsub := freeSlots_sub hR
  refine ⟨freeSlots_unique c.valid.fresh hR, ?_, ?_⟩
  · intro h0
    obtain ⟨z, hz, he⟩ := List.mem_map.mp (hsub.subset h0)
    exact (c.valid.fresh.2 z hz).1 he
  · have h1 := hsub.length_le
    have h2 := congrArg List.length c.valid.tags_eq
    rw [List.length_map] at h1
    rw [List.length_map, CompactRow.tags_card, Finset.card_range] at h2
    omega

private theorem slots_avoid {h : ℕ} {ν : Measure ClockLevel} (hν : ∀ q, ν {q} = 0)
    (L : List ClockLevel) (h0 : (0 : ClockLevel) ∉ L) (t : JointTimes h) :
    SlotsAE ν (fun σ => σ 0 = 0 ∧ ∀ y ∈ L, σ y ∉ prescribed t) L id := by
  refine SlotsAE.and L id (SlotsAE.eq_on_untouched L id 0 h0) ?_
  refine SlotsAE.forall_list L L id (fun σ y => σ y ∉ prescribed t) ?_
  intro y hy
  have h := SlotsAE.forall_list (prescribed t) L id (fun σ p => σ y ≠ p)
    (fun p _ => SlotsAE.avoid_fixed hν L id y p hy)
  exact SlotsAE.mono L id h (fun σ hσ hp => hσ (σ y) hp rfl)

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

private theorem slot_majorant {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel)
    (F P G : Z × Times → ℝ) (hP : Measurable P) (hG : Measurable G)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : ∀ p, P p ∈ Icc 0 B) (hc : ∀ p, ‖G p‖ ≤ C)
    (he : ∀ᵐ z ∂χ, ∀ σ, P (z, σ) = F (z, σ))
    (hle : ∀ᵐ z ∂χ, SlotsAE ν (fun σ => F (z, σ) ≤ G (z, σ)) L id) :
    Integrable (fun z => integrateSlots ν (fun σ => F (z, σ)) L id) χ ∧
    listAbs χ (fun z => integrateSlots ν (fun σ => F (z, σ)) L id) ≤
      integrateSlots ν (fun σ => ∫ z, G (z, σ) ∂χ) L id := by
  have heq : (fun z => integrateSlots ν (fun σ => P (z, σ)) L id) =ᵐ[χ]
      (fun z => integrateSlots ν (fun σ => F (z, σ)) L id) :=
    he.mono fun z hz => congrArg (fun g => integrateSlots ν g L id) (funext hz)
  refine ⟨(slot_integrable ν L P hP hB
    (fun p => (Real.norm_of_nonneg (hb p).1).trans_le (hb p).2)).congr heq, ?_⟩
  unfold listAbs
  rw [← integrateSlots_fubini ν χ L G hG hC hc id]
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (slot_integrable ν L G hG hC hc)
  filter_upwards [he, heq, hle] with z hz hz' hl
  rw [← hz', abs_of_nonneg (integrateSlots_nonneg ν L _ (fun σ => (hb (z, σ)).1) id)]
  exact integrate_slots_mono_ae ν L id (fun σ => P (z, σ)) (fun σ => G (z, σ))
    (fun σ => (hb (z, σ)).1) ⟨hG.comp (measurable_const.prodMk measurable_id), C, hC, fun σ => hc _⟩
    (SlotsAE.mono L id hl (fun σ hσ => (hz σ).trans_le hσ))

private theorem integrate_variance {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (L : List ClockLevel) (hL : L.Nodup) (q : ClockLevel) (hq : q ∈ L)
    (a : ℕ) (hGlobal : x.global a) (C : ℝ) (hC : 0 ≤ C) :
    Regular (fun σ : Times => C * (replicaVariance x.D (σ q) + x.r^12)) ∧
    integrateSlots (freeMeasure x.D) (fun σ => C * (replicaVariance x.D (σ q) + x.r^12)) L id ≤
      C * ((a : ℝ) * x.star^2 + x.r^12) := by
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hm := freeReal_mass x.D (ν := freeMeasure x.D) le_rfl
  have hE (p : Level) : evenReplicaCharge x.D 1 p = replicaVariance x.D p := by
    unfold evenReplicaCharge
    simpa only [Nat.mul_one] using replica_centered_second x.D f.ht.1 p
  have hReg : Regular (fun σ : Times => replicaVariance x.D (σ q)) := by
    simp_rw [← hE]
    exact ⟨(evenReplicaCharge_measurable x.D f.ht.1 1).comp (measurable_pi_apply q),
      (2 : ℝ)^(2*1), by positivity, fun σ => evenReplicaCharge_bound x.D 1 (σ q)⟩
  refine ⟨regular_mul (regular_const C) (hReg.add (regular_const _)), ?_⟩
  have hI : Integrable (fun p => C * (replicaVariance x.D p + x.r^12)) (freeMeasure x.D) :=
    (hGlobal.1.add (integrable_const _)).const_mul C
  have h0 : 0 ≤ x.r^12 := by positivity
  refine (integrateSlots_pay_slot (freeMeasure x.D) hm L hL q hq _ ?_ hI id).trans ?_
  · exact fun p => mul_nonneg hC (add_nonneg (replicaVariance_nonneg _ _) h0)
  · rw [integral_const_mul, integral_add hGlobal.1 (integrable_const _), integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add hGlobal.2 (mul_le_of_le_one_left h0 hm)) hC

private theorem absorb_count (m h l a k : ℕ) (hh : h ≤ m + 2) (hl : l ≤ 9) (hk : 2*a+16 ≤ k)
    {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (((h+1)*(h+1)*l : ℕ) : ℝ) * Sides.price m a * ((a : ℝ) * v + r) ≤
      Sides.price m k * (v + r) := by
  have hMarks : Sides.Small m 3 ((h + 1 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hAux : Sides.Small m 9 (l : ℝ) := Sides.Small.of_nat (by omega)
  have hScale : Sides.Small m (a+1) ((a : ℝ)+1) := by
    exact_mod_cast (Sides.Small.of_nat (d := m) (A := a+1)
      (Nat.le_mul_of_pos_right (a+1) (Nat.succ_pos m)))
  have hCoeff := (((hMarks.mul hMarks).mul hAux).mul (Sides.Small.paid m a)).mul hScale
  have hRate : Sides.price m (3+3+9+a+(a+1)) ≤ Sides.price m k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hs : (a : ℝ) * v + r ≤ ((a : ℝ)+1) * (v+r) := by
    nlinarith only [hv, mul_nonneg (Nat.cast_nonneg a) hr]
  rw [Nat.cast_mul, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity) (Sides.price_pos _ _).le)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCoeff.2.trans hRate) (add_nonneg hv hr))

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private abbrev runMark (u : ShortRun x Z) (w : Word) (b : Bool) (i : Option (Fin (u.len w)))
    (z : Z) : Level := ShortPanel.localMark (u.upper w b z) i

private theorem local_marginals (u : ShortRun x Z) (hu : u.Valid) (w : Word)
    (hM : u.Marks w) (hS : u.Stage w) (b : Bool) :
    ∀ i, Measurable (runMark u w b i) ∧ u.χ.map (runMark u w b i) ≤ x.η₀ := by
  let _ : IsFiniteMeasure u.ζ := hu.finite
  obtain ⟨c, hc⟩ := hu.caps
  intro i
  cases i with
  | none => exact ⟨(hS.1 b).1, (hS.1 b).2.trans hc.sub⟩
  | some i =>
    exact ⟨hM.2.2.1 i, (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom
      hu.growth.markDom (hM.1 i)).trans hc.sub⟩

private theorem local_reach (u : ShortRun x Z) (hu : u.Valid) (w : Word) (hw : w.length ≤ x.d)
    (hM : u.Marks w) (hS : u.Stage w) (b : Bool) (i p : Option (Fin (u.len w))) :
    ∀ᵐ z ∂u.χ, |(runMark u w b p z : ℝ) - (runMark u w b i z : ℝ)| ≤ Real.sqrt x.r := by
  obtain ⟨c, hc⟩ := hu.caps
  let R := upperTotalSpan x.r x.A u.j w.length
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hRnonneg : 0 ≤ R := (upperTotalSpan_pos hr (zero_lt_one.trans_le x.one) _ _).le
  have hrad : x.r ≤ 1 := by
    unfold ShortCase.r radius
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast x.D.positiveSize) (by norm_num)
  have hR : R ≤ Real.sqrt x.r := by
    have hSpan := ((x.geometry.2.2.2.2.2.2.2 u.j hc.index).2 w.length hw).1
    rw [Real.sqrt_eq_rpow]
    exact hSpan.trans (Real.rpow_le_rpow_of_exponent_ge hr hrad (by norm_num))
  filter_upwards [hM.2.2.2.2, hS.2.2] with z hm hs
  obtain ⟨_, ⟨i₀, hi₀⟩, hPast⟩ := hm
  obtain ⟨_, hBase, hSides, hSpan, _, _, _, _⟩ := hs
  have hUpper (i : Option (Fin (u.len w))) :
      (runMark u w b i z : ℝ) ≤ (u.p w.length true z : ℝ) := by
    cases i with
    | none =>
      cases b
      · exact hSides.le
      · exact le_rfl
    | some i => exact ((hPast i).trans (hBase.trans hSides).le)
  have hLower (i : Option (Fin (u.len w))) :
      (u.p w.length true z : ℝ) - (runMark u w b i z : ℝ) ≤ R := by
    cases i with
    | none =>
      cases b
      · have hi : (u.past w z i₀ : ℝ) ≤ (u.p w.length false z : ℝ) := hi₀ ▸ hBase.le
        exact (sub_le_sub_left hi _).trans (hSpan i₀).2
      · change (u.p w.length true z : ℝ) - u.p w.length true z ≤ R
        rw [sub_self]
        exact hRnonneg
    | some i => exact (hSpan i).2
  refine (abs_le.mpr ⟨?_, ?_⟩).trans hR
  · linarith only [hUpper i, hLower p]
  · linarith only [hUpper p, hLower i]

set_option maxHeartbeats 900000 in
private theorem cross_payment (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x)
    (w : Word) (hw : w.length ≤ x.d) (hM : u.Marks w) (hS : u.Stage w)
    (A k : ℕ) (hk : 2*A+16 ≤ k) (hSupport : x.Support Z A) (b : Bool)
    {a : ℕ} (c : ShortPanel (u.len w) a) (R : ShortRoute (u.len w))
    (hR : R ∈ c.rs) (ha : a ≤ 4) (q : Level) (hq : q ∈ R.freeSlots)
    (e : ℕ) (he : 2 ≤ e) (heven : Even e) (heMax : e ≤ 8*(w.length+3))
    (F : Z × Times → ℝ)
    (hF : ∃ (P : Z × Times → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable P ∧ (∀ p, P p ∈ Icc 0 C) ∧
      ∀ z, (prescribed (u.upper w b z)).Pairwise (· ≤ ·) → ∀ σ, P (z, σ) = F (z, σ))
    (hPrune : ∀ z, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) →
      ∀ σ : Times, σ 0 = 0 → (∀ y ∈ R.freeSlots, σ y ∉ prescribed (u.upper w b z)) →
      ∃ (i p : Option (Fin (u.len w))) (r : Level), r ∈ 0 :: R.freeSlots ∧
        F (z, σ) ≤ farEnvelope x.D f.ht.1 x.W e 2
          (runMark u w b i z) (runMark u w b p z) (σ q) (σ r)) :
    u.Cost (fun z => integrateSlots (freeMeasure x.D) (fun σ => F (z, σ)) R.freeSlots id)
      (Sides.price w.length k * (x.star^2 + x.r^12)) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  have hν := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  have hN : 2 ≤ x.D.N := by
    have hSize := f.size
    have hPositive := f.hm
    omega
  obtain ⟨hL, h0, hLen⟩ := free_slots_data c R hR ha
  let cuts := (0 :: R.freeSlots).toFinset

  let I := Option (Fin (u.len w)) × Option (Fin (u.len w)) × ↥cuts
  let read := runMark u w b
  let E (i : I) (p : Z × Times) :=
    farEnvelope x.D f.ht.1 x.W e 2 (read i.1 p.1) (read i.2.1 p.1) (p.2 q) (p.2 i.2.2)
  let G (p : Z × Times) := ∑ i : I, E i p
  let B₀ := 5 * ((2 / |x.W|)^e * (2 : ℝ)^2)
  let B := (Fintype.card I : ℝ) * B₀
  have hB : 0 ≤ B := by dsimp [B, B₀]; positivity
  have hRead := local_marginals u hu w hM hS b
  have hEm (i : I) : Measurable (E i) :=
    farEnvelope_measurable x.D f.ht.1 x.W e 2 _ _ _ _
      ((hRead i.1).1.comp measurable_fst) ((hRead i.2.1).1.comp measurable_fst)
      ((measurable_pi_apply q).comp measurable_snd)
      ((measurable_pi_apply (i.2.2 : Level)).comp measurable_snd)
  have hEn (i : I) (p : Z × Times) : 0 ≤ E i p :=
    farEnvelope_nonneg x.D hN f.ht.1 _ _ _ _ _ _ _
  have hEb (i : I) (p : Z × Times) : ‖E i p‖ ≤ B₀ :=
    (Real.norm_of_nonneg (hEn i p)).trans_le (farEnvelope_bound x.D hN f.ht.1 _ _ _ _ _ _ _)
  have hG : Measurable G := Finset.measurable_sum _ (fun i _ => hEm i)
  have hGb (p : Z × Times) : ‖G p‖ ≤ B := by
    change ‖∑ i : I, E i p‖ ≤ B
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => hEn i p))]
    exact (Finset.sum_le_sum (fun i _ => (Real.norm_of_nonneg (hEn i p)).symm.trans_le (hEb i p))).trans_eq
      (by simp [B])
  have hDom : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hS.2.2.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  obtain ⟨P, C, hC, hP, hPb, hPe⟩ := hF
  have hed : ∀ᵐ z ∂u.χ, ∀ σ, P (z, σ) = F (z, σ) := hDom.mono fun z hz => hPe z hz.1
  have hPoint : ∀ᵐ z ∂u.χ, SlotsAE ν (fun σ => F (z, σ) ≤ G (z, σ)) R.freeSlots id := by
    filter_upwards [hDom] with z hz
    apply SlotsAE.mono R.freeSlots id (slots_avoid hν R.freeSlots h0 (u.upper w b z))
    intro σ hσ
    obtain ⟨i, p, r, hr, hf⟩ := hPrune z hz σ hσ.1 hσ.2
    let j : I := (i, p, ⟨r, List.mem_toFinset.mpr hr⟩)
    have hf' : F (z, σ) ≤ E j (z, σ) := hf
    exact hf'.trans (Finset.single_le_sum (f := fun i : I => E i (z, σ))
      (fun i _ => hEn i (z, σ)) (Finset.mem_univ j))
  obtain ⟨hInt, hPaid⟩ := slot_majorant u.χ ν R.freeSlots F P G hP hG hC hB hPb hGb hed hPoint
  let K := (Fintype.card I : ℝ) * Sides.price w.length A
  have hK : 0 ≤ K := mul_nonneg (by positivity) (Sides.price_pos _ _).le
  have hOuter (σ : Times) :
      (∫ z, G (z, σ) ∂u.χ) ≤ K * (replicaVariance x.D (σ q) + x.r^12) := by
    have hint (i : I) : Integrable (fun z => E i (z, σ)) u.χ :=
      Integrable.of_bound ((hEm i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B₀
        (.of_forall fun z => hEb i (z, σ))
    have hOne (i : I) : (∫ z, E i (z, σ) ∂u.χ) ≤
        Sides.price w.length A * (replicaVariance x.D (σ q) + x.r^12) := by
      have hFar := (hSupport.2.2 u.χ (read i.1) (hRead i.1).1 (hRead i.1).2 w.length hw
        e he heven heMax (σ q) (σ i.2.2) (read i.2.1)
        (local_reach u hu w hw hM hS b i.1 i.2.1)).1
      exact hFar.bound (.of_forall fun z => hEn i (z, σ))
    change (∫ z, ∑ i : I, E i (z, σ) ∂u.χ) ≤ _
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact (Finset.sum_le_sum (fun i _ => hOne i)).trans_eq (by simp [K, mul_assoc])
  obtain ⟨hReg, hPay⟩ := integrate_variance f R.freeSlots hL q hq A hSupport.1 K hK
  have hPaid' := integrateSlots_mono ν R.freeSlots (fun σ => ∫ z, G (z, σ) ∂u.χ)
    (fun σ => K * (replicaVariance x.D (σ q) + x.r^12))
    (fun σ => integral_nonneg (fun z => Finset.sum_nonneg (fun i _ => hEn i (z, σ)))) hReg hOuter id
  have hseed : u.seed ≤ 2 := by
    change (if u.mixed then 2 else 1) ≤ 2
    split <;> decide
  have hLen' : u.len w ≤ w.length + 2 := Nat.add_le_add_left hseed _
  have hcuts : cuts.card ≤ 9 := (List.toFinset_card_le _).trans (by simp only [List.length_cons]; omega)
  have hCard : Fintype.card I = (u.len w+1)*(u.len w+1)*cuts.card := by
    simp [I, Fintype.card_prod, Fintype.card_option, mul_assoc]
  refine ⟨hInt, hPaid.trans (hPaid'.trans (hPay.trans ?_))⟩
  unfold K
  rw [hCard]
  exact absorb_count w.length (u.len w) cuts.card A k hLen' hcuts hk (sq_nonneg _) (by positivity)

private theorem run_cross_price (prune : ShortPruneStatement) (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : Word) (hw : w.length ≤ x.d) (A k : ℕ) (hk : 2*A+16 ≤ k)
    (hLocal : u.Local f w A) (hSupport : x.Support Z A) : u.CrossPrice f w k := by
  obtain ⟨hM, hS, _⟩ := hLocal
  intro a ha c R hMix j hj b e he heven heMax
  dsimp only
  obtain ⟨hR, hLive, _⟩ := hMix
  let q := R.tree.sharedLevel (mark j false) (mark j true)
  let t := u.upper w b
  have ht (i : Option (Fin (u.len w))) : Measurable (fun z => ShortPanel.localMark (t z) i) :=
    (local_marginals u hu w hM hS b i).1
  have hPay := cross_payment u hu f w hw hM hS A k hk hSupport b c R hR
    (Finset.mem_Icc.mp ha).2 q hj.2 e he heven heMax
  constructor
  · intro i
    let X (p : Z × Times) (ω : PanelSpins x (u.len w)) :=
      overlap x.D.N (ω (.inl (i, false))) (ω (.inl (i, true))) -
        expectedSelfOverlap x.D (ShortPanel.localMark (t p.1) i)
    have hm (ω : PanelSpins x (u.len w)) : Measurable (fun p => X p ω) :=
      measurable_const.sub ((measurable_center x.D).comp ((ht i).comp measurable_fst))
    have hb (p : Z × Times) (ω) : |X p ω| ≤ 2 := centered_bound x.D _ _ _
    refine hPay (maskedProduct f c R t j e X) (product_representative f c R hR t ht j e X hm hb) ?_
    intro z hz σ hσ hAvoid
    obtain ⟨p, r, ⟨hp, hr⟩, hBound⟩ := (prune f c R hR hLive j hj e he (t z) hz σ hσ hAvoid).1 i
    obtain ⟨l, rfl⟩ := (mem_prescribed (t z) p).mp hp
    exact ⟨i, l, r, hr, hBound⟩
  · intro i hi hUncharged
    have hFree : R.tree.sharedLevel (mark i false) (mark i true) ∉ R.freeSlots :=
      fun h => hUncharged ⟨hi, h⟩
    obtain ⟨m, hm⟩ := uncharged_mark c R hR hLive i hi hUncharged
    let X (p : Z × Times) (ω : PanelSpins x (u.len w)) :=
      markedFluctuation x.D i (c.tree R (t p.1) p.2) ω
    have hXm (ω : PanelSpins x (u.len w)) : Measurable (fun p => X p ω) :=
      measurable_marked x.D R.tree _ (measurable_clock c t ht) (fun p => clock_top c (t p.1) p.2) i ω
    have hXb (p : Z × Times) (ω) : |X p ω| ≤ 2 := marked_bound x.D _ _ _
    refine hPay (maskedProduct f c R t j e X) (product_representative f c R hR t ht j e X hXm hXb) ?_
    intro z hz σ hσ hAvoid
    obtain ⟨p, r, ⟨hp, hr⟩, hBound⟩ :=
      (prune f c R hR hLive j hj e he (t z) hz σ hσ hAvoid).2 i hi hFree
    obtain ⟨l, rfl⟩ := (mem_prescribed (t z) p).mp hp
    refine ⟨m, l, r, hr, ?_⟩
    rw [show runMark u w b m z = (c.tree R (t z) σ).sharedLevel (mark i false) (mark i true)
      from (hm (t z) σ).symm]
    exact hBound

end Run

public theorem ShortCrossPrice : SKSharp.ShortCrossPriceStatement := by
  intro prune Z _ s A
  filter_upwards [eventually_ge_atTop (2*A+16)] with k hk
  exact .of_forall fun n x _ u hu f w hw h =>
    run_cross_price prune u hu f w hw A k hk h.1 h.2

end
end SKSharp.Short.Proofs
