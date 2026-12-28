module
public import SX.Short.Statements.Weights
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatFarFubini
import HeatFarMax
import HeatFarMaskPay
import PlacementInnerPrice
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

private theorem clock_top {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := Function.update_self _ _ _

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

private theorem majorant_sum {Z ι : Type} [MeasurableSpace Z] {χ : Measure Z} [Fintype ι]
    (F : ι → Z → ℝ) {C : ℝ} (h : ∀ i, Moving.Majorant χ (F i) C) :
    Moving.Majorant χ (fun z => ∑ i, F i z) (Fintype.card ι * C) := by
  choose g hg h1 h2 using h
  refine ⟨fun z => ∑ i, g i z, integrable_finsetSum _ (fun i _ => hg i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => hg i)]
    calc ∑ i, ∫ z, g i z ∂χ ≤ ∑ _i : ι, C := Finset.sum_le_sum (fun i _ => h1 i)
      _ = _ := by simp
  · filter_upwards [ae_all_iff.mpr h2] with z hz
    exact ⟨Finset.sum_nonneg (fun i _ => (hz i).1), Finset.sum_le_sum (fun i _ => (hz i).2)⟩

section Core

variable {Z : Type} [MeasurableSpace Z]

private abbrev Idx (h : ℕ) (L : List Level) :=
  Option (Fin h) × Option (Fin h) × ↥((0 :: L).toFinset)

private def wt (o : Option Level) (κ : ℝ) (lo hi : Z → Level) (dd : Z → ℝ) (z : Z)
    (σ : Times) : ℝ :=
  o.elim κ (fun t => if σ t ∈ Icc (lo z) (hi z) then dd z else 0)

private def good {h : ℕ} (L : List Level) (mk : Option (Fin h) → Z → Level) (z : Z)
    (σ : Times) : Prop :=
  σ 0 = 0 ∧ ∀ y ∈ L, ∀ i, σ y ≠ mk i z

private def masked {h : ℕ} (o : Option Level) (κ : ℝ) (lo hi : Z → Level) (dd : Z → ℝ)
    (L : List Level) (mk : Option (Fin h) → Z → Level) (P : Z × Times → ℝ)
    (p : Z × Times) : ℝ :=
  wt o κ lo hi dd p.1 p.2 * P p * (if good L mk p.1 p.2 then 1 else 0)

omit [MeasurableSpace Z] in
private theorem wt_nonneg (o : Option Level) {κ : ℝ} (hκ : 0 ≤ κ) (lo hi : Z → Level)
    {dd : Z → ℝ} (hdd : ∀ z, 0 ≤ dd z) (z : Z) (σ : Times) : 0 ≤ wt o κ lo hi dd z σ := by
  cases o with
  | none => exact hκ
  | some t =>
    change 0 ≤ (if σ t ∈ Icc (lo z) (hi z) then dd z else 0)
    split_ifs
    · exact hdd z
    · exact le_rfl

omit [MeasurableSpace Z] in
private theorem wt_le (o : Option Level) {κ D : ℝ} (hκ : 0 ≤ κ) (lo hi : Z → Level)
    {dd : Z → ℝ} (hdd : ∀ z, dd z ≤ D) (z : Z) (σ : Times) :
    wt o κ lo hi dd z σ ≤ max κ D := by
  cases o with
  | none => exact le_max_left _ _
  | some t =>
    change (if σ t ∈ Icc (lo z) (hi z) then dd z else 0) ≤ max κ D
    split_ifs
    · exact (hdd z).trans (le_max_right _ _)
    · exact hκ.trans (le_max_left _ _)

omit [MeasurableSpace Z] in
private theorem masked_nonneg {h : ℕ} (o : Option Level) {κ : ℝ} (hκ : 0 ≤ κ)
    (lo hi : Z → Level) {dd : Z → ℝ} (hdd : ∀ z, 0 ≤ dd z) (L : List Level)
    (mk : Option (Fin h) → Z → Level) {P : Z × Times → ℝ} (hP : ∀ p, 0 ≤ P p) (p : Z × Times) :
    0 ≤ masked o κ lo hi dd L mk P p := by
  unfold masked
  refine mul_nonneg (mul_nonneg (wt_nonneg o hκ lo hi hdd _ _) (hP p)) ?_
  split_ifs <;> norm_num

private theorem measurable_wt (o : Option Level) (κ : ℝ) {lo hi : Z → Level} {dd : Z → ℝ}
    (hl : Measurable lo) (hh : Measurable hi) (hd : Measurable dd) :
    Measurable (fun p : Z × Times => wt o κ lo hi dd p.1 p.2) := by
  cases o with
  | none => exact measurable_const
  | some t =>
    have hv : Measurable (fun p : Z × Times => p.2 t) := (measurable_pi_apply t).comp measurable_snd
    have s1 : MeasurableSet {p : Z × Times | lo p.1 ≤ p.2 t} :=
      measurableSet_le (hl.comp measurable_fst) hv
    have s2 : MeasurableSet {p : Z × Times | p.2 t ≤ hi p.1} :=
      measurableSet_le hv (hh.comp measurable_fst)
    have hs : MeasurableSet {p : Z × Times | p.2 t ∈ Icc (lo p.1) (hi p.1)} := s1.inter s2
    change Measurable (fun p : Z × Times => if p.2 t ∈ Icc (lo p.1) (hi p.1) then dd p.1 else 0)
    exact Measurable.ite hs (hd.comp measurable_fst) measurable_const

private theorem measurableSet_good {h : ℕ} (L : List Level) {mk : Option (Fin h) → Z → Level}
    (hmk : ∀ i, Measurable (mk i)) :
    MeasurableSet {p : Z × Times | good L mk p.1 p.2} := by
  have hc (y : Level) : Measurable (fun p : Z × Times => ((p.2 y : Level) : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply y).comp measurable_snd)
  have h0 : MeasurableSet {p : Z × Times | p.2 0 = 0} := by
    have e : {p : Z × Times | p.2 0 = 0} =
        {p : Z × Times | ((p.2 0 : Level) : ℝ) = ((0 : Level) : ℝ)} := by
      ext p
      exact Subtype.ext_iff
    rw [e]
    exact measurableSet_eq_fun (hc 0) measurable_const
  have h1 : MeasurableSet {p : Z × Times | ∀ y ∈ L, ∀ i, p.2 y ≠ mk i p.1} := by
    have e : {p : Z × Times | ∀ y ∈ L, ∀ i, p.2 y ≠ mk i p.1} =
        ⋂ y ∈ {y | y ∈ L}, ⋂ i, {p : Z × Times | ((p.2 y : Level) : ℝ) ≠ ((mk i p.1 : Level) : ℝ)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq, Subtype.ext_iff]
    rw [e]
    refine MeasurableSet.biInter L.finite_toSet.countable (fun y _ => MeasurableSet.iInter (fun i => ?_))
    exact (measurableSet_eq_fun (hc y) (measurable_subtype_coe.comp ((hmk i).comp measurable_fst))).compl
  exact h0.inter h1

omit [MeasurableSpace Z] in
private theorem slots_good {h : ℕ} {ν : Measure ClockLevel} (hν : ∀ q, ν {q} = 0)
    (L : List ClockLevel) (h0 : (0 : ClockLevel) ∉ L) (mk : Option (Fin h) → Z → Level) (z : Z) :
    SlotsAE ν (fun σ => good L mk z σ) L id := by
  refine SlotsAE.and L id (SlotsAE.eq_on_untouched L id 0 h0) ?_
  refine SlotsAE.forall_list L L id (fun σ y => ∀ i, σ y ≠ mk i z) ?_
  intro y hy
  have hA := SlotsAE.forall_list (Finset.univ : Finset (Option (Fin h))).toList L id
    (fun σ i => σ y ≠ mk i z) (fun i _ => SlotsAE.avoid_fixed hν L id y (mk i z) hy)
  exact SlotsAE.mono L id hA (fun σ hσ i => hσ i (by simp))

private theorem core_slice {χ : Measure Z} [IsFiniteMeasure χ] {ν : Measure Level}
    [IsFiniteMeasure ν] {h : ℕ} (L : List Level) (q : Level) (o : Option Level)
    (hoq : ∀ t ∈ o, t ≠ q) (mk : Option (Fin h) → Z → Level)
    (env : Level → Level → Level → Level → ℝ) (henv : ∀ a p ql rl, 0 ≤ env a p ql rl)
    {Benv : ℝ} (hbenv : ∀ a p ql rl, env a p ql rl ≤ Benv)
    (hsplit : ∀ a p ql s, env a p ql s ≤ env a p ql 0 + env a s ql 0)
    (V : Level → ℝ) (hV0 : ∀ ql, 0 ≤ V ql) {α β ρ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hFar : ∀ i (p : Z → Level), (∀ᵐ z ∂χ, |(p z : ℝ) - mk i z| ≤ ρ) → ∀ ql rl,
      Moving.Majorant χ (fun z => env (mk i z) (p z) ql rl) (α * V ql + β))
    (hreach : ∀ i p, ∀ᵐ z ∂χ, |(mk p z : ℝ) - mk i z| ≤ ρ)
    (lo hi : Z → Level) (hwin : ∀ᵐ z ∂χ, ∀ y ∈ Icc (lo z) (hi z), ∀ i, |(y : ℝ) - mk i z| ≤ ρ)
    {κ : ℝ} (hκ : 0 ≤ κ) (dd : Z → ℝ) (hdd : ∀ z, 0 ≤ dd z)
    (hmass : ∀ᵐ z ∂χ, ν.real (Icc (lo z) (hi z)) * dd z ≤ 2 * κ)
    (P : Z × Times → ℝ) (hP0 : ∀ p, 0 ≤ P p)
    (hbound : ∀ᵐ z ∂χ, ∀ σ, good L mk z σ →
      P (z, σ) ≤ ∑ I : Idx h L, env (mk I.1 z) (mk I.2.1 z) (σ q) (σ I.2.2))
    (τ : Times) (rq : Level) :
    Moving.Majorant χ (fun z => |integrateSlots ν (fun γ => masked o κ lo hi dd L mk P (z, γ))
      o.toList (Function.update τ q rq)|)
      (6 * κ * Fintype.card (Idx h L) * (α * V rq + β)) := by
  set σ0 := Function.update τ q rq with hσ0
  have hq0 : σ0 q = rq := Function.update_self _ _ _
  have hCq : 0 ≤ α * V rq + β := add_nonneg (mul_nonneg hα (hV0 _)) hβ
  have hcard : (0 : ℝ) ≤ Fintype.card (Idx h L) := Nat.cast_nonneg _
  cases o with
  | none =>
    have hmaj := (majorant_sum (fun (I : Idx h L) z => env (mk I.1 z) (mk I.2.1 z) rq (σ0 I.2.2))
      (C := α * V rq + β) (fun I => hFar I.1 (mk I.2.1) (hreach I.1 I.2.1) rq (σ0 I.2.2))).scale hκ
    refine (hmaj.mono ?_).enlarge ?_
    · filter_upwards [hbound] with z hz
      change |masked none κ lo hi dd L mk P (z, σ0)| ≤
        κ * ∑ I : Idx h L, env (mk I.1 z) (mk I.2.1 z) rq (σ0 I.2.2)
      have hb := hz σ0
      rw [hq0] at hb
      unfold masked
      change |κ * P (z, σ0) * (if good L mk z σ0 then 1 else 0)| ≤ _
      split_ifs with hg
      · rw [mul_one, abs_of_nonneg (mul_nonneg hκ (hP0 _))]
        exact mul_le_mul_of_nonneg_left (hb hg) hκ
      · rw [mul_zero, abs_zero]
        exact mul_nonneg hκ (Finset.sum_nonneg fun I _ => henv _ _ _ _)
    · have := mul_nonneg (mul_nonneg hκ hcard) hCq
      nlinarith
  | some t =>
    have htq : t ≠ q := hoq t rfl
    have hU (i : Option (Fin h)) := uniform_choice (χ := χ)
      (fun z y => y ∈ Icc (lo z) (hi z) ∨ y = mk i z) (fun z y => env (mk i z) y rq 0)
      (fun z => ⟨mk i z, Or.inr rfl⟩) (fun _ _ => henv _ _ _ _)
      (fun _ => ⟨Benv, fun _ => hbenv _ _ _ _⟩) (C := α * V rq + β)
      (fun a ha => hFar i a (by
        filter_upwards [hwin] with z hz
        rcases ha z with h1 | h1
        · exact hz _ h1 i
        · rw [h1, sub_self, abs_zero]
          exact hρ) rq 0)
    choose g hg hgI hgP using hU
    let B (I : Idx h L) (z : Z) : ℝ :=
      if (I.2.2 : Level) = t then env (mk I.1 z) (mk I.2.1 z) rq 0 + g I.1 z
      else env (mk I.1 z) (mk I.2.1 z) rq (σ0 I.2.2)
    have hB (I : Idx h L) : Moving.Majorant χ (B I) (3 * (α * V rq + β)) := by
      by_cases hI : (I.2.2 : Level) = t
      · have h1 := hFar I.1 (mk I.2.1) (hreach I.1 I.2.1) rq 0
        have h2 : Moving.Majorant χ (g I.1) (2 * (α * V rq + β)) :=
          ⟨g I.1, hg _, hgI _, (hgP I.1).mono fun z hz => ⟨hz.1, le_rfl⟩⟩
        refine ((h1.add h2).enlarge (by linarith)).mono (.of_forall fun z => ?_)
        simp only [B, hI, ↓reduceIte, Pi.add_apply]
        exact le_rfl
      · refine ((hFar I.1 (mk I.2.1) (hreach I.1 I.2.1) rq (σ0 I.2.2)).enlarge
          (by linarith)).mono (.of_forall fun z => ?_)
        simp only [B, hI, ↓reduceIte]
        exact le_rfl
    have hmaj := (majorant_sum B hB).scale (by positivity : (0:ℝ) ≤ 2 * κ)
    refine (hmaj.mono ?_).enlarge (le_of_eq (by ring))
    filter_upwards [hbound, hmass, ae_all_iff.mpr hgP] with z hz hm hgz
    have hBn (I : Idx h L) : 0 ≤ B I z := by
      simp only [B]
      split_ifs
      · exact add_nonneg (henv _ _ _ _) (hgz I.1).1
      · exact henv _ _ _ _
    have hH : 0 ≤ ∑ I, B I z := Finset.sum_nonneg fun I _ => hBn I
    have hnn (r : Level) : 0 ≤ masked (some t) κ lo hi dd L mk P (z, Function.update σ0 t r) :=
      masked_nonneg _ hκ lo hi hdd L mk hP0 _
    have hpt (r : Level) : masked (some t) κ lo hi dd L mk P (z, Function.update σ0 t r) ≤
        (Icc (lo z) (hi z)).indicator (fun _ => dd z * ∑ I, B I z) r := by
      have hσt : Function.update σ0 t r t = r := Function.update_self _ _ _
      have hq' : Function.update σ0 t r q = rq := by
        rw [Function.update_of_ne htq.symm]
        exact hq0
      unfold masked
      change (if Function.update σ0 t r t ∈ Icc (lo z) (hi z) then dd z else 0) *
        P (z, Function.update σ0 t r) * (if good L mk z (Function.update σ0 t r) then 1 else 0) ≤ _
      rw [hσt]
      by_cases hr : r ∈ Icc (lo z) (hi z)
      · rw [Set.indicator_of_mem hr]
        simp only [hr, ↓reduceIte]
        split_ifs with hgd
        · rw [mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (hdd z)
          refine (hz _ hgd).trans (Finset.sum_le_sum fun I _ => ?_)
          rw [hq']
          by_cases hI : (I.2.2 : Level) = t
          · simp only [B, hI, ↓reduceIte, hσt]
            exact (hsplit _ _ _ _).trans (add_le_add le_rfl ((hgz I.1).2 r (Or.inl hr)))
          · simp only [B, hI, ↓reduceIte, Function.update_of_ne hI]
            exact le_rfl
        · rw [mul_zero]
          exact mul_nonneg (hdd z) hH
      · rw [Set.indicator_of_notMem hr]
        simp only [hr, ↓reduceIte, zero_mul, le_refl]
    change |∫ r, masked (some t) κ lo hi dd L mk P (z, Function.update σ0 t r) ∂ν| ≤
      2 * κ * ∑ I, B I z
    rw [abs_of_nonneg (integral_nonneg hnn)]
    refine (integral_mono_of_nonneg (.of_forall hnn)
      ((integrable_const _).indicator measurableSet_Icc) (.of_forall hpt)).trans ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm hH

private theorem core_cost {χ : Measure Z} [IsFiniteMeasure χ] {ν : Measure Level}
    [IsFiniteMeasure ν] (hν1 : ν.real univ ≤ 1) (hνa : ∀ q, ν {q} = 0)
    {h : ℕ} (L : List Level) (hL : L.Nodup) (hL0 : (0 : Level) ∉ L) (q : Level) (hq : q ∈ L)
    (o : Option Level) (hoL : ∀ t ∈ o, t ∈ L) (hoq : ∀ t ∈ o, t ≠ q)
    (mk : Option (Fin h) → Z → Level) (hmk : ∀ i, Measurable (mk i))
    (env : Level → Level → Level → Level → ℝ) (henv : ∀ a p ql rl, 0 ≤ env a p ql rl)
    {Benv : ℝ} (hbenv : ∀ a p ql rl, env a p ql rl ≤ Benv)
    (hsplit : ∀ a p ql s, env a p ql s ≤ env a p ql 0 + env a s ql 0)
    (V : Level → ℝ) (hV : Integrable V ν) (hV0 : ∀ ql, 0 ≤ V ql) {α β ρ Vb : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hVb : ∫ r, V r ∂ν ≤ Vb)
    (hFar : ∀ i (p : Z → Level), (∀ᵐ z ∂χ, |(p z : ℝ) - mk i z| ≤ ρ) → ∀ ql rl,
      Moving.Majorant χ (fun z => env (mk i z) (p z) ql rl) (α * V ql + β))
    (hreach : ∀ i p, ∀ᵐ z ∂χ, |(mk p z : ℝ) - mk i z| ≤ ρ)
    (lo hi : Z → Level) (hl : Measurable lo) (hh : Measurable hi)
    (hwin : ∀ᵐ z ∂χ, ∀ y ∈ Icc (lo z) (hi z), ∀ i, |(y : ℝ) - mk i z| ≤ ρ)
    {κ : ℝ} (hκ : 0 ≤ κ) (dd : Z → ℝ) (hddm : Measurable dd) (hdd : ∀ z, 0 ≤ dd z)
    {Dd : ℝ} (hddb : ∀ z, dd z ≤ Dd)
    (hmass : ∀ᵐ z ∂χ, ν.real (Icc (lo z) (hi z)) * dd z ≤ 2 * κ)
    (P : Z × Times → ℝ) (hPm : Measurable P) {CP : ℝ} (hCP : 0 ≤ CP)
    (hPb : ∀ p, P p ∈ Icc 0 CP)
    (hbound : ∀ᵐ z ∂χ, ∀ σ, good L mk z σ →
      P (z, σ) ≤ ∑ I : Idx h L, env (mk I.1 z) (mk I.2.1 z) (σ q) (σ I.2.2))
    (G : Z → Times → ℝ) (hG : ∀ᵐ z ∂χ, ∀ σ, G z σ = wt o κ lo hi dd z σ * P (z, σ)) :
    Integrable (fun z => integrateSlots ν (G z) L id) χ ∧
    listAbs χ (fun z => integrateSlots ν (G z) L id) ≤
      6 * κ * Fintype.card (Idx h L) * (α * Vb + β) := by
  let M := masked o κ lo hi dd L mk P
  have hP0 (p : Z × Times) : 0 ≤ P p := (hPb p).1
  have hMm : Measurable M :=
    ((measurable_wt o κ hl hh hddm).mul hPm).mul
      (Measurable.ite (measurableSet_good L hmk) measurable_const measurable_const)
  have hK0 : 0 ≤ max κ Dd := hκ.trans (le_max_left _ _)
  have hCM : 0 ≤ max κ Dd * CP := mul_nonneg hK0 hCP
  have hMb (p : Z × Times) : ‖M p‖ ≤ max κ Dd * CP := by
    rw [Real.norm_of_nonneg (masked_nonneg o hκ lo hi hdd L mk hP0 p)]
    have h1 := wt_le o hκ lo hi hddb p.1 p.2
    have h2 : (if good L mk p.1 p.2 then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have h3 : (0:ℝ) ≤ (if good L mk p.1 p.2 then (1:ℝ) else 0) := by split_ifs <;> norm_num
    calc M p ≤ max κ Dd * CP * 1 :=
          mul_le_mul (mul_le_mul h1 (hPb p).2 (hP0 p) hK0) h2 h3 hCM
      _ = max κ Dd * CP := mul_one _
  have hEq : ∀ᵐ z ∂χ, integrateSlots ν (G z) L id =
      integrateSlots ν (fun γ => M (z, γ)) L id := by
    filter_upwards [hG] with z hz
    rw [show G z = fun σ => wt o κ lo hi dd z σ * P (z, σ) from funext hz]
    apply SlotsAE.integrateSlots_congr
    refine SlotsAE.mono L id (slots_good hνa L hL0 mk z) (fun σ hσ => ?_)
    change wt o κ lo hi dd z σ * P (z, σ) =
      wt o κ lo hi dd z σ * P (z, σ) * (if good L mk z σ then 1 else 0)
    simp only [hσ, ↓reduceIte, mul_one]
  have hInt : Integrable (fun z => integrateSlots ν (fun γ => M (z, γ)) L id) χ := by
    have hm := (measurable_integrateSlots_family ν L M hMm).comp
      (measurable_id.prodMk (measurable_const (a := (id : Times))))
    exact Integrable.of_bound hm.aestronglyMeasurable _
      (.of_forall fun z => integrateSlots_norm_le ν L _ hCM (fun σ => hMb (z, σ)) id)
  refine ⟨hInt.congr (hEq.mono fun z hz => hz.symm), ?_⟩
  unfold listAbs
  have hAbs : (fun z => |integrateSlots ν (G z) L id|) =ᵐ[χ]
      fun z => |integrateSlots ν (fun γ => M (z, γ)) L id| := hEq.mono fun z hz => by
    simp only [hz]
  rw [integral_congr_ae hAbs]
  have hcard : (0 : ℝ) ≤ Fintype.card (Idx h L) := Nat.cast_nonneg _
  have hc0 : 0 ≤ 6 * κ * (Fintype.card (Idx h L) : ℝ) := by positivity
  let J (r : Level) := 6 * κ * Fintype.card (Idx h L) * (α * V r + β)
  have hJ : Integrable J ν := ((hV.const_mul α).add (integrable_const β)).const_mul _
  have hJI : ∫ r, J r ∂ν ≤ 6 * κ * Fintype.card (Idx h L) * (α * Vb + β) := by
    change ∫ r, 6 * κ * Fintype.card (Idx h L) * (α * V r + β) ∂ν ≤ _
    rw [integral_const_mul, integral_add (hV.const_mul α) (integrable_const β), integral_const_mul,
      integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hVb hα)
      (mul_le_of_le_one_left hβ hν1)) hc0
  have hnd : (q :: o.toList).Nodup := by
    cases o with
    | none => simp
    | some t => simpa using (hoq t rfl).symm
  have hsub : q :: o.toList ⊆ L := by
    refine List.cons_subset.mpr ⟨hq, fun v hv => hoL v ?_⟩
    cases o with
    | none => simp at hv
    | some t =>
      simp only [Option.toList_some, List.mem_singleton] at hv
      subst hv
      rfl
  refine integrateSlots_inner_price hν1 hMm hCM hMb hL hnd hsub id (fun τ => ?_)
  refine (inner_single_price hMm hCM hMb o.toList q τ J hJ (fun r => ?_)).enlarge hJI
  exact core_slice L q o hoq mk env henv hbenv hsplit V hV0 hα hβ hρ hFar hreach lo hi hwin hκ
    dd hdd hmass P hP0 hbound τ r

end Core

private theorem absorb_one (m h l a k : ℕ) (hh : h ≤ m + 2) (hl : l ≤ 9) (hk : 2*a+30 ≤ k)
    {d L v r : ℝ} (hd : 0 ≤ d) (hL : 1 ≤ L) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    6 * d * (((h+1)*(h+1)*l : ℕ) : ℝ) * (Sides.price m a * ((a:ℝ) * v) + Sides.price m a * r) ≤
      Sides.price m k * d * L * (v + r) := by
  have hMarks : Sides.Small m 3 ((h + 1 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hAux : Sides.Small m 9 (l : ℝ) := Sides.Small.of_nat (by omega)
  have hSix : Sides.Small m 6 ((6 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hScale : Sides.Small m (a+1) ((a : ℝ)+1) := by
    exact_mod_cast (Sides.Small.of_nat (d := m) (A := a+1)
      (Nat.le_mul_of_pos_right (a+1) (Nat.succ_pos m)))
  have hCoeff := ((((hSix.mul hMarks).mul hMarks).mul hAux).mul (Sides.Small.paid m a)).mul hScale
  have hRate : Sides.price m (6+3+3+9+a+(a+1)) ≤ Sides.price m k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hc := hCoeff.2.trans hRate
  have hp := Sides.price_pos m a
  have hpk := Sides.price_pos m k
  have hs : (a : ℝ) * v + r ≤ ((a : ℝ)+1) * (v+r) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg a) hr]
  push_cast at hc ⊢
  set c := 6 * ((h:ℝ)+1) * ((h:ℝ)+1) * (l:ℝ) * Sides.price m a with hcdef
  have hc0 : 0 ≤ c := by positivity
  calc 6 * d * (((h:ℝ)+1)*((h:ℝ)+1)*(l:ℝ)) * (Sides.price m a * ((a:ℝ) * v) + Sides.price m a * r)
      = d * c * ((a:ℝ)*v + r) := by rw [hcdef]; ring
    _ ≤ d * c * (((a:ℝ)+1)*(v+r)) := mul_le_mul_of_nonneg_left hs (mul_nonneg hd hc0)
    _ = d * (c * ((a:ℝ)+1)) * (v+r) := by ring
    _ ≤ d * Sides.price m k * (v+r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hd) (add_nonneg hv hr)
    _ ≤ Sides.price m k * d * L * (v + r) := by
        have := mul_nonneg (mul_nonneg hd hpk.le) (add_nonneg hv hr)
        nlinarith

private theorem absorb_two (m h l a k : ℕ) (hh : h ≤ m + 2) (hl : l ≤ 9) (hk : 2*a+30 ≤ k)
    {d L v r : ℝ} (hd : 0 ≤ d) (hL : 1 ≤ L) (_hv : 0 ≤ v) (hr : 0 ≤ r) :
    6 * d * (((h+1)*(h+1)*l : ℕ) : ℝ) * ((a:ℝ) * v * ((a:ℝ) * v) + (a:ℝ) * r) ≤
      Sides.price m k * d * L * (v^2 + r) := by
  have hMarks : Sides.Small m 3 ((h + 1 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hAux : Sides.Small m 9 (l : ℝ) := Sides.Small.of_nat (by omega)
  have hSix : Sides.Small m 6 ((6 : ℕ) : ℝ) := Sides.Small.of_nat (by omega)
  have hScale : Sides.Small m (a+1) ((a : ℝ)+1) := by
    exact_mod_cast (Sides.Small.of_nat (d := m) (A := a+1)
      (Nat.le_mul_of_pos_right (a+1) (Nat.succ_pos m)))
  have hCoeff := ((((hSix.mul hMarks).mul hMarks).mul hAux).mul hScale).mul hScale
  have hRate : Sides.price m (6+3+3+9+(a+1)+(a+1)) ≤ Sides.price m k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hc := hCoeff.2.trans hRate
  have hpk := Sides.price_pos m k
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hs : (a:ℝ) * v * ((a:ℝ) * v) + (a:ℝ) * r ≤ (((a:ℝ)+1)*((a:ℝ)+1)) * (v^2 + r) := by
    nlinarith [mul_nonneg ha hr, mul_nonneg (mul_nonneg ha ha) hr, sq_nonneg v,
      mul_nonneg ha (sq_nonneg v)]
  push_cast at hc ⊢
  set c := 6 * ((h:ℝ)+1) * ((h:ℝ)+1) * (l:ℝ) with hcdef
  have hc0 : 0 ≤ c := by positivity
  calc 6 * d * (((h:ℝ)+1)*((h:ℝ)+1)*(l:ℝ)) * ((a:ℝ) * v * ((a:ℝ) * v) + (a:ℝ) * r)
      = d * c * ((a:ℝ) * v * ((a:ℝ) * v) + (a:ℝ) * r) := by rw [hcdef]; ring
    _ ≤ d * c * ((((a:ℝ)+1)*((a:ℝ)+1)) * (v^2 + r)) :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg hd hc0)
    _ = d * (c * ((a:ℝ)+1) * ((a:ℝ)+1)) * (v^2+r) := by ring
    _ ≤ d * Sides.price m k * (v^2+r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hd) (by positivity)
    _ ≤ Sides.price m k * d * L * (v^2 + r) := by
        have := mul_nonneg (mul_nonneg hd hpk.le) (add_nonneg (sq_nonneg v) hr)
        nlinarith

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

private theorem mark_frame (u : ShortRun x Z) (hu : u.Valid) (w : Word) (hw : w.length ≤ x.d)
    (hM : u.Marks w) (hS : u.Stage w) (b : Bool) :
    ∀ᵐ z ∂u.χ, ∀ i, (runMark u w b i z : ℝ) ≤ (u.p w.length true z : ℝ) ∧
      (u.p w.length true z : ℝ) - (runMark u w b i z : ℝ) ≤ Real.sqrt x.r := by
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
  intro i
  have hUpper : (runMark u w b i z : ℝ) ≤ (u.p w.length true z : ℝ) := by
    cases i with
    | none =>
      cases b
      · exact hSides.le
      · exact le_rfl
    | some i => exact ((hPast i).trans (hBase.trans hSides).le)
  have hLower : (u.p w.length true z : ℝ) - (runMark u w b i z : ℝ) ≤ R := by
    cases i with
    | none =>
      cases b
      · have hi : (u.past w z i₀ : ℝ) ≤ (u.p w.length false z : ℝ) := hi₀ ▸ hBase.le
        exact (sub_le_sub_left hi _).trans (hSpan i₀).2
      · change (u.p w.length true z : ℝ) - u.p w.length true z ≤ R
        rw [sub_self]
        exact hRnonneg
    | some i => exact (hSpan i).2
  exact ⟨hUpper, hLower.trans hR⟩

private theorem run_cost (u : ShortRun x Z) (hu : u.Valid) (w : Word) (hw : w.length ≤ x.d)
    (hM : u.Marks w) (hS : u.Stage w) (hBoth : u.BothMass w) (b : Bool)
    (L : List Level) (hL : L.Nodup) (hL0 : (0 : Level) ∉ L) (q : Level) (hq : q ∈ L)
    (o : Option Level) (hoL : ∀ t ∈ o, t ∈ L) (hoq : ∀ t ∈ o, t ≠ q)
    (env : Level → Level → Level → Level → ℝ) (henv : ∀ a p ql rl, 0 ≤ env a p ql rl)
    {Benv : ℝ} (hbenv : ∀ a p ql rl, env a p ql rl ≤ Benv)
    (hsplit : ∀ a p ql s, env a p ql s ≤ env a p ql 0 + env a s ql 0)
    {α β Vb : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hVi : Integrable (replicaVariance x.D) (freeMeasure x.D))
    (hVb : ∫ r, replicaVariance x.D r ∂freeMeasure x.D ≤ Vb)
    (hFar : ∀ i (p : Z → Level),
      (∀ᵐ z ∂u.χ, |(p z : ℝ) - runMark u w b i z| ≤ Real.sqrt x.r) → ∀ ql rl,
      Moving.Majorant u.χ (fun z => env (runMark u w b i z) (p z) ql rl)
        (α * replicaVariance x.D ql + β))
    (F : Z → Times → ℝ) (P : Z × Times → ℝ) (hPm : Measurable P) {CP : ℝ} (hCP : 0 ≤ CP)
    (hPb : ∀ p, P p ∈ Icc 0 CP)
    (hPF : ∀ᵐ z ∂u.χ, ∀ σ, P (z, σ) = F z σ)
    (hbound : ∀ᵐ z ∂u.χ, ∀ σ, good L (runMark u w b) z σ →
      F z σ ≤ ∑ I : Idx (u.len w) L,
        env (runMark u w b I.1 z) (runMark u w b I.2.1 z) (σ q) (σ I.2.2)) :
    u.Cost (fun z => integrateSlots (freeMeasure x.D) (fun σ => u.Weight w o z σ * F z σ) L id)
      (6 * x.density * Fintype.card (Idx (u.len w) L) * (α * Vb + β)) := by
  let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  have hν1 := freeReal_mass x.D (ν := freeMeasure x.D) le_rfl
  have hνa := actualFree_atomless x.geometry.2.1 x.geometry.2.2.1
  have hRead := local_marginals u hu w hM hS b
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hρ : 0 ≤ Real.sqrt x.r := Real.sqrt_nonneg _
  have hFr := mark_frame u hu w hw hM hS b
  have hFr' := mark_frame u hu w hw hM hS false
  have hreach (i p : Option (Fin (u.len w))) :
      ∀ᵐ z ∂u.χ, |(runMark u w b p z : ℝ) - runMark u w b i z| ≤ Real.sqrt x.r := by
    filter_upwards [hFr] with z hz
    exact abs_le.mpr ⟨by linarith [(hz i).1, (hz p).2], by linarith [(hz p).1, (hz i).2]⟩
  have hwin : ∀ᵐ z ∂u.χ, ∀ y ∈ Icc (u.p w.length false z) (u.p w.length true z), ∀ i,
      |(y : ℝ) - runMark u w b i z| ≤ Real.sqrt x.r := by
    filter_upwards [hFr, hFr'] with z hz hz'
    intro y hy i
    have h0 : (u.p w.length true z : ℝ) - (u.p w.length false z : ℝ) ≤ Real.sqrt x.r :=
      (hz' none).2
    have hy1 : (u.p w.length false z : ℝ) ≤ (y : ℝ) := hy.1
    have hy2 : (y : ℝ) ≤ (u.p w.length true z : ℝ) := hy.2
    exact abs_le.mpr ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩

  have hδi := hBoth.1
  let g := hδi.aestronglyMeasurable.aemeasurable.mk _
  have hgm : Measurable g := hδi.aestronglyMeasurable.aemeasurable.measurable_mk
  have hge := hδi.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hs0 : 0 < upperShift x.r x.A w.length := upperShift_pos hr hA _
  let dd (z : Z) : ℝ := max 0 (min (g z) (upperShift x.r x.A w.length)⁻¹)
  have hddm : Measurable dd := measurable_const.max (hgm.min measurable_const)
  have hdd0 (z : Z) : 0 ≤ dd z := le_max_left _ _
  have hddb (z : Z) : dd z ≤ (upperShift x.r x.A w.length)⁻¹ :=
    max_le (inv_nonneg.mpr hs0.le) (min_le_right _ _)
  have hdde : ∀ᵐ z ∂u.χ, dd z = (u.δ w.length z)⁻¹ := by
    filter_upwards [hge, hS.2.2] with z hz hs
    have hδ : upperShift x.r x.A w.length ≤ u.δ w.length z := hs.1
    have hpos : 0 < u.δ w.length z := hs0.trans_le hδ
    have hinv : (u.δ w.length z)⁻¹ ≤ (upperShift x.r x.A w.length)⁻¹ := inv_anti₀ hs0 hδ
    have hz' : g z = (u.δ w.length z)⁻¹ := hz.symm
    change max 0 (min (g z) (upperShift x.r x.A w.length)⁻¹) = _
    rw [hz', min_eq_left hinv, max_eq_right (inv_nonneg.mpr hpos.le)]
  have hmass : ∀ᵐ z ∂u.χ, (freeMeasure x.D).real (Icc (u.p w.length false z)
      (u.p w.length true z)) * dd z ≤ 2 * x.density := by
    filter_upwards [hBoth.2.1, hdde] with z hz hd
    rw [hd, ← div_eq_mul_inv]
    exact hz
  have hκ : 0 ≤ x.density := by
    unfold ShortCase.density upperSlope
    exact mul_nonneg (Real.rpow_nonneg hA.le _) (Real.sqrt_nonneg _)
  have hG : ∀ᵐ z ∂u.χ, ∀ σ, u.Weight w o z σ * F z σ =
      wt o x.density (u.p w.length false) (u.p w.length true) dd z σ * P (z, σ) := by
    filter_upwards [hdde, hPF] with z hd hp
    intro σ
    rw [hp σ]
    cases o with
    | none => rfl
    | some t =>
      change (if σ t ∈ u.window w z then (u.δ w.length z)⁻¹ else 0) * F z σ =
        (if σ t ∈ Icc (u.p w.length false z) (u.p w.length true z) then dd z else 0) * F z σ
      rw [hd]
  have hbound' : ∀ᵐ z ∂u.χ, ∀ σ, good L (runMark u w b) z σ →
      P (z, σ) ≤ ∑ I : Idx (u.len w) L,
        env (runMark u w b I.1 z) (runMark u w b I.2.1 z) (σ q) (σ I.2.2) := by
    filter_upwards [hbound, hPF] with z hz hp σ hg
    rw [hp σ]
    exact hz σ hg
  exact core_cost hν1 hνa L hL hL0 q hq o hoL hoq (runMark u w b) (fun i => (hRead i).1) env henv
    hbenv hsplit (replicaVariance x.D) hVi (fun ql => replicaVariance_nonneg _ _) hα hβ hρ hVb
    hFar hreach (u.p w.length false) (u.p w.length true) (hS.1 false).1 (hS.1 true).1 hwin hκ dd
    hddm hdd0 hddb hmass P hPm hCP hPb hbound' (fun z σ => u.Weight w o z σ * F z σ) hG

private theorem env_split (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (w : ℝ) (m j : ℕ)
    (a p q s : Level) :
    farEnvelope D hρ w m j a p q s ≤ farEnvelope D hρ w m j a p q 0 + farEnvelope D hρ w m j a s q 0 := by
  have h₀ := optionalMoment_nonneg D hN hρ w m j a q none
  have h₁ := optionalMoment_nonneg D hN hρ w m j a q (some a)
  have h₂ := optionalMoment_nonneg D hN hρ w m j a q (some p)
  have h₃ := optionalMoment_nonneg D hN hρ w m j a q (some q)
  have h₄ := optionalMoment_nonneg D hN hρ w m j a q (some 0)
  have h₅ := optionalMoment_nonneg D hN hρ w m j a q (some s)
  dsimp only [optionalMoment, Option.elim] at h₀ h₁ h₂ h₃ h₄ h₅
  unfold farEnvelope
  linarith

omit [MeasurableSpace Z] in
private theorem cross_rep (f : ShortFrame x) {h a : ℕ} (c : ShortPanel h a) (R : ShortRoute h)
    (t : Z → JointTimes h) (i : Option (Fin h)) (j e : ℕ) (z : Z) (σ : Times) :
    maskedProduct f c R t j e (fun p ω =>
      overlap x.D.N (ω (.inl (i, false))) (ω (.inl (i, true))) -
        expectedSelfOverlap x.D (ShortPanel.localMark (t p.1) i)) (z, σ) =
      c.cross f R (t z) σ i j e := by
  unfold maskedProduct ShortPanel.cross
  rfl

private theorem cross_pruned (prune : ShortPruneStatement) (f : ShortFrame x) {h : ℕ}
    (c : ShortPanel h 2) (R : ShortRoute h) (hR : R ∈ c.rs) (hLive : c.live R)
    (j : ℕ) (hch : c.charged R j) (e : ℕ) (he : 2 ≤ e) (t : JointTimes h)
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) (i : Option (Fin h)) (σ : Times)
    (hg0 : σ 0 = 0) (hg : ∀ y ∈ R.freeSlots, ∀ l, σ y ≠ ShortPanel.localMark t l) :
    ∃ l : Option (Fin h), ∃ r ∈ 0 :: R.freeSlots,
      c.cross f R t σ i j e ≤ farEnvelope x.D f.ht.1 x.W e 2 (ShortPanel.localMark t i)
        (ShortPanel.localMark t l) (σ (R.tree.sharedLevel (mark j false) (mark j true))) (σ r) := by
  have hav : ∀ y ∈ R.freeSlots, σ y ∉ List.ofFn t.1 ++ [t.2] := fun y hy hmem => by
    obtain ⟨l, hl⟩ := (mem_prescribed _ _).mp hmem
    exact hg y hy l hl
  obtain ⟨p, r, ⟨hp, hr⟩, hB⟩ := (prune f c R hR hLive j hch e he t ht σ hg0 hav).1 i
  obtain ⟨l, rfl⟩ := (mem_prescribed t p).mp hp
  exact ⟨l, r, hr, hB⟩

private theorem pruned_sum (prune : ShortPruneStatement) (f : ShortFrame x) {h : ℕ}
    (c : ShortPanel h 2) (R : ShortRoute h) (hR : R ∈ c.rs) (hLive : c.live R)
    (j : ℕ) (hch : c.charged R j) (e : ℕ) (he : 2 ≤ e) (hN : 2 ≤ x.D.N) (t : JointTimes h)
    (ht : t ∈ jointDomain x.D h (· ≤ ·)) (i : Option (Fin h)) (σ : Times)
    (hg0 : σ 0 = 0) (hg : ∀ y ∈ R.freeSlots, ∀ l, σ y ≠ ShortPanel.localMark t l) :
    c.cross f R t σ i j e ≤ ∑ I : Idx h R.freeSlots,
      farEnvelope x.D f.ht.1 x.W e 2 (ShortPanel.localMark t I.1) (ShortPanel.localMark t I.2.1)
        (σ (R.tree.sharedLevel (mark j false) (mark j true))) (σ I.2.2) := by
  obtain ⟨l, r, hr, hB⟩ := cross_pruned prune f c R hR hLive j hch e he t ht i σ hg0 hg
  set F : Idx h R.freeSlots → ℝ := fun I =>
      farEnvelope x.D f.ht.1 x.W e 2 (ShortPanel.localMark t I.1) (ShortPanel.localMark t I.2.1)
        (σ (R.tree.sharedLevel (mark j false) (mark j true))) (σ I.2.2) with hF
  have hF0 : ∀ I ∈ (Finset.univ : Finset (Idx h R.freeSlots)), 0 ≤ F I :=
    fun I _ => farEnvelope_nonneg x.D hN f.ht.1 _ _ _ _ _ _ _
  have hle := Finset.single_le_sum hF0 (Finset.mem_univ ((i, l, ⟨r, List.mem_toFinset.mpr hr⟩) :
    Idx h R.freeSlots))
  exact hB.trans hle

private theorem prune_rep (prune : ShortPruneStatement) (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : Word) (hM : u.Marks w) (hS : u.Stage w)
    (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs) (hLive : c.live R)
    (j : ℕ) (hch : c.charged R j) (e : ℕ) (he : 2 ≤ e) (b : Bool) (i : Option (Fin (u.len w))) :
    ∃ (P : Z × Times → ℝ) (C : ℝ), 0 ≤ C ∧ Measurable P ∧ (∀ p, P p ∈ Icc 0 C) ∧
      (∀ᵐ z ∂u.χ, ∀ σ, P (z, σ) = c.cross f R (u.upper w b z) σ i j e) ∧
      (∀ᵐ z ∂u.χ, ∀ σ, good R.freeSlots (runMark u w b) z σ →
        c.cross f R (u.upper w b z) σ i j e ≤ ∑ I : Idx (u.len w) R.freeSlots,
          farEnvelope x.D f.ht.1 x.W e 2 (runMark u w b I.1 z) (runMark u w b I.2.1 z)
            (σ (R.tree.sharedLevel (mark j false) (mark j true))) (σ I.2.2)) := by
  have hN : 2 ≤ x.D.N := by
    have hSize := f.size
    have hPositive := f.hm
    omega
  have ht (i : Option (Fin (u.len w))) :
      Measurable (fun z => ShortPanel.localMark (u.upper w b z) i) :=
    (local_marginals u hu w hM hS b i).1
  obtain ⟨P, C, hC, hPm, hPb, hPe⟩ := product_representative f c R hR (u.upper w b) ht j e
    (fun p ω => overlap x.D.N (ω (.inl (i, false))) (ω (.inl (i, true))) -
      expectedSelfOverlap x.D (ShortPanel.localMark (u.upper w b p.1) i))
    (fun ω => measurable_const.sub ((measurable_center x.D).comp ((ht i).comp measurable_fst)))
    (fun p ω => centered_bound x.D _ _ _)
  have hDom : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hS.2.2.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  refine ⟨P, C, hC, hPm, hPb, hDom.mono fun z hz σ =>
    (hPe z hz.1 σ).trans (cross_rep f c R (u.upper w b) i j e z σ), ?_⟩
  filter_upwards [hDom] with z hz σ hg
  exact pruned_sum prune f c R hR hLive j hch e he hN (u.upper w b z) hz i σ hg.1 hg.2

private theorem run_cross_norm (prune : ShortPruneStatement) (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : Word) (hw : w.length ≤ x.d) (A k : ℕ) (hk : 2*A+30 ≤ k)
    (hLocal : u.Local f w A) (hBoth : u.BothMass w) (hSupport : x.Support Z A) :
    u.CrossNorm f w k := by
  obtain ⟨hM, hS, _⟩ := hLocal
  intro c R hoff o hallow j _ hnear b i
  obtain ⟨hR, hOff⟩ := hoff
  have hLive : c.live R := fun m hm => (hOff m hm).1
  have hch : c.charged R j := not_not.mp (not_or.mp hnear).1
  have hqo : R.tree.sharedLevel (mark j false) (mark j true) ∉ o := (not_or.mp hnear).2
  have hN : 2 ≤ x.D.N := by
    have hSize := f.size
    have hPositive := f.hm
    omega
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨hL, h0, hLen⟩ := free_slots_data c R hR (by norm_num)
  have hq : R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots := hch.2
  have hoq : ∀ t ∈ o, t ≠ R.tree.sharedLevel (mark j false) (mark j true) :=
    fun t ht he => hqo (he ▸ ht)
  have hRead := local_marginals u hu w hM hS b
  have hA : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
  have hr12 : 0 ≤ x.r^12 := by have := radius_pos x.D.positiveSize; positivity
  have hstar : 0 ≤ x.star^2 := sq_nonneg _
  have hL1 : 1 ≤ u.depthLoss w := by
    unfold ShortRun.depthLoss
    have h1 := Real.log_nonneg x.one
    have h2 : 0 ≤ Real.log ((u.j:ℝ)+1) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) u.j; linarith)
    have h3 : (0:ℝ) ≤ (w.length:ℝ) := Nat.cast_nonneg _
    linarith
  have hκ : 0 ≤ x.density := by
    unfold ShortCase.density upperSlope
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans x.one) _) (Real.sqrt_nonneg _)
  have hseed : u.seed ≤ 2 := by
    change (if u.mixed then 2 else 1) ≤ 2
    split <;> decide
  have hLen' : u.len w ≤ w.length + 2 := Nat.add_le_add_left hseed _
  let cuts := (0 :: R.freeSlots).toFinset
  have hcuts : cuts.card ≤ 9 :=
    (List.toFinset_card_le _).trans (by simp only [List.length_cons]; omega)
  have hCard : Fintype.card (Idx (u.len w) R.freeSlots) = (u.len w+1)*(u.len w+1)*cuts.card := by
    simp [Idx, cuts, Fintype.card_prod, Fintype.card_option, mul_assoc]
  constructor
  · intro e he heven heMax
    obtain ⟨P, C, hC, hPm, hPb, hPF, hbound⟩ := prune_rep prune u hu f w hM hS c R hR hLive j hch
      e he b i
    have hc := run_cost u hu w hw hM hS hBoth b R.freeSlots hL h0 _ hq o hallow hoq
      (fun a p ql rl => farEnvelope x.D f.ht.1 x.W e 2 a p ql rl)
      (fun _ _ _ _ => farEnvelope_nonneg x.D hN f.ht.1 _ _ _ _ _ _ _)
      (fun _ _ _ _ => farEnvelope_bound x.D hN f.ht.1 _ _ _ _ _ _ _)
      (fun _ _ _ _ => env_split x.D hN f.ht.1 _ _ _ _ _ _ _)
      (α := Sides.price w.length A) (β := Sides.price w.length A * x.r^12)
      (Sides.price_pos _ _).le (mul_nonneg (Sides.price_pos _ _).le hr12)
      hSupport.1.1 (Vb := (A:ℝ) * x.star^2) hSupport.1.2
      (fun i p hp ql rl => ((hSupport.2.2 u.χ (runMark u w b i) (hRead i).1 (hRead i).2
        w.length hw e he heven heMax ql rl p hp).1).enlarge (le_of_eq (by ring)))
      (fun z σ => u.distant f w c R i j e b z σ) P hPm hC hPb hPF hbound
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [hCard]
    exact absorb_one w.length (u.len w) cuts.card A k hLen' hcuts hk hκ hL1 hstar hr12
  · obtain ⟨P, C, hC, hPm, hPb, hPF, hbound⟩ := prune_rep prune u hu f w hM hS c R hR hLive j hch
      2 le_rfl b i
    have hW : 0 ≤ x.W^2 := sq_nonneg _
    have heMax : 2 ≤ 8*(w.length+3) := by omega
    have hc := run_cost u hu w hw hM hS hBoth b R.freeSlots hL h0 _ hq o hallow hoq
      (fun a p ql rl => x.W^2 * farEnvelope x.D f.ht.1 x.W 2 2 a p ql rl)
      (fun _ _ _ _ => mul_nonneg hW (farEnvelope_nonneg x.D hN f.ht.1 _ _ _ _ _ _ _))
      (fun _ _ _ _ => mul_le_mul_of_nonneg_left (farEnvelope_bound x.D hN f.ht.1 _ _ _ _ _ _ _) hW)
      (fun _ _ _ _ => (mul_le_mul_of_nonneg_left (env_split x.D hN f.ht.1 _ _ _ _ _ _ _) hW).trans_eq
        (mul_add _ _ _))
      (α := (A:ℝ) * x.star^2) (β := (A:ℝ) * x.r^12)
      (mul_nonneg hA hstar) (mul_nonneg hA hr12)
      hSupport.1.1 (Vb := (A:ℝ) * x.star^2) hSupport.1.2
      (fun i p hp ql rl => (((hSupport.2.2 u.χ (runMark u w b i) (hRead i).1 (hRead i).2
        w.length hw 2 le_rfl even_two heMax ql rl p hp).2 rfl).enlarge (le_of_eq (by ring))))
      (fun z σ => x.W^2 * u.distant f w c R i j 2 b z σ) (fun p => x.W^2 * P p)
      (measurable_const.mul hPm) (mul_nonneg hW hC)
      (fun p => ⟨mul_nonneg hW (hPb p).1, mul_le_mul_of_nonneg_left (hPb p).2 hW⟩)
      (hPF.mono fun z hz σ => by simp only [hz σ]; rfl)
      (hbound.mono fun z hz σ hg => (mul_le_mul_of_nonneg_left (hz σ hg) hW).trans_eq
        (Finset.mul_sum _ _ _))
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [hCard, show x.star^4 = (x.star^2)^2 by ring]
    exact absorb_two w.length (u.len w) cuts.card A k hLen' hcuts hk hκ hL1 hstar hr12

end Run

public theorem ShortCrossNorm : SKSharp.ShortCrossNormStatement := by
  intro prune Z _ s A
  filter_upwards [eventually_ge_atTop (2*A+30)] with k hk
  exact .of_forall fun n x _ u hu f w hw h =>
    run_cross_norm prune u hu f w hw A k hk h.1 h.2.1 h.2.2

end
end SKSharp.Short.Proofs
