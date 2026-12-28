module
public import SX.Short.Statements.Higher
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatCubicFluctuationLaw
import HeatFarFubini
import HeatTwoMovementMeas
import HeatTwoPanelResidual
import PlacementMultiplicity
import PlacementWeight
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

section Named

variable {n : ℕ} {X : Type} (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure) (s : ℝ)

private theorem endpoint_named (T : CompactTree X) (ho : Deletion.Ordered 0 T)
    (g : (X → Configuration n) → ℝ) :
    endpointValue D μ s id (fun S _ ω => g (readName S ω)) T = T.namedEval D μ s g := by
  let S := (shapeOf T).1
  let q := (shapeOf T).2
  change (∫ ω, g (readName S ω) ∂spinLaw D μ s S (mapClocks id S (CompactShape.clip 0 S q))) =
      ∫ ω, g (readName S ω) ∂spinLaw D μ s S q
  have he : CompactShape.clip 0 S q = q := CompactShape.clip_eq _ _ _ (Sites.forward 0 _ ho)
  rw [he, mapClocks_id]

private theorem endpoint_measurable {Y : Type} [MeasurableSpace Y] (T : CompactTree X)
    (γ : Y → Times) (hγ : Measurable γ)
    (Φ : Y → (X → Configuration n) → ℝ) (hΦ : ∀ ω, Measurable fun y => Φ y ω) :
    Measurable fun y =>
      endpointValue D μ s id (fun S _ ω => Φ y (readName S ω)) (T.retimeClocks (γ y)) := by
  have hF := times_family_eval
    (fun y T' => endpointValue D μ s id (fun S _ ω => Φ y (readName S ω)) T')
    (endpointValue_family_measurable D μ s (fun y => fun S _ ω => Φ y (readName S ω))
      (fun _ ω => (hΦ _).comp measurable_fst)) T
  exact hF.comp (measurable_id.prodMk hγ)

private theorem named_abs_le (T : CompactTree X) (f g₁ g₂ : (X → Configuration n) → ℝ)
    (h : ∀ ω, |f ω| ≤ g₁ ω + g₂ ω) :
    |T.namedEval D μ s f| ≤ T.namedEval D μ s g₁ + T.namedEval D μ s g₂ := by
  let S := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := outcomeFintype (S := Configuration n) S
  let _ := outcomeSingleton (S := Configuration n) S
  let _ := spinLaw_probability D μ s S q
  change |∫ ω, f (readName S ω) ∂spinLaw D μ s S q| ≤
    (∫ ω, g₁ (readName S ω) ∂spinLaw D μ s S q) + ∫ ω, g₂ (readName S ω) ∂spinLaw D μ s S q
  rw [← integral_add Integrable.of_finite Integrable.of_finite]
  exact abs_integral_le_integral_abs.trans
    (integral_mono Integrable.of_finite.abs Integrable.of_finite fun ω => h _)

private theorem named_abs_le_const (T : CompactTree X) (f : (X → Configuration n) → ℝ)
    {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : |T.namedEval D μ s f| ≤ C := by
  let S := (shapeOf T).1
  let q := (shapeOf T).2
  let _ := spinLaw_probability D μ s S q
  change |∫ ω, f (readName S ω) ∂spinLaw D μ s S q| ≤ C
  rw [← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := spinLaw D μ s S q)
    (f := fun ω => f (readName S ω)) (C := C)
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h _)
  rwa [probReal_univ, mul_one] at hb

end Named

private def pj (i : ℕ) : ℕ := if i = 0 then 1 else 0
private def pk (i : ℕ) : ℕ := if i = 2 then 1 else 2

private theorem pj_mem {a i : ℕ} (ha : a ∈ Finset.Icc 3 4) :
    pj i ∈ Finset.range a := by
  have := (Finset.mem_Icc.mp ha).1
  unfold pj; split_ifs <;> simp <;> omega

private theorem pk_mem {a i : ℕ} (ha : a ∈ Finset.Icc 3 4) :
    pk i ∈ Finset.range a := by
  have := (Finset.mem_Icc.mp ha).1
  unfold pk; split_ifs <;> simp <;> omega

private theorem pj_ne (i : ℕ) : i ≠ pj i := by unfold pj; split_ifs <;> omega
private theorem pk_ne (i : ℕ) : i ≠ pk i := by unfold pk; split_ifs <;> omega

private theorem prod_split {a i : ℕ} (ha : a ∈ Finset.Icc 3 4) (hi : i < a) (x : ℕ → ℝ)
    (hx : ∀ l, |x l| ≤ 2) :
    |∏ l ∈ Finset.range a, x l| ≤ |x i| * ((x (pj i))^2 + (x (pk i))^2) := by
  have h3 : 0 ≤ 2 - |x 3| := by linarith [hx 3]
  have q01 := two_mul_le_add_sq |x 0| |x 1|
  have q02 := two_mul_le_add_sq |x 0| |x 2|
  have q12 := two_mul_le_add_sq |x 1| |x 2|
  simp only [sq_abs] at q01 q02 q12
  have a0 := abs_nonneg (x 0)
  have a1 := abs_nonneg (x 1)
  have a2 := abs_nonneg (x 2)
  have a3 := abs_nonneg (x 3)
  obtain ⟨ha3, ha4⟩ := Finset.mem_Icc.mp ha
  interval_cases a <;> interval_cases i <;>
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, abs_mul, pj, pk] <;>
    norm_num
  · nlinarith [mul_le_mul_of_nonneg_left q12 a0]
  · nlinarith [mul_le_mul_of_nonneg_left q02 a1]
  · nlinarith [mul_le_mul_of_nonneg_left q01 a2]
  · nlinarith [mul_le_mul_of_nonneg_left q12 a0, mul_nonneg (mul_nonneg (mul_nonneg a0 a1) a2) h3]
  · nlinarith [mul_le_mul_of_nonneg_left q02 a1, mul_nonneg (mul_nonneg (mul_nonneg a0 a1) a2) h3]
  · nlinarith [mul_le_mul_of_nonneg_left q01 a2, mul_nonneg (mul_nonneg (mul_nonneg a0 a1) a2) h3]
  · have h1 : 0 ≤ 2 - |x 1| := by linarith [hx 1]
    nlinarith [mul_le_mul_of_nonneg_left q02 a3, mul_nonneg (mul_nonneg (mul_nonneg a0 a2) a3) h1]

private theorem measurable_version_aux {Z Y : Type} [MeasurableSpace Z] [Countable Y]
    (χ : Measure Z) (G : Z → Y → ℝ) (hG : ∀ y, AEStronglyMeasurable (fun z => G z y) χ) :
    ∃ G' : Z → Y → ℝ, (∀ y, Measurable fun z => G' z y) ∧ ∀ᵐ z ∂χ, G' z = G z := by
  refine ⟨fun z y => (hG y).mk _ z, fun y => (hG y).stronglyMeasurable_mk.measurable, ?_⟩
  have h := ae_all_iff.2 (fun y => (hG y).ae_eq_mk.symm)
  exact h.mono fun z hz => funext hz

private theorem measurable_version {Z : Type} [MeasurableSpace Z] {h N : ℕ}
    (χ : Measure Z) (G : Z → JointTest h N) (hG : ∀ y, AEStronglyMeasurable (fun z => G z y) χ) :
    ∃ G' : Z → JointTest h N, (∀ y, Measurable fun z => G' z y) ∧ ∀ᵐ z ∂χ, G' z = G z := by
  have : Finite (JointName h → Configuration N) := Pi.finite
  exact measurable_version_aux χ G hG

private theorem slots_section {Z : Type} [MeasurableSpace Z] (ν : Measure ClockLevel)
    [IsFiniteMeasure ν] (L : List ClockLevel) (F : Z × Times → ℝ) (hF : Measurable F) :
    Measurable fun z => integrateSlots ν (fun σ => F (z, σ)) L id :=
  (measurable_integrateSlots_family ν L F hF).comp (measurable_id.prodMk measurable_const)

section Panel

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x) {h a : ℕ}
  (c : ShortPanel h a) (R : ShortRoute h)

private def ch (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ) (σ : Times) : ℝ :=
  let T := c.tree R t σ
  if c.legal R t σ then T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (fun y => |G (old y)| * |markedFluctuation x.D i T y| *
      (markedFluctuation x.D j T y)^2) else 0

private theorem coeff_illegal (t : JointTimes h) (σ : Times) (hl : ¬c.legal R t σ) :
    c.coeff f R t σ = 0 := by
  unfold ShortPanel.coeff
  simp [Route.factor_eq, show ¬R.allowed (c.clock t σ) from hl]

private theorem point_bound (ha : a ∈ Finset.Icc 3 4) {i : ℕ} (hi : i < a) {K : ℝ}
    (hK : ∀ t σ, |c.coeff f R t σ| ≤ K) (t : JointTimes h) (G : JointTest h x.D.N)
    (σ : Times) :
    |c.coeff f R t σ * c.phys f R t G σ| ≤
      K * (ch f c R t G i (pj i) σ + ch f c R t G i (pk i) σ) := by
  by_cases hl : c.legal R t σ
  · simp only [ch, hl, ↓reduceIte]
    rw [abs_mul]
    refine mul_le_mul (hK t σ) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hK t σ))
    unfold ShortPanel.phys productMoment
    apply named_abs_le
    intro ω
    rw [abs_mul]
    have hp := prod_split ha hi (fun l => markedFluctuation x.D l (c.tree R t σ) ω)
      (fun l => markedFluctuation_abs_le_two x.D _ l ω)
    have := mul_le_mul_of_nonneg_left hp (abs_nonneg (G (old ω)))
    refine this.trans (le_of_eq ?_)
    ring
  · simp only [ch, hl, ↓reduceIte, coeff_illegal f c R t σ hl, zero_mul, abs_zero, add_zero,
      mul_zero, le_refl]

private theorem measurable_clock_at (t : JointTimes h) :
    Measurable (fun σ : Times => c.clock t σ) :=
  (measurable_clock (Z := Unit) c (fun _ => t) (fun _ => measurable_const)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

private theorem charge_regular (hR : R ∈ c.rs) (t : JointTimes h)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (G : JointTest h x.D.N) (i j : ℕ) :
    Regular (fun σ => ch f c R t G i j σ) := by
  let γ := fun σ : Times => c.clock t σ
  have hγ : Measurable γ := measurable_clock_at c t
  have hγ1 (σ : Times) : γ σ 1 = 1 := clock_top c t σ
  let Dc := trialCompleted x.D f.ht.1
  let Φj (σ : Times) (ω : Name (JointName h) → Configuration x.D.N) :=
    |G (old ω)| * |markedFluctuation x.D i (R.tree.retimeClocks (γ σ)) ω| *
      (markedFluctuation x.D j (R.tree.retimeClocks (γ σ)) ω)^2
  have hΦj (ω) : Measurable fun σ => Φj σ ω :=
    (measurable_const.mul (measurable_marked x.D R.tree γ hγ hγ1 i ω).abs).mul
      ((measurable_marked x.D R.tree γ hγ hγ1 j ω).pow_const 2)
  have hEj := endpoint_measurable Dc x.D.profile.val x.D.s R.tree γ hγ Φj hΦj
  have hlegal : MeasurableSet {σ : Times | c.legal R t σ} :=
    (measurable_allowed R).preimage hγ
  have heq : (fun σ => ch f c R t G i j σ) = fun σ => if c.legal R t σ then
      endpointValue Dc x.D.profile.val x.D.s id (fun S _ ω => Φj σ (readName S ω))
        (R.tree.retimeClocks (γ σ)) else 0 := by
    funext σ
    unfold ch
    dsimp only
    split_ifs with hl
    · exact (endpoint_named Dc x.D.profile.val x.D.s _ (panel_ordered c R hR t σ ht hl) _).symm
    · rfl
  let Mz := ∑ y, |G y|
  have hMz (y) : |G y| ≤ Mz :=
    Finset.single_le_sum (f := fun y => |G y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)
  have hM0 : 0 ≤ Mz := (abs_nonneg _).trans (hMz (fun _ => fun _ => false))
  refine ⟨heq ▸ Measurable.ite hlegal hEj measurable_const, Mz * 2 * 2^2, by positivity,
    fun σ => ?_⟩
  rw [Real.norm_eq_abs]
  unfold ch
  dsimp only
  split_ifs with hl
  · apply named_abs_le_const
    intro ω
    rw [abs_mul, abs_mul, abs_abs, abs_abs, abs_pow]
    have h1 := markedFluctuation_abs_le_two x.D (c.tree R t σ) i ω
    have h2 := markedFluctuation_abs_le_two x.D (c.tree R t σ) j ω
    have h2' : |markedFluctuation x.D j (c.tree R t σ) ω|^2 ≤ 2^2 :=
      pow_le_pow_left₀ (abs_nonneg _) h2 2
    exact mul_le_mul (mul_le_mul (hMz _) h1 (abs_nonneg _) hM0) h2' (by positivity)
      (by positivity)
  · rw [abs_zero]; positivity

private theorem term_bound (ha : a ∈ Finset.Icc 3 4) (hR : R ∈ c.rs) {i : ℕ} (hi : i < a)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ t σ, |c.coeff f R t σ| ≤ K) (t : JointTimes h)
    (ht : (prescribed t).Pairwise (· ≤ ·)) (G : JointTest h x.D.N) :
    let _ : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
    |c.term f R t G| ≤ K *
      (|integrateSlots (freeMeasure x.D) (fun σ => ch f c R t G i (pj i) σ) R.freeSlots id| +
       |integrateSlots (freeMeasure x.D) (fun σ => ch f c R t G i (pk i) σ) R.freeSlots id|) := by
  intro _
  let ν := freeMeasure x.D
  have hRj := charge_regular f c R hR t ht G i (pj i)
  have hRk := charge_regular f c R hR t ht G i (pk i)
  have hstep := abs_integrateSlots_le_regular ν R.freeSlots
    (fun σ => c.coeff f R t σ * c.phys f R t G σ)
    (fun σ => K * (ch f c R t G i (pj i) σ + ch f c R t G i (pk i) σ))
    (regular_mul (regular_const K) (hRj.add hRk))
    (fun σ => point_bound f c R ha hi hK t G σ) id
  have hfac := integrateSlots_factor ν R.freeSlots (fun _ => K)
    (fun σ => ch f c R t G i (pj i) σ + ch f c R t G i (pk i) σ)
    (fun _ _ _ _ => rfl) id
  have hadd := integrateSlots_add ν R.freeSlots _ _ hRj hRk id
  change |integrateSlots ν (fun σ => c.coeff f R t σ * c.phys f R t G σ) R.freeSlots id| ≤ _
  refine hstep.trans (le_of_eq_of_le hfac ?_)
  rw [hadd]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) hK0

private def rep (t : JointTimes h) (G : JointTest h x.D.N) (σ : Times) : ℝ :=
  c.coeff f R t σ * endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id
    (fun S _ ω => G (old (readName S ω)) *
      ∏ l ∈ Finset.range a, markedFluctuation x.D l (c.tree R t σ) (readName S ω))
    (c.tree R t σ)

private theorem rep_eq (hR : R ∈ c.rs) (t : JointTimes h) (ht : (prescribed t).Pairwise (· ≤ ·))
    (G : JointTest h x.D.N) (σ : Times) :
    rep f c R t G σ = c.coeff f R t σ * c.phys f R t G σ := by
  unfold rep
  by_cases hl : c.legal R t σ
  · congr 1
    exact endpoint_named (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s _
      (panel_ordered c R hR t σ ht hl) (fun ω => G (old ω) *
        ∏ l ∈ Finset.range a, markedFluctuation x.D l (c.tree R t σ) ω)
  · rw [coeff_illegal f c R _ σ hl, zero_mul, zero_mul]

set_option maxHeartbeats 600000 in
private theorem rep_measurable {Z : Type} [MeasurableSpace Z]
    (t : Z → JointTimes h) (ht : ∀ l, Measurable (fun z => ShortPanel.localMark (t z) l))
    (G : Z → JointTest h x.D.N) (hG : ∀ y, Measurable (fun z => G z y)) :
    Measurable (fun p : Z × Times => rep f c R (t p.1) (G p.1) p.2) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  let γ (p : Z × Times) := c.clock (t p.1) p.2
  have hγ : Measurable γ := measurable_clock c t ht
  have hγ1 (p : Z × Times) : γ p 1 = 1 := clock_top c (t p.1) p.2
  let Dc := trialCompleted x.D f.ht.1
  let Φ (p : Z × Times) (ω : Name (JointName h) → Configuration x.D.N) :=
    G p.1 (old ω) * ∏ l ∈ Finset.range a, markedFluctuation x.D l (R.tree.retimeClocks (γ p)) ω
  have hΦ (ω) : Measurable fun p => Φ p ω :=
    ((hG (old ω)).comp measurable_fst).mul
      (Finset.measurable_prod _ fun l _ => measurable_marked x.D R.tree γ hγ hγ1 l ω)
  have hE := endpoint_measurable Dc x.D.profile.val x.D.s R.tree γ hγ Φ hΦ
  have hfac : Measurable fun τ : Times => R.factor (.ofFree x.D.s ν) τ := by
    have he : (fun τ : Times => R.factor (.ofFree x.D.s ν) τ) =
        fun τ => if R.allowed τ then R.multiplier (.ofFree x.D.s ν) τ else 0 :=
      funext (Route.factor_eq _ R)
    rw [he]
    exact Measurable.ite (measurable_allowed R)
      (Route.multiplier_meas (CompactWeights.ofFree_left_measurable x.D.s ν)
        (CompactWeights.ofFree_right_measurable x.D.s ν) R) measurable_const
  have hsc : Measurable fun τ : Times => scalarFactor f.Q x.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (Finset.range a) (R.tree.retimeClocks τ) :=
    times_eval _ (fun t' => ((scalar_admissible f.Q x.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (fun z => (pair_abs _ _ z).le)
      (Finset.range a)).meas t').comp measurable_snd) R.tree
  exact ((hfac.comp hγ).mul (hsc.comp hγ)).mul hE

private theorem term_measurable {Z : Type} [MeasurableSpace Z] (χ : Measure Z) (hR : R ∈ c.rs)
    (t : Z → JointTimes h) (ht : ∀ l, Measurable (fun z => ShortPanel.localMark (t z) l))
    (G : Z → JointTest h x.D.N) (hG : ∀ y, AEStronglyMeasurable (fun z => G z y) χ)
    (hDom : ∀ᵐ z ∂χ, (prescribed (t z)).Pairwise (· ≤ ·)) :
    AEStronglyMeasurable (fun z => c.term f R (t z) (G z)) χ := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  obtain ⟨G', hG', hGae⟩ := measurable_version χ G hG
  have hterm' := slots_section ν R.freeSlots _ (rep_measurable f c R t ht G' hG')
  refine hterm'.aestronglyMeasurable.congr ?_
  filter_upwards [hGae, hDom] with z hG hd
  rw [hG]
  exact congrArg (fun F => integrateSlots ν F R.freeSlots id)
    (funext fun σ => rep_eq f c R hR (t z) hd (G z) σ)

end Panel

private theorem absorb (m h k₀ A k : ℕ) (hh : h ≤ m + 2) (hk : 9*k₀ + A + 1 ≤ k) :
    (2:ℝ)^(k₀*(h+1)^2) * (2 * Sides.price m A) ≤ Sides.price m k := by
  unfold Sides.price
  have h1 : (h+1)^2 ≤ 9*(m+1)^2 := by
    have : h + 1 ≤ 3*(m+1) := by omega
    calc (h+1)^2 ≤ (3*(m+1))^2 := Nat.pow_le_pow_left this 2
      _ = 9*(m+1)^2 := by ring
  have h2 : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have he : k₀*(h+1)^2 + ((m+1)^2 + A*(m+1)^2) ≤ k*(m+1)^2 := by
    have := Nat.mul_le_mul_left k₀ h1
    have := Nat.mul_le_mul_right ((m+1)^2) hk
    nlinarith
  calc (2:ℝ)^(k₀*(h+1)^2) * (2 * (2:ℝ)^(A*(m+1)^2))
      ≤ (2:ℝ)^(k₀*(h+1)^2) * ((2:ℝ)^((m+1)^2) * (2:ℝ)^(A*(m+1)^2)) := by
        gcongr
        calc (2:ℝ) = 2^1 := by norm_num
          _ ≤ 2^((m+1)^2) := pow_le_pow_right₀ (by norm_num) h2
    _ = (2:ℝ)^(k₀*(h+1)^2 + ((m+1)^2 + A*(m+1)^2)) := by rw [pow_add, pow_add]
    _ ≤ (2:ℝ)^(k*(m+1)^2) := pow_le_pow_right₀ (by norm_num) he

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

private theorem W_nonneg : 0 ≤ x.W := by
  show 0 ≤ UpperFlank.width x.r x.A
  unfold UpperFlank.width
  exact mul_nonneg (radius_pos x.D.positiveSize).le
    (Real.rpow_nonneg (by linarith [x.one]) _)

set_option maxHeartbeats 1000000 in
private theorem run_panel (k₀ : ℕ)
    (hcount : ∀ {h a : ℕ} (c : ShortPanel h a), a ∈ Finset.Icc 2 4 →
      c.rs.length ≤ 2^(k₀*(h+1)^2) ∧
      ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), ∀ R ∈ c.rs, ∀ t σ,
      |c.coeff f R t σ| ≤ (2:ℝ)^(k₀*(h+1)^2))
    (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word) (A k : ℕ)
    (hk : 9*k₀ + A + 1 ≤ k) (hL : u.Local f w A) (hY0 : u.Young f w A false)
    (hY1 : u.Young f w A true) : u.HighPanel f w k := by
  intro a ha d T hMix b
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨hR, _, hNot⟩ := hMix
  have hMix : d.mixed T := ⟨hR, ‹_›, hNot⟩
  obtain ⟨i, hi, hni⟩ : ∃ i ∈ Finset.range a, ¬d.charged T i := by
    by_contra hc
    exact hNot (fun i hi => by
      by_contra h'
      exact hc ⟨i, hi, fun hch => h' hch.2⟩)
  have hia : i < a := Finset.mem_range.mp hi
  let m := w.length
  let P := Sides.price m A * (x.W^3 + x.W*(x.star^2+x.r^12))
  have hW := W_nonneg (x := x)
  have hV : 0 ≤ x.star^2 + x.r^12 := by positivity

  have hPay (j : ℕ) (hj : j ∈ Finset.range a) (hij : i ≠ j) :
      u.Cost (fun z => integrateSlots ν (u.charge f w d T b i j z) T.freeSlots id) P := by
    have hp := (Sides.price_pos m A).le
    by_cases hc : d.charged T j
    · have hY := hY1 a ha d T hMix i hi hni j hj hij (iff_of_true hc rfl) b
      refine ⟨hY.1, hY.2.trans ?_⟩
      simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hp
    · have hY := hY0 a ha d T hMix i hi hni j hj hij (iff_of_false hc (by simp)) b
      refine ⟨hY.1, hY.2.trans ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hW hV)) hp

  obtain ⟨hM, hS, _, hG, _⟩ := hL
  let t := u.upper w b
  let G := u.centered f w
  have ht (l : Option (Fin (u.len w))) : Measurable (fun z => ShortPanel.localMark (t z) l) :=
    (local_marginals u hu w hM hS b l).1
  have hDom : ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) :=
    hS.2.2.mono (fun _ hz => hz.2.2.2.2.2.2.2 b)
  let term (z : Z) := d.term f T (t z) (G z)
  have hmeas : AEStronglyMeasurable term u.χ :=
    term_measurable f d T u.χ hR t ht G hG (hDom.mono fun _ hz => hz.1)

  let K : ℝ := (2:ℝ)^(k₀*(u.len w+1)^2)
  have hK : ∀ t' σ, |d.coeff f T t' σ| ≤ K :=
    fun t' σ => (hcount d (Finset.Icc_subset_Icc_left (by norm_num) ha)).2 f T hR t' σ
  have hK0 : 0 ≤ K := by positivity
  let I (j : ℕ) (z : Z) := integrateSlots ν (u.charge f w d T b i j z) T.freeSlots id
  have hBound : ∀ᵐ z ∂u.χ, ‖term z‖ ≤ K * (|I (pj i) z| + |I (pk i) z|) := by
    filter_upwards [hDom] with z hd
    rw [Real.norm_eq_abs]
    exact term_bound f d T ha hR hia hK0 hK (t z) hd.1 (G z)
  have hIj := hPay (pj i) (pj_mem ha) (pj_ne i)
  have hIk := hPay (pk i) (pk_mem ha) (pk_ne i)
  have hg : Integrable (fun z => K * (|I (pj i) z| + |I (pk i) z|)) u.χ :=
    (hIj.1.abs.add hIk.1.abs).const_mul K
  have hInt : Integrable term u.χ := hg.mono' hmeas hBound
  refine ⟨hInt, ?_⟩
  have hseed : u.seed ≤ 2 := by
    change (if u.mixed then 2 else 1) ≤ 2
    split <;> decide
  have hlen : u.len w ≤ m + 2 := Nat.add_le_add_left hseed _
  calc listAbs u.χ term
      ≤ ∫ z, K * (|I (pj i) z| + |I (pk i) z|) ∂u.χ :=
        integral_mono_ae hInt.abs hg (hBound.mono fun z hz => by rwa [Real.norm_eq_abs] at hz)
    _ = K * (listAbs u.χ (I (pj i)) + listAbs u.χ (I (pk i))) := by
        rw [integral_const_mul, integral_add hIj.1.abs hIk.1.abs]
        rfl
    _ ≤ K * (P + P) := mul_le_mul_of_nonneg_left (add_le_add hIj.2 hIk.2) hK0
    _ = (K * (2 * Sides.price m A)) * (x.W^3 + x.W*(x.star^2+x.r^12)) := by
        simp only [P]; ring
    _ ≤ Sides.price m k * (x.W^3 + x.W*(x.star^2+x.r^12)) :=
        mul_le_mul_of_nonneg_right (absorb m (u.len w) k₀ A k hlen hk)
          (add_nonneg (by positivity) (mul_nonneg hW hV))

end Run

public theorem ShortHighPanel : SKSharp.ShortHighPanelStatement := by
  intro count Z _ s A
  obtain ⟨k₀, hk₀⟩ := count
  filter_upwards [eventually_ge_atTop (9*k₀+A+1)] with k hk
  exact .of_forall fun n x _ u hu f w _ h => run_panel k₀ hk₀ u hu f w A k hk h.1 h.2.1 h.2.2

end
end SKSharp.Short.Proofs
