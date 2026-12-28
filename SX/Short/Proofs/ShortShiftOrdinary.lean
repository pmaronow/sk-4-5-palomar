module
public import SX.Short.Statements.ShiftGroups
import HeatCubicEndpointFamily
import HeatCubicSlotCharge
import HeatCubicSlotSum
import HeatCubicFluctuationLaw
import HeatFarFubini
import HeatTwoMovementMeas
import HeatTwoPanelResidual
import PlacementMultiplicity
import PlacementWeight
import PlacementStrictMeasure
import PlacementCombFrame
import ShortMixedStampedRun
import ShortMixedStampedLinear
import UNearMaskReceipts
import UShortRankFamilyEnergy
import ExactOrder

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

private theorem clock_pivot {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := clock_stamp c t σ none

private theorem fold_other {h a : ℕ} (c : ShortPanel h a) (t1 : Fin h → Level) (y : Level)
    (hy : ∀ i, y ≠ c.v i) (l : List (Fin h)) (σ : Times) :
    (l.foldl (fun τ j => Function.update τ (c.v j) (t1 j)) σ) y = σ y := by
  induction l generalizing σ with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, ih, Function.update_of_ne (hy j)]

private theorem clock_free {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    (y : Level) (hv : ∀ i, y ≠ c.v i) (hp : y ≠ c.p) (h0 : y ≠ 0) (h1 : y ≠ 1) :
    c.clock t σ y = σ y := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne h1, Function.update_of_ne h0, Function.update_of_ne hp]
  exact fold_other c t.1 y hv _ σ

private theorem clock_off {h a : ℕ} (c : ShortPanel h a) (t t' : JointTimes h)
    (he : t.1 = t'.1) (σ : Times) (y : Level) (hp : y ≠ c.p) :
    c.clock t σ y = c.clock t' σ y := by
  obtain ⟨t1, t2⟩ := t
  obtain ⟨t1', t2'⟩ := t'
  simp only at he
  subst he
  unfold ShortPanel.clock
  simp only [Function.update_apply, hp, ↓reduceIte]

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

private theorem nat_bound (x : ℕ) (hx : 1 ≤ x) : (41*x)^8 * 2^25 ≤ 2^(400*x^2) := by
  have h1 : x < 2^x := Nat.lt_two_pow_self
  have h2 : 2^(x+6) = 2^x * 64 := by rw [pow_add]; norm_num
  have h3 : 41*x < 2^(x+6) := by
    rw [h2]; nlinarith [h1, Nat.zero_le (2^x)]
  have h4 : (41*x)^8 ≤ (2^(x+6))^8 := Nat.pow_le_pow_left h3.le 8
  have h5 : (2^(x+6))^8 = 2^(8*x+48) := by
    rw [← pow_mul]; congr 1; ring
  have h4' : (41*x)^8 ≤ 2^(8*x+48) := by rw [← h5]; exact h4
  have h6 : 8*x+48+25 ≤ 400*x^2 := by nlinarith
  calc (41*x)^8 * 2^25 ≤ 2^(8*x+48) * 2^25 := Nat.mul_le_mul h4' le_rfl
    _ = 2^(8*x+48+25) := (pow_add _ _ _).symm
    _ ≤ 2^(400*x^2) := Nat.pow_le_pow_right (by norm_num) h6

private theorem freeMass_le (D : SKUpper.Trial) : SKUpper.freeMeasure D Set.univ ≤ 1 := by
  have hmap : (SKUpper.freeRanks D.s).map (SKUpper.freeQuantile D) = SKUpper.freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (SKUpper.freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [← hmap, MeasureTheory.Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  unfold SKUpper.freeRanks
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_le_one.mpr (by linarith [D.floorRange.1])

private theorem freeMass_real_le (D : SKUpper.Trial) :
    (SKUpper.freeMeasure D).real Set.univ ≤ 1 := by
  rw [MeasureTheory.Measure.real_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (freeMass_le D)

private theorem freeFinite (D : SKUpper.Trial) :
    MeasureTheory.IsFiniteMeasure (SKUpper.freeMeasure D) :=
  ⟨(freeMass_le D).trans_lt ENNReal.one_lt_top⟩

private theorem base_real (h a : ℕ) (A : ℝ) (hA : A ≤ 2) (ha : a ≤ 4) :
    1 + (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * A ≤ 41 * ((h:ℝ)+1) := by
  have hK : ((3*h+3+2*(2*a) : ℕ) : ℝ) ≤ 3*(h:ℝ) + 19 := by
    push_cast
    have : (a:ℝ) ≤ 4 := by exact_mod_cast ha
    linarith
  have h1 : (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * A ≤ (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) * 2 :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hh : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
  linarith [h1, hK, hh]

private theorem coeff_bound {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h a : ℕ} (c : ShortPanel h a) (ha : a ∈ Finset.Icc 2 4) (R : ShortRoute h) (hR : R ∈ c.rs)
    (t : JointTimes h) (σ : Times) : |c.coeff f R t σ| ≤ (2:ℝ)^(400*(h+1)^2) := by
  have ha' : 2 ≤ a ∧ a ≤ 4 := Finset.mem_Icc.mp ha
  have hlen : c.tags.length = 2 * a := by
    have h1 := congrArg List.length c.valid.tags_eq
    rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, Finset.card_range] at h1
    exact h1
  have hsize : (SKSharp.jointTree (c.v, c.p)).size = 3*h+3 := by
    simp only [SKSharp.jointTree, SKSharp.jointPast, SKSharp.Heat.Placement.comb_size,
      List.length_ofFn]
  have hexp : 2*a ≤ 8 := by omega
  have hnat := nat_bound (h+1) (by omega)
  unfold SKSharp.ShortPanel.coeff
  have hs : 0 < x.D.s ∧ x.D.s ≤ 1/2 := Set.mem_Ioc.mp x.D.floorRange
  have hfin := freeFinite x.D
  have hw := SKSharp.Heat.CompactWeights.ofFree_bounded x.D.s (SKUpper.freeMeasure x.D)
  have hA : ‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_pos hs.1]
    linarith [hs.2, freeMass_real_le x.D]
  have hA0 : 0 ≤ ‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ :=
    add_nonneg (norm_nonneg _) MeasureTheory.measureReal_nonneg
  have hm := SKSharp.Heat.Placement.route_coeff_bound hw hR (c.clock t σ)
  rw [hsize, hlen] at hm
  have hb := base_real h a _ hA ha'.2
  have hbnn : 0 ≤ 1 + (1 + ((3*h+3+2*(2*a) : ℕ) : ℝ)) *
      (‖x.D.s‖ + (SKUpper.freeMeasure x.D).real Set.univ) :=
    add_nonneg zero_le_one (mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) hA0)
  have hone : (1:ℝ) ≤ 41 * ((h:ℝ)+1) := by
    have : (0:ℝ) ≤ (h:ℝ) := Nat.cast_nonneg h
    linarith
  have hmR : ‖R.multiplier (SKSharp.Heat.CompactWeights.ofFree x.D.s (SKUpper.freeMeasure x.D))
      (c.clock t σ)‖ ≤ (41*((h:ℝ)+1))^8 :=
    hm.trans ((pow_le_pow_left₀ hbnn hb _).trans (pow_le_pow_right₀ hone hexp))
  have hF : |R.factor (SKSharp.Heat.CompactWeights.ofFree x.D.s (SKUpper.freeMeasure x.D))
      (c.clock t σ)| ≤ (41*((h:ℝ)+1))^8 := by
    rw [SKSharp.Heat.Placement.Route.factor_eq]
    split_ifs with hal
    · rw [← Real.norm_eq_abs]; exact hmR
    · rw [abs_zero]; exact pow_nonneg (le_trans zero_le_one hone) 8
  have hS : |SKSharp.Heat.Sites.scalarFactor f.Q x.D.profile.val
      (SKSharp.Heat.Sites.pair (none,false) (none,true)) (Finset.range a) (c.tree R t σ)|
      ≤ (2:ℝ)^25 := by
    refine (SKSharp.Heat.Sites.abs_scalarFactor f.Q x.D.profile.val
      (SKSharp.Heat.Sites.pair (none,false) (none,true))
      (fun z => (SKSharp.Heat.Sites.pair_abs _ _ z).le) (Finset.range a) (c.tree R t σ)).trans ?_
    unfold SKSharp.Heat.Sites.cumulantBound
    rw [Finset.card_range]
    exact pow_le_pow_right₀ (by norm_num)
      ((Nat.pow_le_pow_left (show a + 1 ≤ 5 by omega) 2).trans (by norm_num))
  have hF' := mul_le_mul hF hS (abs_nonneg _) (pow_nonneg (le_trans zero_le_one hone) 8)
  have hRr : (41*((h:ℝ)+1))^8 * (2:ℝ)^25 ≤ (2:ℝ)^(400*(h+1)^2) := by
    exact_mod_cast hnat
  rw [abs_mul]
  exact hF'.trans hRr

section Panel

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}
  (c : ShortPanel h 2) (R : ShortRoute h)

private theorem measurable_clock_at {a : ℕ} (c : ShortPanel h a) (t : JointTimes h) :
    Measurable (fun σ : Times => c.clock t σ) :=
  (measurable_clock (Z := Unit) c (fun _ => t) (fun _ => measurable_const)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

private theorem coeff_illegal (t : JointTimes h) (σ : Times) (hl : ¬c.legal R t σ) :
    c.coeff f R t σ = 0 := by
  unfold ShortPanel.coeff
  simp [Route.factor_eq, show ¬R.allowed (c.clock t σ) from hl]

private def E (t : JointTimes h) (G : JointTest h x.D.N) (σ : Times) : ℝ :=
  endpointValue (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s id
    (fun S _ ω => G (old (readName S ω)) *
      ∏ l ∈ Finset.range 2, markedFluctuation x.D l (c.tree R t σ) (readName S ω))
    (c.tree R t σ)

private theorem phys_eq (hR : R ∈ c.rs) (t : JointTimes h) (ht : (prescribed t).Pairwise (· ≤ ·))
    (G : JointTest h x.D.N) (σ : Times) (hl : c.legal R t σ) :
    c.phys f R t G σ = E f c R t G σ :=
  (endpoint_named (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s _
    (panel_ordered c R hR t σ ht hl) (fun ω => G (old ω) *
      ∏ l ∈ Finset.range 2, markedFluctuation x.D l (c.tree R t σ) ω)).symm

private theorem E_measurable (t : JointTimes h) (G : JointTest h x.D.N) :
    Measurable (E f c R t G) := by
  let γ := fun σ : Times => c.clock t σ
  have hγ : Measurable γ := measurable_clock_at c t
  have hγ1 (σ : Times) : γ σ 1 = 1 := clock_top c t σ
  let Φ (σ : Times) (ω : Name (JointName h) → Configuration x.D.N) :=
    G (old ω) * ∏ l ∈ Finset.range 2, markedFluctuation x.D l (R.tree.retimeClocks (γ σ)) ω
  have hΦ (ω) : Measurable fun σ => Φ σ ω :=
    measurable_const.mul
      (Finset.measurable_prod _ fun l _ => measurable_marked x.D R.tree γ hγ hγ1 l ω)
  exact endpoint_measurable (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s R.tree γ hγ Φ hΦ

private theorem coeff_measurable (t : JointTimes h) :
    Measurable (fun σ => c.coeff f R t σ) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  have hγ := measurable_clock_at c t
  have hfac : Measurable fun τ : Times => R.factor (.ofFree x.D.s ν) τ := by
    have he : (fun τ : Times => R.factor (.ofFree x.D.s ν) τ) =
        fun τ => if R.allowed τ then R.multiplier (.ofFree x.D.s ν) τ else 0 :=
      funext (Route.factor_eq _ R)
    rw [he]
    exact Measurable.ite (measurable_allowed R)
      (Route.multiplier_meas (CompactWeights.ofFree_left_measurable x.D.s ν)
        (CompactWeights.ofFree_right_measurable x.D.s ν) R) measurable_const
  have hsc : Measurable fun τ : Times => scalarFactor f.Q x.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (Finset.range 2) (R.tree.retimeClocks τ) :=
    times_eval _ (fun t' => ((scalar_admissible f.Q x.D.profile.val
      (Heat.Sites.pair (none, false) (none, true)) (fun z => (pair_abs _ _ z).le)
      (Finset.range 2)).meas t').comp measurable_snd) R.tree
  exact (hfac.comp hγ).mul (hsc.comp hγ)

private theorem phys_bound (t : JointTimes h) (G : JointTest h x.D.N) (σ : Times) :
    |c.phys f R t G σ| ≤ (∑ y, |G y|) * 4 := by
  unfold ShortPanel.phys productMoment
  apply named_abs_le_const
  intro ω
  rw [abs_mul, Finset.abs_prod]
  have hG : |G (old ω)| ≤ ∑ y, |G y| :=
    Finset.single_le_sum (f := fun y => |G y|) (fun y _ => abs_nonneg _) (Finset.mem_univ _)
  have hP : ∏ l ∈ Finset.range 2, |markedFluctuation x.D l (c.tree R t σ) ω| ≤ 4 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    have h0 := markedFluctuation_abs_le_two x.D (c.tree R t σ) 0 ω
    have h1 := markedFluctuation_abs_le_two x.D (c.tree R t σ) 1 ω
    nlinarith [abs_nonneg (markedFluctuation x.D 0 (c.tree R t σ) ω),
      abs_nonneg (markedFluctuation x.D 1 (c.tree R t σ) ω)]
  exact mul_le_mul hG hP (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans hG)

private theorem legal_measurable (t : JointTimes h) :
    MeasurableSet {σ : Times | c.legal R t σ} :=
  (measurable_allowed R).preimage (measurable_clock_at c t)

private theorem slot_facts (hR : R ∈ c.rs) {y : Level} (hy : y ∈ R.freeSlots) :
    (∀ i, y ≠ c.v i) ∧ y ≠ c.p ∧ y ≠ 0 ∧ y ≠ 1 := by
  have hm : y ∈ c.tags.map Prod.snd := (freeSlots_sub hR).subset hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  obtain ⟨h0, hf⟩ := c.valid.fresh.2 z hz
  have h1 := c.valid.slots_top z hz
  refine ⟨fun i he => hf ?_, fun he => hf ?_, h0, h1⟩
  · refine (comb_forks _).mpr (Or.inl ?_)
    rw [he]
    simp [jointPast, List.mem_ofFn]
  · exact (comb_forks _).mpr (Or.inr he)

private theorem legal_iff (hR : R ∈ c.rs) (t t' : JointTimes h) (he : t.1 = t'.1)
    (hle : t'.2 ≤ t.2) (σ : Times) (hn : ∀ r ∈ R.freeSlots, σ r ∉ Icc t'.2 t.2) :
    c.legal R t σ ↔ c.legal R t' σ := by
  have key : ∀ d ∈ R.draws, (d.Allows (c.clock t σ) ↔ d.Allows (c.clock t' σ)) := by
    intro d hd
    cases d with
    | stay => exact Iff.rfl
    | join => exact Iff.rfl
    | birth y a₀ b₀ =>
      have hy : y ∈ R.freeSlots := List.mem_flatMap.mpr ⟨_, hd, by simp [Draw.fresh]⟩
      obtain ⟨hv, hp, h0, h1⟩ := slot_facts c R hR hy
      have hX : c.clock t σ y = σ y := clock_free c t σ y hv hp h0 h1
      have hX' : c.clock t' σ y = σ y := clock_free c t' σ y hv hp h0 h1
      have hw := hn y hy
      have lt1 : ∀ q, (c.clock t σ q < σ y ↔ c.clock t' σ q < σ y) := by
        intro q
        by_cases hq : q = c.p
        · subst hq
          rw [clock_pivot, clock_pivot]
          constructor
          · intro h'; exact lt_of_le_of_lt hle h'
          · intro h'; by_contra h''; exact hw ⟨h'.le, not_lt.mp h''⟩
        · rw [clock_off c t t' he σ q hq]
      have lt2 : ∀ q, (σ y < c.clock t σ q ↔ σ y < c.clock t' σ q) := by
        intro q
        by_cases hq : q = c.p
        · subst hq
          rw [clock_pivot, clock_pivot]
          constructor
          · intro h'; by_contra h''; exact hw ⟨not_lt.mp h'', h'.le⟩
          · intro h'; exact lt_of_lt_of_le h' hle
        · rw [clock_off c t t' he σ q hq]
      cases b₀ with
      | none =>
        show c.clock t σ y ∈ Ioc (c.clock t σ a₀) 1 ↔ c.clock t' σ y ∈ Ioc (c.clock t' σ a₀) 1
        rw [hX, hX', mem_Ioc, mem_Ioc, lt1 a₀]
      | some b₁ =>
        show c.clock t σ y ∈ Ioo (c.clock t σ a₀) (c.clock t σ b₁) ↔
          c.clock t' σ y ∈ Ioo (c.clock t' σ a₀) (c.clock t' σ b₁)
        rw [hX, hX', mem_Ioo, mem_Ioo, lt1 a₀, lt2 b₁]
  unfold ShortPanel.legal
  exact forall₂_congr key

end Panel

private theorem reg_of {F : Times → ℝ} (hm : Measurable F) (C : ℝ) (hb : ∀ σ, |F σ| ≤ C) :
    Regular F :=
  ⟨hm, C, (abs_nonneg _).trans (hb (fun _ => 0)), fun σ => by rw [Real.norm_eq_abs]; exact hb σ⟩

private theorem bound_ite (P : Prop) [Decidable P] (a C : ℝ) (hC : 0 ≤ C) (h : P → |a| ≤ C) :
    |if P then a else 0| ≤ C := by
  split_ifs with hP
  · exact h hP
  · rw [abs_zero]; exact hC

private theorem gen (ν : Measure Level) [IsFiniteMeasure ν] (L : List Level)
    (gT gF A B C : Times → ℝ) (δ : ℝ)
    (hgT : Regular gT) (hgF : Regular gF) (hA : Regular A) (hB : Regular B) (hC : Regular C)
    (hpt : ∀ σ, gT σ - gF σ = A σ + δ * (B σ + C σ)) :
    integrateSlots ν gT L id - integrateSlots ν gF L id =
      integrateSlots ν A L id + δ * (integrateSlots ν B L id + integrateSlots ν C L id) := by
  have e1 := integrateSlots_sub ν L gT gF hgT hgF id
  have e2 := integrateSlots_add ν L A (fun σ => δ * (B σ + C σ)) hA
    (regular_mul (regular_const δ) (hB.add hC)) id
  have e3 := integrateSlots_factor ν L (fun _ => δ) (fun σ => B σ + C σ) (fun _ _ _ _ => rfl) id
  have e4 := integrateSlots_add ν L B C hB hC id
  have h1 : (fun σ => gT σ - gF σ) = fun σ => A σ + δ * (B σ + C σ) := funext hpt
  rw [← e1, h1, e2, ← e4]
  congr 1

private theorem meas_exists (L : List Level) (lo hi : Level) :
    MeasurableSet {σ : Times | ∃ r ∈ L, σ r ∈ Icc lo hi} := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have he : {σ : Times | ∃ r ∈ a :: L, σ r ∈ Icc lo hi} =
        {σ | σ a ∈ Icc lo hi} ∪ {σ | ∃ r ∈ L, σ r ∈ Icc lo hi} := by
      ext σ
      simp only [List.mem_cons, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨r, rfl | hr, hm⟩
        · exact Or.inl hm
        · exact Or.inr ⟨r, hr, hm⟩
      · rintro (hm | ⟨r, hr, hm⟩)
        · exact ⟨a, Or.inl rfl, hm⟩
        · exact ⟨r, Or.inr hr, hm⟩
    rw [he]
    exact (measurableSet_Icc.preimage (measurable_pi_apply a)).union ih

section Core

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
  (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

set_option maxHeartbeats 1000000 in
private theorem core (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w)) (hR : R ∈ c.rs)
    (z : Z) (hδ : u.δ w.length z ≠ 0)
    (hle : u.p w.length false z ≤ u.p w.length true z)
    (hT : (prescribed (u.upper w true z)).Pairwise (· ≤ ·))
    (hF : (prescribed (u.upper w false z)).Pairwise (· ≤ ·)) :
    c.term f R (u.upper w true z) (u.centered f w z) -
        c.term f R (u.upper w false z) (u.centered f w z) =
      u.hold f w c R z + u.δ w.length z * (u.turn f w c R z + u.flip f w c R z) := by
  let ν := freeMeasure x.D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve x.D
  let G := u.centered f w z
  let tT := u.upper w true z
  let tF := u.upper w false z
  let δ := u.δ w.length z
  let sT := fun σ => c.coeff f R tT σ
  let sF := fun σ => c.coeff f R tF σ
  let φT := fun σ => c.phys f R tT G σ
  let φF := fun σ => c.phys f R tF G σ
  let ET := E f c R tT G
  let EF := E f c R tF G
  let K : ℝ := (2:ℝ)^(400*(u.len w+1)^2)
  let P : ℝ := (∑ y, |G y|) * 4
  have hK0 : 0 ≤ K := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hsT (σ) : |sT σ| ≤ K := coeff_bound f c (by simp) R hR tT σ
  have hsF (σ) : |sF σ| ≤ K := coeff_bound f c (by simp) R hR tF σ
  have hφT (σ) : |φT σ| ≤ P := phys_bound f c R tT G σ
  have hφF (σ) : |φF σ| ≤ P := phys_bound f c R tF G σ
  have msT : Measurable sT := coeff_measurable f c R tT
  have msF : Measurable sF := coeff_measurable f c R tF
  have mET : Measurable ET := E_measurable f c R tT G
  have mEF : Measurable EF := E_measurable f c R tF G

  have gT_eq (σ) : sT σ * φT σ = sT σ * ET σ := by
    by_cases hl : c.legal R tT σ
    · exact congrArg (sT σ * ·) (phys_eq f c R hR tT hT G σ hl)
    · simp only [sT, coeff_illegal f c R tT σ hl, zero_mul]
  have gF_eq (σ) : sF σ * φF σ = sF σ * EF σ := by
    by_cases hl : c.legal R tF σ
    · exact congrArg (sF σ * ·) (phys_eq f c R hR tF hF G σ hl)
    · simp only [sF, coeff_illegal f c R tF σ hl, zero_mul]
  have hHit : MeasurableSet {σ | u.hit w R z σ} := meas_exists R.freeSlots _ _
  have hOut : MeasurableSet {σ | u.outside w c R z σ} := by
    have he : {σ | u.outside w c R z σ} =
        {σ | u.hit w R z σ}ᶜ ∩ ({σ | c.legal R tF σ} ∩ {σ | c.legal R tT σ}) := by
      ext σ
      simp only [ShortRun.outside, Bool.forall_bool, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_compl_iff]
      rfl
    rw [he]
    exact hHit.compl.inter ((legal_measurable c R tF).inter (legal_measurable c R tT))

  have rT : Regular (fun σ => sT σ * φT σ) := by
    refine reg_of ?_ (K * P) fun σ => ?_
    · have he : (fun σ => sT σ * φT σ) = fun σ => sT σ * ET σ := funext gT_eq
      rw [he]; exact msT.mul mET
    · rw [abs_mul]; exact mul_le_mul (hsT σ) (hφT σ) (abs_nonneg _) hK0
  have rF : Regular (fun σ => sF σ * φF σ) := by
    refine reg_of ?_ (K * P) fun σ => ?_
    · have he : (fun σ => sF σ * φF σ) = fun σ => sF σ * EF σ := funext gF_eq
      rw [he]; exact msF.mul mEF
    · rw [abs_mul]; exact mul_le_mul (hsF σ) (hφF σ) (abs_nonneg _) hK0
  have rA : Regular (u.frozen f w c R z) := by
    refine reg_of ?_ (K * (P + P)) fun σ => ?_
    · have he : u.frozen f w c R z =
          fun σ => if u.outside w c R z σ then sT σ * (ET σ - EF σ) else 0 := by
        funext σ
        unfold ShortRun.frozen
        split_ifs with hO
        · show sT σ * (c.phys f R tT G σ - c.phys f R tF G σ) =
            sT σ * (E f c R tT G σ - E f c R tF G σ)
          rw [phys_eq f c R hR tT hT G σ (hO.2 true), phys_eq f c R hR tF hF G σ (hO.2 false)]
        · rfl
      rw [he]
      exact Measurable.ite hOut (msT.mul (mET.sub mEF)) measurable_const
    · unfold ShortRun.frozen
      refine bound_ite _ _ _ (mul_nonneg hK0 (add_nonneg hP0 hP0)) fun _ => ?_
      change |sT σ * (φT σ - φF σ)| ≤ K * (P + P)
      rw [abs_mul]
      exact mul_le_mul (hsT σ) ((abs_sub _ _).trans (add_le_add (hφT σ) (hφF σ)))
        (abs_nonneg _) hK0
  have rB : Regular (u.slopePart f w c R z) := by
    refine reg_of ?_ ((K + K) * P / |δ|) fun σ => ?_
    · have he : u.slopePart f w c R z =
          fun σ => if u.outside w c R z σ then (sT σ - sF σ) * EF σ / δ else 0 := by
        funext σ
        unfold ShortRun.slopePart
        split_ifs with hO
        · show (sT σ - sF σ) * c.phys f R tF G σ / δ = (sT σ - sF σ) * E f c R tF G σ / δ
          rw [phys_eq f c R hR tF hF G σ (hO.2 false)]
        · rfl
      rw [he]
      exact Measurable.ite hOut (((msT.sub msF).mul mEF).div_const δ) measurable_const
    · unfold ShortRun.slopePart
      refine bound_ite _ _ _ (div_nonneg (mul_nonneg (add_nonneg hK0 hK0) hP0) (abs_nonneg _))
        fun _ => ?_
      change |(sT σ - sF σ) * φF σ / δ| ≤ (K + K) * P / |δ|
      rw [abs_div, abs_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul ((abs_sub _ _).trans (add_le_add (hsT σ) (hsF σ))) (hφF σ) (abs_nonneg _)
          (add_nonneg hK0 hK0)) (abs_nonneg _)
  have rC : Regular (u.swept f w c R z) := by
    refine reg_of ?_ ((K * P + K * P) / |δ|) fun σ => ?_
    · have he : u.swept f w c R z =
          fun σ => if u.hit w R z σ then (sT σ * ET σ - sF σ * EF σ) / δ else 0 := by
        funext σ
        unfold ShortRun.swept
        split_ifs with hH
        · change (sT σ * φT σ - sF σ * φF σ) / δ = (sT σ * ET σ - sF σ * EF σ) / δ
          rw [gT_eq, gF_eq]
        · rfl
      rw [he]
      exact Measurable.ite hHit (((msT.mul mET).sub (msF.mul mEF)).div_const δ) measurable_const
    · unfold ShortRun.swept
      refine bound_ite _ _ _
        (div_nonneg (add_nonneg (mul_nonneg hK0 hP0) (mul_nonneg hK0 hP0)) (abs_nonneg _))
        fun _ => ?_
      change |(sT σ * φT σ - sF σ * φF σ) / δ| ≤ (K * P + K * P) / |δ|
      rw [abs_div]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul (hsT σ) (hφT σ) (abs_nonneg _) hK0
      · rw [abs_mul]; exact mul_le_mul (hsF σ) (hφF σ) (abs_nonneg _) hK0

  have hδ' : δ ≠ 0 := hδ
  have hpt (σ : Times) : sT σ * φT σ - sF σ * φF σ =
      u.frozen f w c R z σ + δ * (u.slopePart f w c R z σ + u.swept f w c R z σ) := by
    unfold ShortRun.frozen ShortRun.slopePart ShortRun.swept
    by_cases hH : u.hit w R z σ
    · have hO : ¬u.outside w c R z σ := fun hO => hO.1 hH
      simp only [hO, hH, ↓reduceIte]
      change sT σ * φT σ - sF σ * φF σ = 0 + δ * (0 + (sT σ * φT σ - sF σ * φF σ) / δ)
      field_simp
      ring
    · by_cases hL : ∀ b, c.legal R (u.upper w b z) σ
      · have hO : u.outside w c R z σ := ⟨hH, hL⟩
        simp only [hO, hH, ↓reduceIte]
        change sT σ * φT σ - sF σ * φF σ =
          sT σ * (φT σ - φF σ) + δ * ((sT σ - sF σ) * φF σ / δ + 0)
        field_simp
        ring
      · have hO : ¬u.outside w c R z σ := fun hO => hL hO.2
        simp only [hO, hH, ↓reduceIte]
        have hiff := legal_iff c R hR tT tF rfl hle σ (fun r hr hm => hH ⟨r, hr, hm⟩)
        have hnT : ¬c.legal R tT σ := fun hl => hL (fun b => by
          cases b
          · exact hiff.mp hl
          · exact hl)
        have hnF : ¬c.legal R tF σ := fun hl => hnT (hiff.mpr hl)
        change sT σ * φT σ - sF σ * φF σ = 0 + δ * (0 + 0)
        simp only [sT, sF, coeff_illegal f c R tT σ hnT, coeff_illegal f c R tF σ hnF]
        ring
  exact gen ν R.freeSlots _ _ _ _ _ δ rT rF rA rB rC hpt

end Core

public theorem ShortShiftOrdinary : SKSharp.ShortShiftOrdinaryStatement := by
  intro Z _ s a
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine .of_forall fun n x hkA u hu f w _ hL => ?_
  intro d R hreg
  obtain ⟨_, hS, _⟩ := hL
  have hA : 0 < x.A := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  filter_upwards [hS.2.2] with z hz
  have hδ : u.δ w.length z ≠ 0 :=
    (lt_of_lt_of_le (upperShift_pos hr hA w.length) hz.1).ne'
  exact core u f w d.c R hreg.1.1 z hδ hz.2.2.1.le (hz.2.2.2.2.2.2.2 true).1
    (hz.2.2.2.2.2.2.2 false).1

end

end SKSharp.Short.Proofs
