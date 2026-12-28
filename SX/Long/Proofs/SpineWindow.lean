module
public import SX.Long.Statements.SpineFresh
import PlacementMultiplicity
import PlacementStrictMeasure
import KSitesLinearPhysical

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKUpper
open Heat Heat.CompactTree Heat.CompactShape Heat.MarkedNames Heat.Placement Heat.Sites
open Cavity Moving SKSharp.Long.Spine UpperFlank
open Scalar (scalarPairTree scalarMovingSlopeCap scalarMovingSlopeCap_mono
  scalarMovingSlopeCap_nonneg scalarTreeSlopeCap)
open scoped Classical ENNReal Topology

noncomputable section

set_option maxHeartbeats 500000

private theorem stamp_eq_iff {i j : Fin 6} : stamp i = stamp j ↔ i = j := by
  constructor
  · intro h
    have h' : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have hv : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast hv)
  · rintro rfl
    rfl

private theorem stamp_ne_zero (i : Fin 6) : stamp i ≠ 0 := by
  intro h
  have h' : ((i.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < ((i.val : ℝ) + 1) / 8 := by positivity
  exact hp.ne' h'

private theorem stamp_one_ne_stamp_zero : stamp 1 ≠ stamp 0 :=
  fun h => (by decide : (1 : Fin 6) ≠ 0) (stamp_eq_iff.mp h)

private theorem initial_eq : SKSharp.Long.Spine.initial =
    .fork (stamp 0) (.cons (twig (.inl (some 0, false))) (.cons (twig (.inl (some 0, true)))
      (.cons (.fork (stamp 1) (.cons (twig (.inl left)) (.cons (twig (.inl right)) .nil))) .nil))) := by
  simp [SKSharp.Long.Spine.initial, jointTree, jointPast, comb_cons, comb_empty, scalarPairTree, left, right,
    List.ofFn_succ, List.ofFn_zero]

private theorem initial_nodes : SKSharp.Long.Spine.initial.forkNodes = {stamp 0, stamp 1} := by
  simp [initial_eq, forkNodes, forestForkNodes, twig]

private theorem unused_initial : Unused (0 : Level) SKSharp.Long.Spine.initial insertions := by
  refine ⟨by simp [insertions, stamp_eq_iff], ?_⟩
  simp only [insertions, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl) <;>
    exact ⟨stamp_ne_zero _, by simp [initial_nodes, stamp_eq_iff]⟩

private theorem route_size_bounds {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.size ≤ 14 ∧ r.draws.length = 4 ∧ ∀ e ∈ r.draws, e.degree ≤ 14 := by
  have h := route_size hr
  have hs : SKSharp.Long.Spine.initial.size = 6 := by
    rw [initial_eq]
    rfl
  simpa [hs, insertions] using h

private theorem original_names : (Finset.univ : Finset O) =
    {left, right, (some 0, false), (some 0, true)} := by
  ext ⟨i, b⟩
  cases i with
  | none => cases b <;> simp [left, right]
  | some i =>
    have : i = 0 := Subsingleton.elim _ _
    subst i
    cases b <;> simp [left, right]

private theorem route_labels {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels = (active ({0, 1} : Labels) : Finset N).val := by
  rw [route_names hr, show ({0, 1} : Labels) = insert 0 (insert 1 ∅) by simp,
    active_insert, active_insert]
  simp [initial_eq, insertions, active, original_names, CompactTree.labels,
    forestLabels, twig, mark, left, right]
  simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero]
  ac_rfl

private theorem split_is_fork {r : Rte} (hr : r ∈ panels) : split r ∈ r.tree.forkNodes := by
  have hl := route_labels (List.mem_filter.mp hr).1
  have hs : live r := of_decide_eq_true (List.mem_filter.mp hr).2
  apply r.tree.sharedLevel_mem (hl ▸ (active ({0, 1} : Labels) : Finset N).nodup)
  · rw [hl]
    simp
  · rw [hl]
    simp
  · exact hs.1

private theorem zero_not_free {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    (0 : Level) ∉ r.freeSlots := by
  intro h
  obtain ⟨e, he, h0⟩ := List.mem_map.mp ((freeSlots_sub hr).subset h)
  exact (unused_initial.2 _ he).1 h0

private theorem split_ne_zero {r : Rte} (hr : r ∈ panels) : split r ≠ 0 := by
  intro h
  have h0 : (0 : Level) ∈ r.tree.forkNodes := h ▸ split_is_fork hr
  rcases (route_has_slot (List.mem_filter.mp hr).1 0).mp h0 with hf | hi
  · exact zero_not_free (List.mem_filter.mp hr).1 hf
  · simp [initial_nodes, Ne.symm (stamp_ne_zero 0), Ne.symm (stamp_ne_zero 1)] at hi

private theorem split_unique {r : Rte} (hr : r ∈ panels) :
    r.tree.windowForks {split r} = split r ::ₘ 0 := by
  apply unique_slot (route_unique_clocks unused_initial (List.mem_filter.mp hr).1 ?_)
    (split_is_fork hr)
  simp [initial_eq, CompactTree.windowForks, CompactForest.windowForks, twig,
    Ne.symm stamp_one_ne_stamp_zero]

private theorem clockAt_cont (d : Row) (b : Mode) (h : ℝ) :
    Continuous (clockAt d b h) := by
  cases b
  · have hv : Continuous (fun q : Level => (varianceMap d.D q : ℝ)) :=
      continuous_subtype_val.comp d.hc.continuous
    exact (trialClockEquiv d.D d.hc).symm.continuous.comp
      (continuous_projIcc.comp (((hv.comp continuous_snd).const_mul (1 - h)).add
        ((hv.comp continuous_fst).const_mul h)))
  · exact continuous_fst

private theorem clockAt_ge (d : Row) (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    {z : LongList} (hz : z.2 ≤ z.1) : z.2 ≤ clockAt d b h z := by
  cases b
  · have hm : (varianceMap d.D z.2 : ℝ) ≤ varianceMap d.D z.1 := d.hc.monotone.monotone hz
    have hb : (varianceMap d.D z.2 : ℝ) ≤
        (1 - h) * (varianceMap d.D z.2 : ℝ) + h * (varianceMap d.D z.1 : ℝ) := by
      nlinarith only [mul_nonneg hh.1 (sub_nonneg.mpr hm)]
    apply d.hc.monotone.le_iff_le.mp
    change varianceMap d.D z.2 ≤ varianceMap d.D ((trialClockEquiv d.D d.hc).symm _)
    rw [varianceMap_trialClockEquiv_symm]
    change varianceMap d.D z.2 ≤ projIcc 0 1 zero_le_one _
    have hm' := monotone_projIcc zero_le_one hb
    rw [projIcc_of_mem zero_le_one (varianceMap d.D z.2).property] at hm'
    exact hm'
  · exact hz

private theorem assign_measurable (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r) :
    Measurable (fun v : LongList × Level => assign d b h r u v.1 v.2) := by
  apply Measurable.of_eval
  intro q
  unfold assign
  split_ifs
  · exact measurable_fst.snd
  · exact (clockAt_cont d b h).measurable.comp measurable_fst
  · exact measurable_snd
  · exact measurable_const
  · exact measurable_const

private theorem assign_as_update (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (h0 : ¬SKSharp.Long.Spine.old r) (h1 : split r ≠ stamp 1) (z : LongList) (y : Level) :
    assign d b h r u z y = Function.update (assign d b h r u z 0) (split r) y := by
  funext q
  by_cases hq : q = split r
  · subst q
    exact (by simp [assign, show split r ≠ stamp 0 from h0, h1])
  · simp [assign, hq]

private theorem initial_order (d : Row) (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Rte} (hr : r ∈ panels) (u : Slots r) {z : LongList} (hz : z.2 ≤ z.1)
    (y : Level) :
    Deletion.Ordered (assign d b h r u z y 0) (SKSharp.Long.Spine.initial.retimeClocks (assign d b h r u z y)) := by
  have hfree : (0 : Level) ∉ outerSlots r := by
    intro he
    exact zero_not_free (List.mem_filter.mp hr).1 (by simpa using (Finset.mem_erase.mp he).2)
  have hroot : assign d b h r u z y 0 = 0 := by
    simp [assign, Ne.symm (stamp_ne_zero 0), Ne.symm (stamp_ne_zero 1),
      Ne.symm (split_ne_zero hr), hfree]
  rw [initial_eq, hroot]
  simpa [retimeClocks, CompactForest.retimeClocks, Deletion.Ordered, Deletion.OrderedForest, twig,
    assign, stamp_one_ne_stamp_zero, show (0 : Level) ≤ z.2 from z.2.property.1]
    using clockAt_ge d b hh hz

private def drawCuts : Draw → List (Level × Level)
  | .birth u a none => [(a, u)]
  | .birth u a (some b) => [(a, u), (u, b)]
  | _ => []

private theorem allows_iff_cuts (σ : Times) (e : Draw) :
    e.Allows σ ↔ ∀ v ∈ drawCuts e, σ v.1 < σ v.2 := by
  cases e with
  | stay | join => simp [Draw.Allows, drawCuts]
  | birth u a b =>
    cases b <;>
      simp [Draw.Allows, Draw.domain, drawCuts, show σ u ≤ (1 : Level) from (σ u).property.2]

private theorem route_allows_cuts (r : Rte) (σ : Times) :
    r.allowed σ ↔ ∀ v ∈ r.draws.flatMap drawCuts, σ v.1 < σ v.2 := by
  simp only [Route.allowed, allows_iff_cuts, List.mem_flatMap]
  aesop

mutual
  private theorem weak_step {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ))
      (hc : ∀ v ∈ drawCuts s.draw, σ v.1 ≤ σ v.2) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨hc (a, u) (by simp [drawCuts]), trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest_step σ x u p cs hs hT.2 hc⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨hc (a, u) (by simp [drawCuts]),
          ⟨hc (u, p) (by simp [drawCuts]), hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ))
      (hc : ∀ v ∈ drawCuts s.draw, σ v.1 ≤ σ v.2) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨weak_step σ x u a T hs hT.1 hc, hT.2⟩
      · exact ⟨hT.1, weak_forest_step σ x u a cs hs hT.2 hc⟩
  termination_by structural cs
end

private theorem weak_route {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {r : Route X} (hr : r ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ))
    (hc : ∀ v ∈ r.draws.flatMap drawCuts, σ v.1 ≤ σ v.2) :
    Deletion.Ordered (σ a) (r.tree.retimeClocks σ) := by
  induction l generalizing T r with
  | nil =>
    obtain rfl : r = ⟨[], T⟩ := by simpa [routes] using hr
    exact hT
  | cons e l ih =>
    obtain ⟨x, u⟩ := e
    rw [routes] at hr
    obtain ⟨s, hs, hsR⟩ := List.mem_flatMap.mp hr
    obtain ⟨r', hr', he⟩ := List.mem_map.mp hsR
    subst r
    refine ih (r := r') hr' (weak_step σ x u a T hs hT (fun v hv => hc v ?_)) (fun v hv => hc v ?_)
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ hv

private def oneCut (σ : Times) (p : Level) (v : Level × Level) : Level × Level :=
  if v.1 = p then
    if v.2 = p then (1, 0) else (0, σ v.2)
  else if v.2 = p then (σ v.1, 1)
  else if σ v.1 < σ v.2 then (0, 1) else (1, 0)

private def cuts (σ : Times) (p : Level) : List (Level × Level) → Level × Level
  | [] => (0, 1)
  | v :: l =>
    let a := oneCut σ p v
    let b := cuts σ p l
    (max a.1 b.1, min a.2 b.2)

private theorem oneCut_open (σ : Times) (p : Level) (v : Level × Level)
    {y : Level} (hy : y ∈ Ioo (0 : Level) 1) :
    Function.update σ p y v.1 < Function.update σ p y v.2 ↔
      y ∈ Ioo (oneCut σ p v).1 (oneCut σ p v).2 := by
  by_cases h : v.1 = p <;> by_cases h' : v.2 = p
  · simp [oneCut, h, h']
  · simp [oneCut, h, h', hy.1]
  · simp [oneCut, h, h', hy.2]
  · by_cases hlt : σ v.1 < σ v.2 <;> simp [oneCut, h, h', hlt, hy.1, hy.2]

private theorem cuts_open (σ : Times) (p : Level) (l : List (Level × Level))
    {y : Level} (hy : y ∈ Ioo (0 : Level) 1) :
    (∀ v ∈ l, Function.update σ p y v.1 < Function.update σ p y v.2) ↔
      y ∈ Ioo (cuts σ p l).1 (cuts σ p l).2 := by
  induction l with
  | nil => simp [cuts, hy]
  | cons v l ih =>
    simp only [List.forall_mem_cons, oneCut_open σ p v hy, ih, cuts, mem_Ioo, max_lt_iff, lt_min_iff]
    tauto

private theorem oneCut_closed (σ : Times) (p : Level) (v : Level × Level)
    {y : Level} (hy : y ∈ Icc (oneCut σ p v).1 (oneCut σ p v).2) :
    Function.update σ p y v.1 ≤ Function.update σ p y v.2 := by
  have hbad : ¬ (1 ≤ y ∧ y ≤ 0) :=
    fun h => (not_le_of_gt (show (0 : Level) < 1 by exact zero_lt_one)) (h.1.trans h.2)
  by_cases h : v.1 = p <;> by_cases h' : v.2 = p
  · simp [h, h']
  · simpa [oneCut, h, h'] using hy.2
  · simpa [oneCut, h, h'] using hy.1
  · rw [Function.update_of_ne h, Function.update_of_ne h']
    by_cases hlt : σ v.1 < σ v.2
    · exact hlt.le
    · have hy' : (1 : Level) ≤ y ∧ y ≤ 0 := by
        simpa only [oneCut, h, h', hlt, ite_false, mem_Icc] using hy
      exact (hbad hy').elim

private theorem cuts_closed (σ : Times) (p : Level) (l : List (Level × Level))
    {y : Level} (hy : y ∈ Icc (cuts σ p l).1 (cuts σ p l).2) :
    ∀ v ∈ l, Function.update σ p y v.1 ≤ Function.update σ p y v.2 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [cuts, mem_Icc, max_le_iff, le_min_iff] at hy
    simp only [List.forall_mem_cons]
    exact ⟨oneCut_closed σ p v ⟨hy.1.1, hy.2.1⟩, ih ⟨hy.1.2, hy.2.2⟩⟩

private theorem cuts_meas {Z : Type} [MeasurableSpace Z] (σ : Z → Times) (p : Level)
    (l : List (Level × Level)) (hσ : ∀ q, Measurable (fun z => σ z q)) :
    Measurable (fun z => cuts (σ z) p l) := by
  induction l with
  | nil => exact measurable_const
  | cons v l ih =>
    have hv : Measurable (fun z => oneCut (σ z) p v) := by
      unfold oneCut
      split_ifs with h₁ h₂ h₃
      · exact measurable_const
      · exact measurable_const.prodMk (hσ v.2)
      · exact (hσ v.1).prodMk measurable_const
      · exact Measurable.ite (measurableSet_lt (hσ v.1) (hσ v.2))
          measurable_const measurable_const
    exact (hv.fst.max ih.fst).prodMk (hv.snd.min ih.snd)

private abbrev weights (d : Row) := CompactWeights.ofFree d.D.s (freeMeasure d.D)

private def rawCoeff (d : Row) (b : Mode) (r : Rte) (σ : Times) : ℝ :=
  coef d b * r.multiplier (weights d) σ *
    projectedScalarFactor d.D left right 0 1 (r.tree.retimeClocks σ)

private theorem scalar_eq_ite (d : Row) (b : Mode) (r : Rte) (σ : Times) :
    scalar d b r σ = if r.allowed σ then rawCoeff d b r σ else 0 := by
  by_cases h : r.allowed σ <;> simp [scalar, r.factor_eq, rawCoeff, h]

private theorem projected_meas (d : Row) (r : Rte) :
    Measurable (fun σ : Times => projectedScalarFactor d.D left right 0 1 (r.tree.retimeClocks σ)) :=
  times_eval _ (fun S => by
    let _ := clockBorel S
    exact (projectedScalarFactor_cont d.D d.hc left right 0 1 S).measurable.comp measurable_snd)
    r.tree

private theorem raw_meas (d : Row) (b : Mode) (r : Rte) : Measurable (rawCoeff d b r) := by
  let _ : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  exact (measurable_const.mul (r.multiplier_meas
    (CompactWeights.ofFree_left_measurable _ _) (CompactWeights.ofFree_right_measurable _ _))).mul
      (projected_meas d r)

private theorem weight_meas (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r) :
    Measurable (Function.uncurry (weight d b h r u)) := by
  let _ : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hm : Measurable (r.factor (weights d)) := by
    unfold Route.factor
    induction r.draws with
    | nil => exact measurable_const
    | cons e l ih =>
      exact (e.measurable_gate
        (CompactWeights.ofFree_left_measurable _ _) (CompactWeights.ofFree_right_measurable _ _)).mul ih
  exact ((measurable_const.mul hm).mul (projected_meas d r)).comp (assign_measurable d b h r u)

private theorem cdf_mono (d : Row) : Monotone (fun q : Level => cdf d.D q) :=
  fun _ _ h => Paper.parisiCDF_monotone d.D.profile.val h

private theorem clock_mono (d : Row) : Monotone (clockSum d) :=
  fun _ _ h => add_le_add (d.hc.monotone.monotone h) (cdf_mono d h)

private def summedClock (d : Row) : StieltjesFunction Level where
  toFun := clockSum d
  mono' := clock_mono d
  right_continuous' _ := ((continuous_subtype_val.comp d.hc.continuous).add
    d.geo.mass.2.2.2.1).continuousAt.continuousWithinAt

private structure Control (κ : Level → ℝ) (S : Set Level) (B : ℝ) (f : Level → ℝ) : Prop where
  pos : 0 ≤ B
  size : ∀ x ∈ S, |f x| ≤ B
  inc : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → |f y - f x| ≤ B * (κ y - κ x)

private theorem Control.const {κ : Level → ℝ} (hm : Monotone κ) {S : Set Level} {B k : ℝ}
    (hk : |k| ≤ B) : Control κ S B (fun _ => k) :=
  ⟨(abs_nonneg _).trans hk, fun _ _ => hk, fun _ _ _ _ h => by
    rw [sub_self, abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans hk) (sub_nonneg.mpr (hm h))⟩

private theorem Control.widen {κ : Level → ℝ} (hm : Monotone κ) {S : Set Level}
    {B C : ℝ} {f : Level → ℝ} (hf : Control κ S B f) (hBC : B ≤ C) :
    Control κ S C f :=
  ⟨hf.pos.trans hBC, fun x hx => (hf.size x hx).trans hBC, fun x hx y hy h =>
    (hf.inc x hx y hy h).trans (mul_le_mul_of_nonneg_right hBC (sub_nonneg.mpr (hm h)))⟩

private theorem Control.mul {κ : Level → ℝ} (hm : Monotone κ) {S : Set Level}
    {B C : ℝ} {f g : Level → ℝ} (hf : Control κ S B f) (hg : Control κ S C g) :
    Control κ S (2 * B * C) (fun x => f x * g x) := by
  have hBC := mul_nonneg hf.pos hg.pos
  refine ⟨by linarith only [hBC], ?_, ?_⟩
  · intro x hx
    rw [abs_mul]
    exact (mul_le_mul (hf.size x hx) (hg.size x hx) (abs_nonneg _) hf.pos).trans
      (by linarith only [hBC])
  · intro x hx y hy h
    have hk := sub_nonneg.mpr (hm h)
    have h₁ := mul_le_mul (hf.inc x hx y hy h) (hg.size y hy) (abs_nonneg _) (mul_nonneg hf.pos hk)
    have h₂ := mul_le_mul (hf.size x hx) (hg.inc x hx y hy h) (abs_nonneg _) hf.pos
    exact (abs_mul_sub_mul_le _ _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem Control.list_prod {ι : Type} {κ : Level → ℝ} (hm : Monotone κ) {S : Set Level}
    {B : ℝ} (l : List ι) {f : ι → Level → ℝ} (hf : ∀ e ∈ l, Control κ S B (f e)) :
    Control κ S ((2 * B) ^ l.length) (fun x => (l.map (fun e => f e x)).prod) := by
  induction l with
  | nil => simpa only [List.length_nil, pow_zero, List.map_nil, List.prod_nil] using
      (Control.const (S := S) hm (abs_one.le : |(1 : ℝ)| ≤ 1))
  | cons e l ih =>
    simpa only [List.length_cons, pow_succ', List.map_cons, List.prod_cons] using
      (hf e (.head _)).mul hm (ih (fun e he => hf e (.tail _ he)))

private theorem draw_control (d : Row) (e : Draw) (he : e.degree ≤ 14)
    (σ : Times) (p : Level) (S : Set Level) :
    Control (clockSum d) S 14 (fun y => e.coeff (weights d) (Function.update σ p y)) := by
  cases e with
  | stay => exact Control.const (k := 1) (clock_mono d) (by norm_num)
  | birth => exact Control.const (k := -1) (clock_mono d) (by norm_num)
  | join q k =>
    have hk : |1 - (k : ℝ)| ≤ 14 := by
      have h : (k : ℝ) ≤ 14 := by exact_mod_cast he
      exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hc (y : Level) : (Draw.join q k).coeff (weights d) (Function.update σ p y) =
        (1 - (k : ℝ)) * cdf d.D (Function.update σ p y q) :=
      trialJoin_eq d.D d.hc.monotone d.geo.mass _ _
    have habs (x : Level) : |(1 - (k : ℝ)) * cdf d.D x| ≤ 14 := by
      have h0 : 0 ≤ cdf d.D x := Paper.parisiCDF_nonneg d.D.profile.val x
      rw [abs_mul, abs_of_nonneg h0]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Paper.parisiCDF_le_one d.D.profile.val _)).trans hk
    simp only [hc]
    by_cases hq : q = p
    · subst q
      simp only [Function.update_self]
      refine ⟨by norm_num, fun x _ => habs x, ?_⟩
      intro x _ y _ hxy
      have hC := sub_nonneg.mpr (cdf_mono d hxy)
      have hV : (varianceMap d.D x : ℝ) ≤ varianceMap d.D y := d.hc.monotone.monotone hxy
      have hinc : cdf d.D y - cdf d.D x ≤ clockSum d y - clockSum d x := by
        unfold clockSum
        linarith
      rw [← mul_sub, abs_mul, abs_of_nonneg hC]
      exact (mul_le_mul_of_nonneg_right hk hC).trans
        (mul_le_mul_of_nonneg_left hinc (by norm_num))
    · simp only [Function.update_of_ne hq]
      exact Control.const (clock_mono d) (habs _)

private theorem multiplier_control (d : Row) {r : Rte}
    (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    (σ : Times) (p : Level) (S : Set Level) :
    Control (clockSum d) S ((2 * (14 : ℝ)) ^ (4 : ℕ))
      (fun y => r.multiplier (weights d) (Function.update σ p y)) := by
  obtain ⟨_, hn, hd⟩ := route_size_bounds hr
  simpa only [hn, Route.multiplier] using
    (Control.list_prod (clock_mono d) r.draws (fun e he => draw_control d e (hd e he) σ p S))

private theorem beta_cap_mono {b β : ℝ} (hb : 0 ≤ b) (hbβ : b ≤ β) (n m : ℕ) :
    scalarMovingSlopeCap b n m ≤ scalarMovingSlopeCap β n m := by
  have h2 : b ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hb hbβ 2
  have he : Real.exp (b ^ 2) ≤ Real.exp (β ^ 2) := Real.exp_le_exp.mpr h2
  unfold scalarMovingSlopeCap scalarTreeSlopeCap
  gcongr

private theorem same_scalar_on_ordered (d : Row) (T : Tree)
    (hT : Deletion.Ordered 0 T) (hl : T.labels = (active ({0, 1} : Labels) : Finset N).val) :
    projectedScalarFactor d.D left right 0 1 T =
      scalarFactor d.Q d.D.profile.val (pair left right) {0, 1} T := by
  have hab : left ≠ right := by simp [left, right]
  have hf := Heat.Sites.forward 0 T hT
  have he := scalarFactor_two_selected d.Q d.D.profile.val left right hab
    0 1 (by decide) T hf hl
  have hφ : d.Q.levelClock = varianceMap d.D := CompactRow.ofTrial_levelClock _ _ _ _
  have hR : d.Q.scalarRate = scalarSpeed d.D := CompactRow.ofTrial_scalarRate _ _ d.size _ _
  rw [hφ, hR] at he
  unfold projectedScalarFactor siteScalarBeta imageProfile
  rw [Rearranged.restore_ordered _ _ T hf]
  exact he.symm

private def scalarCap (β : ℝ) : ℝ := max 6 (cumulantMoveCap 2 * scalarMovingSlopeCap β 14 14)

private theorem projected_control (d : Row) {β : ℝ} (hβ : 0 ≤ β) (hDB : d.Q.beta = β)
    {r : Rte} (hr : r ∈ panels) (σ : Times) (S : Set Level)
    (ho : ∀ y ∈ S, Deletion.Ordered 0 (r.tree.retimeClocks (Function.update σ (split r) y))) :
    Control (clockSum d) S (scalarCap β) (fun y =>
      projectedScalarFactor d.D left right 0 1 (r.tree.retimeClocks (Function.update σ (split r) y))) := by
  refine ⟨(by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left _ _), ?_, ?_⟩
  · intro x _
    rw [← Real.norm_eq_abs]
    exact (projectedScalarFactor_bound _ _ _ _ _ _).trans (le_max_left _ _)
  · intro x hx y hy hxy
    have hab : left ≠ right := by simp [left, right]
    have hr' := (List.mem_filter.mp hr).1
    have hl := route_labels hr'
    have hs := (route_size_bounds hr').1
    have hL := scalarFactor_symbolicSlot_lipschitz d.Q d.D.profile.val left right hab
      {0, 1} r.tree σ (split r) x y (split_unique hr) hl (ho x hx) (ho y hy)
    have hLab (q : Level) :
        (r.tree.retimeClocks (Function.update σ (split r) q)).labels =
          (active ({0, 1} : Labels) : Finset N).val :=
      (CompactTree.retime_labels _ _).trans hl
    rw [same_scalar_on_ordered d _ (ho x hx) (hLab x), same_scalar_on_ordered d _ (ho y hy) (hLab y)]
    refine hL.trans ?_
    have hφ : d.Q.levelClock = varianceMap d.D := CompactRow.ofTrial_levelClock _ _ _ _
    have hcard : ({0, 1} : Labels).card = 2 := by decide
    have hV : (varianceMap d.D x : ℝ) ≤ varianceMap d.D y := d.hc.monotone.monotone hxy
    rw [hφ, hcard, abs_of_nonneg (sub_nonneg.mpr hV)]
    have hrate : d.Q.scalarRate ≤ β ^ 2 := hDB ▸ scalarRate_le d.Q
    have hsqrt : Real.sqrt d.Q.scalarRate ≤ β :=
      (Real.sqrt_le_sqrt hrate).trans_eq (Real.sqrt_sq hβ)
    have hcap := (beta_cap_mono (Real.sqrt_nonneg _) hsqrt _ _).trans
      (scalarMovingSlopeCap_mono β hs hs)
    have hΔ : (varianceMap d.D y : ℝ) - varianceMap d.D x ≤ clockSum d y - clockSum d x := by
      unfold clockSum
      linarith only [cdf_mono d hxy]
    calc
      _ ≤ cumulantMoveCap 2 * (scalarMovingSlopeCap β 14 14 * (clockSum d y - clockSum d x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcap hΔ (sub_nonneg.mpr hV)
            (scalarMovingSlopeCap_nonneg _ _ _)) (cumulantMoveCap_nonneg _)
      _ = (cumulantMoveCap 2 * scalarMovingSlopeCap β 14 14) * (clockSum d y - clockSum d x) := by
        ring
      _ ≤ scalarCap β * (clockSum d y - clockSum d x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (clock_mono d hxy))

private theorem coef_size (d : Row) {β : ℝ} (hDB : d.Q.beta = β) (b : Mode) :
    |coef d b| ≤ β ^ 4 := by
  have ha : d.Q.alpha ≤ β ^ 2 := hDB ▸ alpha_le d.Q
  have hr : d.Q.scalarRate ≤ β ^ 2 := hDB ▸ scalarRate_le d.Q
  have h₀ := d.Q.alpha_pos.le
  have h₁ := d.Q.scalarRate_pos.le
  have hβ : (β ^ 2) ^ 2 / 4 ≤ β ^ 4 := by nlinarith only [sq_nonneg (β ^ 2)]
  cases b
  · change |d.Q.alpha * d.Q.scalarRate / 4| ≤ β ^ 4
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul ha hr h₁ (sq_nonneg β)) (by norm_num)).trans (by simpa only [pow_two (β ^ 2)] using hβ)
  · change |d.Q.alpha ^ 2 / 4| ≤ β ^ 4
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ ha 2) (by norm_num)).trans hβ

private def windowCap (β : ℝ) : ℝ :=
  max 1 (2 * (2 * β ^ 4 * (2 * (14 : ℝ)) ^ (4 : ℕ)) * scalarCap β)

private theorem raw_control (d : Row) {β : ℝ} (hβ : 0 ≤ β) (hDB : d.Q.beta = β)
    (b : Mode) {r : Rte} (hr : r ∈ panels) (σ : Times) (S : Set Level)
    (ho : ∀ y ∈ S, Deletion.Ordered 0 (r.tree.retimeClocks (Function.update σ (split r) y))) :
    Control (clockSum d) S (windowCap β)
      (fun y => rawCoeff d b r (Function.update σ (split r) y)) := by
  have hm := clock_mono d
  have hc := Control.const (S := S) hm (coef_size d hDB b)
  exact ((hc.mul hm (multiplier_control d (List.mem_filter.mp hr).1 σ (split r) S)).mul hm
    (projected_control d hβ hDB hr σ S ho)).widen hm (le_max_right _ _)

private theorem weight_size (d : Row) {β : ℝ} (hDB : d.Q.beta = β) (b : Mode)
    {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (σ : Times) :
    |scalar d b r σ| ≤ windowCap β := by
  rw [scalar_eq_ite]
  split_ifs
  · have hm := (multiplier_control d hr σ 0 univ).size (σ 0) (mem_univ _)
    have hup : Function.update σ 0 (σ 0) = σ := Function.update_eq_self _ _
    rw [hup] at hm
    have hs : |projectedScalarFactor d.D left right 0 1 (r.tree.retimeClocks σ)| ≤ scalarCap β :=
      (Real.norm_eq_abs _ ▸ projectedScalarFactor_bound _ _ _ _ _ _).trans (le_max_left _ _)
    unfold rawCoeff
    rw [abs_mul, abs_mul]
    have huv := mul_le_mul (coef_size d hDB b) hm (abs_nonneg _) (by positivity : 0 ≤ β ^ 4)
    have hb := mul_le_mul huv hs (abs_nonneg _) (by positivity)
    exact hb.trans (le_max_of_le_right (by
      have hnonneg : 0 ≤ β ^ 4 * ((2 * (14 : ℝ)) ^ (4 : ℕ)) * scalarCap β :=
        mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left _ _))
      linarith only [hnonneg]))
  · exact (by norm_num : |(0 : ℝ)| ≤ 1).trans (le_max_left _ _)

private theorem avoid_free (d : Row) (q : Level) : ∀ᵐ y ∂freeMeasure d.D, y ≠ q := by
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_eq_eq_singleton] using
    trialFree_atomless d.D d.hc.monotone d.geo.mass q

private theorem measurable_slice {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (f : A → B → C) (hf : Measurable (Function.uncurry f)) (b : B) :
    Measurable (fun a => f a b) :=
  hf.comp (measurable_id.prodMk measurable_const)

private theorem window_constant (d : Row) {β t : ℝ} (hDB : d.Q.beta = β) (ht : windowCap β ≤ t)
    (b : Mode) (h : ℝ) {r : Rte} (hr : r ∈ panels) (u : Slots r) (h1 : split r = stamp 1) :
    Window d t (weight d b h r u) := by
  have hw (z : LongList) (y : Level) : weight d b h r u z y = weight d b h r u z 0 := by
    unfold weight
    congr 1
    funext q
    simp only [assign, h1]
    by_cases hq : q = stamp 1 <;> simp [hq]
  have hslice := measurable_slice (weight d b h r u) (weight_meas d b h r u) 0
  have ha : Measurable (Function.uncurry (fun z (_ : Level) => weight d b h r u z 0)) :=
    hslice.comp (measurable_fst : Measurable (Prod.fst : LongList × Level → LongList))
  refine ⟨weight_meas d b h r u, fun _ => 0, fun _ => 1, fun z _ => weight d b h r u z 0,
    measurable_const, measurable_const, ha, ?_, ?_, ?_⟩
  · intro z _
    exact (weight_size d hDB b (List.mem_filter.mp hr).1 _).trans ht
  · intro z x y hxy
    change |weight d b h r u z 0 - weight d b h r u z 0| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg (zero_le_one.trans ((le_max_left _ _).trans ht))
      (sub_nonneg.mpr (clock_mono d hxy))
  · intro z _
    exact Filter.Eventually.of_forall fun y => by
      have hy : y ∈ Icc (0 : Level) 1 := ⟨y.property.1, y.property.2⟩
      rw [Set.indicator_of_mem hy]
      exact hw z y

private def windowInterval (E : LongList → Level × Level) (z : LongList) : Set Level :=
  Icc (E z).1 (E z).2

private def extension (E : LongList → Level × Level) (f : LongList → Level → ℝ)
    (z : LongList) (y : Level) : ℝ :=
  if z.2 ≤ z.1 ∧ (E z).1 < (E z).2 then f z (clampLevel (E z).1 (E z).2 y) else 0

private theorem extension_meas {E : LongList → Level × Level} (hE : Measurable E)
    {f : LongList → Level → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (extension E f)) := by
  have hvalid : MeasurableSet {z : LongList | z.2 ≤ z.1 ∧ (E z).1 < (E z).2} :=
    (measurableSet_le (α := Level) measurable_snd measurable_fst).inter
      (measurableSet_lt (α := Level) hE.fst hE.snd)
  have hclamp : Measurable (fun v : LongList × Level => clampLevel (E v.1).1 (E v.1).2 v.2) :=
    (hE.fst.comp measurable_fst).max ((hE.snd.comp measurable_fst).min measurable_snd)
  exact Measurable.ite (hvalid.preimage measurable_fst)
    (hf.comp (measurable_fst.prodMk hclamp)) measurable_const

private theorem extension_control (d : Row) {t : ℝ} (ht : 0 ≤ t)
    (E : LongList → Level × Level) (f : LongList → Level → ℝ)
    (hf : ∀ z, z.2 ≤ z.1 → Control (clockSum d) (windowInterval E z) t (f z))
    (z : LongList) : Control (clockSum d) univ t (extension E f z) := by
  by_cases hz : z.2 ≤ z.1 ∧ (E z).1 < (E z).2
  · rw [show extension E f z = (fun y => f z (clampLevel (E z).1 (E z).2 y)) from
      funext fun _ => ite_eq_left hz]
    refine ⟨ht, fun x _ => (hf z hz.1).size _ (clampLevel_mem hz.2.le x), ?_⟩
    intro x _ y _ hxy
    have hx := clampLevel_mem hz.2.le x
    have hy := clampLevel_mem hz.2.le y
    exact ((hf z hz.1).inc _ hx _ hy (clampLevel_mono _ _ hxy)).trans
      (mul_le_mul_of_nonneg_left (clampLevel_inc_le (summedClock d) (E z).1 (E z).2 x y hxy) ht)
  · rw [show extension E f z = (fun _ => 0) from funext fun _ => ite_eq_right hz]
    exact Control.const (clock_mono d) (by simpa only [abs_zero] using ht)

private theorem extension_indicator (E : LongList → Level × Level) (f : LongList → Level → ℝ)
    {z : LongList} (hz : z.2 ≤ z.1) {y : Level} (hleft : y ≠ (E z).1) (hright : y ≠ (E z).2) :
    (windowInterval E z).indicator (extension E f z) y =
      if y ∈ Ioo (E z).1 (E z).2 then f z y else 0 := by
  have hmem : y ∈ windowInterval E z ↔ y ∈ Ioo (E z).1 (E z).2 :=
    ⟨fun hy => ⟨lt_of_le_of_ne hy.1 hleft.symm, lt_of_le_of_ne hy.2 hright⟩,
      fun hy => Ioo_subset_Icc_self hy⟩
  by_cases hy : y ∈ Ioo (E z).1 (E z).2
  · have hv : z.2 ≤ z.1 ∧ (E z).1 < (E z).2 := ⟨hz, hy.1.trans hy.2⟩
    rw [ite_eq_left hy, Set.indicator_of_mem (hmem.mpr hy)]
    simp only [extension, ite_eq_left hv, clampLevel_eq (hmem.mpr hy)]
  · rw [ite_eq_right hy, Set.indicator_of_notMem (mt hmem.mp hy)]

private def routeEnds (r : Rte) (σ : Times) : Level × Level :=
  cuts σ (split r) (r.draws.flatMap drawCuts)

private theorem moving_order (d : Row) (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Rte} (hr : r ∈ panels) (h0 : ¬SKSharp.Long.Spine.old r) (h1 : split r ≠ stamp 1)
    (u : Slots r) {z : LongList} (hz : z.2 ≤ z.1)
    {y : Level} (hy : y ∈ windowInterval (fun z => routeEnds r (assign d b h r u z 0)) z) :
    Deletion.Ordered 0 (r.tree.retimeClocks (Function.update (assign d b h r u z 0) (split r) y)) := by
  rw [← assign_as_update d b h r u h0 h1]
  have hc : ∀ v ∈ r.draws.flatMap drawCuts,
      assign d b h r u z y v.1 ≤ assign d b h r u z y v.2 := by
    rw [assign_as_update d b h r u h0 h1 z y]
    exact cuts_closed (assign d b h r u z 0) (split r) _ hy
  exact (weak_route _ (List.mem_filter.mp hr).1 (initial_order d b hh hr u hz y) hc).mono
    (assign d b h r u z y 0).property.1

private theorem moving_control (d : Row) {β t : ℝ} (hβ : 0 ≤ β) (hDB : d.Q.beta = β)
    (ht : windowCap β ≤ t) (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Rte} (hr : r ∈ panels) (h0 : ¬SKSharp.Long.Spine.old r) (h1 : split r ≠ stamp 1)
    (u : Slots r) (z : LongList) (hz : z.2 ≤ z.1) :
    Control (clockSum d) (windowInterval (fun z => routeEnds r (assign d b h r u z 0)) z) t
      (fun y => rawCoeff d b r (assign d b h r u z y)) := by
  have he : (fun y => rawCoeff d b r (assign d b h r u z y)) =
      (fun y => rawCoeff d b r (Function.update (assign d b h r u z 0) (split r) y)) :=
    funext (fun y => congrArg (rawCoeff d b r) (assign_as_update d b h r u h0 h1 z y))
  rw [he]
  exact (raw_control d hβ hDB b hr (assign d b h r u z 0) _
    (fun _ hy => moving_order d b hh hr h0 h1 u hz hy)).widen (clock_mono d) ht

private theorem moving_repr (d : Row) (b : Mode) (h : ℝ) {r : Rte}
    (h0 : ¬SKSharp.Long.Spine.old r) (h1 : split r ≠ stamp 1) (u : Slots r)
    (z : LongList) (hz : z.2 ≤ z.1) :
    let E := fun z => routeEnds r (assign d b h r u z 0)
    let f := fun z y => rawCoeff d b r (assign d b h r u z y)
    ∀ᵐ y ∂freeMeasure d.D, weight d b h r u z y = (windowInterval E z).indicator (extension E f z) y := by
  intro E f
  filter_upwards [avoid_free d 0, avoid_free d 1, avoid_free d (E z).1, avoid_free d (E z).2]
    with y hy0 hy1 hyl hyv
  have hy01 : y ∈ Ioo (0 : Level) 1 :=
    ⟨lt_of_le_of_ne y.property.1 hy0.symm, lt_of_le_of_ne y.property.2 hy1⟩
  have hg : r.allowed (assign d b h r u z y) ↔ y ∈ Ioo (E z).1 (E z).2 := by
    rw [route_allows_cuts, assign_as_update d b h r u h0 h1 z y]
    exact cuts_open (assign d b h r u z 0) (split r) _ hy01
  rw [extension_indicator E f hz hyl hyv]
  change scalar d b r (assign d b h r u z y) =
    if y ∈ Ioo (E z).1 (E z).2 then rawCoeff d b r (assign d b h r u z y) else 0
  rw [scalar_eq_ite]
  by_cases hy : y ∈ Ioo (E z).1 (E z).2
  · rw [ite_eq_left (hg.mpr hy), ite_eq_left hy]
  · rw [ite_eq_right (mt hg.mp hy), ite_eq_right hy]

private theorem moving_ends_meas (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r) :
    Measurable (fun z : LongList => routeEnds r (assign d b h r u z 0)) := by
  have hm := measurable_slice (assign d b h r u) (assign_measurable d b h r u) 0
  exact cuts_meas _ _ _ (fun q => (measurable_pi_apply q).comp hm)

private theorem window_moving (d : Row) {β t : ℝ} (hβ : 0 ≤ β) (hDB : d.Q.beta = β)
    (ht : windowCap β ≤ t) (b : Mode) (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1)
    {r : Rte} (hr : r ∈ panels) (h0 : ¬SKSharp.Long.Spine.old r) (h1 : split r ≠ stamp 1)
    (u : Slots r) : Window d t (weight d b h r u) := by
  let E (z : LongList) := routeEnds r (assign d b h r u z 0)
  let f (z : LongList) (y : Level) := rawCoeff d b r (assign d b h r u z y)
  have hE : Measurable E := moving_ends_meas d b h r u
  have hf : Measurable (Function.uncurry f) := (raw_meas d b r).comp (assign_measurable d b h r u)
  have hc := extension_control d (zero_le_one.trans ((le_max_left _ _).trans ht)) E f
    (moving_control d hβ hDB ht b hh hr h0 h1 u)
  refine ⟨weight_meas d b h r u, (fun z => (E z).1), (fun z => (E z).2), extension E f,
    hE.fst, hE.snd, extension_meas hE hf, ?_, ?_, ?_⟩
  · exact fun z y => (hc z).size y (mem_univ y)
  · exact fun z x y hxy => (hc z).inc x (mem_univ x) y (mem_univ y) hxy
  · exact fun z hz => moving_repr d b h h0 h1 u z hz.2.1

public theorem SpineWindow : SKSharp.Long.Spine.WindowStatement := by
  intro _
  unfold Across
  intro β hβ K R hR
  refine ⟨windowCap β, 0, le_max_left _ _, le_rfl, Filter.Eventually.of_forall ?_⟩
  intro n d hdβ _ _ _ t ht _
  have hDB : d.Q.beta = β := d.hDB.trans hdβ
  have ht' : windowCap β ≤ t := by simpa only [Real.rpow_zero, mul_one] using ht
  intro b h hh r hr h0
  apply Filter.Eventually.of_forall
  intro u
  by_cases h1 : split r = stamp 1
  · exact window_constant d hDB ht' b h hr u h1
  · exact window_moving d (by linarith) hDB ht' b h hh hr h0 h1 u

end

end SKSharp.Long.Proofs
