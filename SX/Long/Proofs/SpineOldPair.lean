module
public import SX.Long.Statements.SpineThermal
import PlacementCombPrune
import ShortMixedResidualPayoff
import ShortMixedJointFork
import ShortMixedAnchorForkRead
import EnergySpineNamedPlacement
import EnergyDrawThermalLaw

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open Thermal UpperFlank Scalar
open SKSharp.Long.Spine hiding old

noncomputable section

private abbrev pastName (b : Bool) : O := (some 0, b)
private abbrev anchor : N := .inl SKSharp.Long.Spine.left

@[simp] private theorem stamp_eq_iff {i j : Fin 6} : stamp i = stamp j ↔ i = j := by
  constructor
  · intro h
    have hv : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have hij : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast hij)
  · rintro rfl
    rfl

private theorem stamp_pos (i : Fin 6) : 0 < stamp i := by
  change (0 : ℝ) < ((i.val : ℝ) + 1) / 8
  positivity

private theorem stamp_lt_one (i : Fin 6) : stamp i < 1 := by
  change ((i.val : ℝ) + 1) / 8 < 1
  have hi : (i.val : ℝ) < 6 := by exact_mod_cast i.isLt
  linarith

@[simp] private theorem stamp_ne_zero (i : Fin 6) : stamp i ≠ 0 := (stamp_pos i).ne'
@[simp] private theorem stamp_ne_one (i : Fin 6) : stamp i ≠ 1 := (stamp_lt_one i).ne

private theorem initial_eq :
    SKSharp.Long.Spine.initial = .fork (stamp 0) (.cons (twig (.inl (pastName false)))
      (.cons (twig (.inl (pastName true))) (.cons
        (.fork (stamp 1) (.cons (twig anchor)
          (.cons (twig (.inl SKSharp.Long.Spine.right)) .nil))) .nil))) := rfl

private theorem initial_slots :
    SKSharp.Long.Spine.initial.windowForks univ = stamp 0 ::ₘ stamp 1 ::ₘ 0 := by
  simp [initial_eq, windowForks, CompactForest.windowForks, twig]

private theorem unused_initial : Unused (0 : Level) SKSharp.Long.Spine.initial insertions := by
  refine ⟨by simp [insertions], ?_⟩
  intro z hz
  simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp [initial_eq, forkNodes, forestForkNodes, twig]

private theorem route_labels {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels = mark 0 false ::ₘ mark 0 true ::ₘ mark 1 false ::ₘ mark 1 true ::ₘ
      .inl (pastName false) ::ₘ .inl (pastName true) ::ₘ anchor ::ₘ
        .inl SKSharp.Long.Spine.right ::ₘ 0 := by
  rw [route_names hr]
  decide

private theorem route_nodup {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels.Nodup := by
  rw [route_labels hr]
  simp [mark, anchor, SKSharp.Long.Spine.left, SKSharp.Long.Spine.right]

private theorem route_below_old {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    {k : Fin 6} {o : O} {D : Prop} (hb : Below (stamp k) (.inl o) D SKSharp.Long.Spine.initial)
    (hk : k = 0 ∨ k = 1) : Below (stamp k) (.inl o) D r.tree := by
  apply hb.route hr
  intro z hz
  rcases hk with rfl | rfl <;>
    simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl <;> simp [mark]

private theorem anchor_below {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    {k : Fin 6} (hk : k = 0 ∨ k = 1) : Below (stamp k) anchor True r.tree := by
  apply route_below_old hr _ hk
  rcases hk with rfl | rfl <;>
    simp [initial_eq, Below, BelowForest, forestLabels, labels, twig]

private theorem past_outside {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    (b : Bool) : Below (stamp 1) (.inl (pastName b)) False r.tree := by
  apply route_below_old hr _ (Or.inr rfl)
  simp [initial_eq, Below, BelowForest, forestLabels, labels, twig, anchor,
    SKSharp.Long.Spine.left, SKSharp.Long.Spine.right]

private theorem assign_endpoint (d : Row) (b : Mode) (h : ℝ) (r : Rte)
    (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (u : Slots r) (z : LongList)
    (ho : SKSharp.Long.Spine.old r) {p : Level} (hp : p = 0 ∨ p = 1) :
    assign d b h r u z z.2 p = p := by
  have hn (x : Level) (hx : x = 0 ∨ x = 1) : x ∉ SKSharp.Long.Spine.outerSlots r := by
    intro hm
    have hf := (freeSlots_sub hr).subset (List.mem_toFinset.mp (Finset.mem_erase.mp hm).2)
    rcases hx with rfl | rfl
    · simp [insertions, Ne.symm] at hf
    · simp [insertions, Ne.symm] at hf
  unfold SKSharp.Long.Spine.old at ho
  have hnp := hn p hp
  have hneq (i : Fin 6) : p ≠ stamp i := hp.elim
    (fun he => he.symm ▸ (stamp_ne_zero i).symm)
    (fun he => he.symm ▸ (stamp_ne_one i).symm)
  simp [assign, ho, hneq, hnp]

private theorem clock_range (d : Row) (z : LongList) (hz : Good d z) (b : Mode) (h : ℝ)
    (hh : h ∈ Icc (0 : ℝ) 1) : z.2 ≤ clockAt d b h z ∧ clockAt d b h z ≤ z.1 := by
  cases b
  · let v := trialClockEquiv d.D d.hc
    let m := (1 - h) * (varianceMap d.D z.2 : ℝ) + h * (varianceMap d.D z.1 : ℝ)
    have hv := trialClockEquiv_strictMono d.D d.hc
    have h12 : (varianceMap d.D z.2 : ℝ) ≤ (varianceMap d.D z.1 : ℝ) := by
      have hle := hv.monotone hz.2.1
      rwa [trialClockEquiv_eq] at hle
    have hlo : (varianceMap d.D z.2 : ℝ) ≤ m := by
      dsimp [m]
      nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr h12)]
    have hhi : m ≤ (varianceMap d.D z.1 : ℝ) := by
      dsimp [m]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr h12)]
    have hm : m ∈ Icc (0 : ℝ) 1 :=
      ⟨(varianceMap d.D z.2).2.1.trans hlo, hhi.trans (varianceMap d.D z.1).2.2⟩
    have hk : ((kernelLevel m : Level) : ℝ) = m := congrArg Subtype.val (projIcc_of_mem zero_le_one hm)
    change z.2 ≤ v.symm (kernelLevel m) ∧ v.symm (kernelLevel m) ≤ z.1
    refine ⟨hv.le_iff_le.mp ?_, hv.le_iff_le.mp ?_⟩
    · change v z.2 ≤ v (v.symm (kernelLevel m))
      rw [Homeomorph.apply_symm_apply]
      change (v z.2 : ℝ) ≤ (kernelLevel m : ℝ)
      simpa only [v, trialClockEquiv_eq, hk] using hlo
    · change v (v.symm (kernelLevel m)) ≤ v z.1
      rw [Homeomorph.apply_symm_apply]
      change (kernelLevel m : ℝ) ≤ (v z.1 : ℝ)
      simpa only [v, trialClockEquiv_eq, hk] using hhi
  · exact ⟨hz.2.1, le_rfl⟩

private theorem forward_fork {X : Type} (a p : Level) (P : CompactForest X) :
    (.fork p P : CompactTree X).forward a ↔ a ≤ p ∧ P.forward p := Iff.rfl

private theorem forward_cons {X : Type} (p : Level) (T : CompactTree X) (P : CompactForest X) :
    (.cons T P : CompactForest X).forward p ↔ T.forward p ∧ P.forward p := Iff.rfl

mutual
  private theorem forward_step {X : Type} (σ : Times) (x : X) (u a : Level) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) (ha : s.draw.Allows σ)
      (ho : (T.retimeClocks σ).forward (σ a)) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨v, hv, rfl⟩ | rfl | rfl
      · exact ⟨ho.1, forward_forest_step σ x u p cs hv ha ho.2⟩
      · exact ⟨ho.1, trivial, ho.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, ho.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_forest_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (P : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a P)
      (ha : s.draw.Allows σ) (ho : (P.retimeClocks σ).forward (σ a)) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨forward_step σ x u a T hv ha ho.1, ho.2⟩
      · exact ⟨ho.1, forward_forest_step σ x u a P hv ha ho.2⟩
  termination_by structural P
end

private theorem forward_route {X : Type} (σ : Times) {l : List (X × Level)}
    {T : CompactTree X} {r : Route X} {a : Level} (hr : r ∈ routes a l T)
    (ha : r.allowed σ) (ho : (T.retimeClocks σ).forward (σ a)) :
    (r.tree.retimeClocks σ).forward (σ a) := by
  induction l generalizing T r with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst r
    exact ho
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hr
    obtain ⟨s, hs, hs'⟩ := List.mem_flatMap.mp hr
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hs'
    exact ih (r := R) hR (fun v hv => ha v (List.mem_cons_of_mem _ hv))
      (forward_step σ x u a T hs (ha _ (List.mem_cons_self ..)) ho)

private theorem separated_retime {X : Type} (σ : Times) (x y : X) (P : CompactForest X)
    (h : separatedAtFork x y P) : separatedAtFork x y (P.retimeClocks σ) := by
  cases P with
  | nil => trivial
  | cons T P =>
    refine ⟨?_, separated_retime σ x y P h.2⟩
    simpa only [CompactTree.retime_labels] using h.1
termination_by structural P

private theorem separated_of_level {X : Type} (p : Level) (hp : p < 1) (x y : X)
    (P : CompactForest X) (hP : p ∉ forestForkNodes P)
    (h : sharedLevelForest x y p P = p) : separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons T P =>
    simp only [forestForkNodes, Finset.mem_union, not_or] at hP
    by_cases ht : x ∈ T.labels ∧ y ∈ T.labels
    · simp only [sharedLevelForest, ite_eq_left ht] at h
      exact (T.sharedLevel_ne_noClock p hp x y hP.1 h).elim
    · exact ⟨ht, separated_of_level p hp x y P hP.2 (by simpa only [sharedLevelForest, ht, ite_false] using h)⟩
termination_by structural P

private theorem symbolic_fork {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    {k : Fin 6} (hk : k = 0 ∨ k = 1) {i : ℕ} (hi : i = 0 ∨ i = 1)
    (hl : r.tree.sharedLevel (mark i false) (mark i true) = stamp k) :
    ∃ (S : Heat.Spine N) (P : CompactForest N), r.tree = S.plug (.fork (stamp k) P) ∧
      anchor ∈ forestLabels P ∧ (∀ e, mark i e ∈ forestLabels P) ∧
      separatedAtFork (mark i false) (mark i true) P ∧
        (k = 1 → ∀ e, Sum.inl (pastName e) ∈ S.labels) := by
  have hd := route_unique_clocks unused_initial hr (by simp [initial_slots])
  have hp : stamp k ∈ r.tree.forkNodes := (route_has_slot hr _).mpr (.inr (by
    rcases hk with rfl | rfl <;> simp [initial_eq, forkNodes, forestForkNodes, twig]))
  obtain ⟨S, P, he, hS, hP⟩ := r.tree.windowFork_unique_spine {stamp k} _ (unique_slot hd hp)
  have hn : (S.plug (.fork (stamp k) P)).labels.Nodup := he ▸ route_nodup hr
  have hm : ∀ e, mark i e ∈ r.tree.labels := by
    intro e
    rcases hi with rfl | rfl <;> cases e <;> simp [route_labels hr]
  have hBoth : mark i false ∈ forestLabels P ∧ mark i true ∈ forestLabels P := by
    by_cases h : S = .hole
    · subst S
      rw [he] at hm
      exact ⟨hm false, hm true⟩
    · by_contra hn'
      exact S.sharedLevel_ne_plug_of_absent (stamp k) (stamp_lt_one k) (.fork (stamp k) P)
        (mark i false) (mark i true) (S.excludesClock_of_avoidsWindow _ _ (by simp) hS) hn' h
        (he ▸ hl)
  have hY := S.omitsOutside_of_plug_nodup (.fork (stamp k) P) hn hBoth.2
  have hL := S.sharedLevel_plug (.fork (stamp k) P) (mark i false) (mark i true) hBoth.1 hBoth.2 hY
  have hp' : stamp k ∉ forestForkNodes P := by
    intro hc
    have hw := (P.mem_windowForks {stamp k} (stamp k)).mpr ⟨by simp, hc⟩
    simp [hP] at hw
  refine ⟨S, P, he, (Below.in_fork S (he ▸ anchor_below hr hk)).mpr trivial,
    fun e => Bool.rec hBoth.1 hBoth.2 e, ?_, ?_⟩
  · apply separated_of_level (stamp k) (stamp_lt_one k) _ _ P hp'
    exact hL.symm.trans (he ▸ hl)
  · rintro rfl e
    have hmem : Sum.inl (pastName e) ∈ r.tree.labels := by cases e <;> simp [route_labels hr]
    exact (he ▸ past_outside hr e).exterior S (he ▸ hmem)

private def pastPair : Finset N := {Sum.inl (pastName false), Sum.inl (pastName true)}

private def oldStem (q : Level) : Heat.Spine N :=
  .fork q (Heat.Spine.two (.inl (pastName false)) (.inl (pastName true))) .hole .nil

private abbrev anchorLeaf : Multiset N := anchor ::ₘ 0

private def keepPast (x : N) : Prop := x ∈ pastPair ∨ x = anchor

private theorem trim_past {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    (σ : Times) : (r.tree.retimeClocks σ).trimKeep keepPast =
      some ((oldStem (σ (stamp 0))).plug (.leaf anchorLeaf)) := by
  have hk : ∀ z ∈ insertions, ¬ keepPast z.1 := by
    intro z hz
    simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [keepPast, pastPair, anchor, mark]
  rw [r.tree.retime_trim, route_prune hk hr, initial_eq]
  simp [keepPast, pastPair, anchor, SKSharp.Long.Spine.left, SKSharp.Long.Spine.right,
    CompactTree.trimKeep, CompactForest.trimKeep, twig,
    CompactTree.retimeClocks, CompactForest.retimeClocks, oldStem, Heat.Spine.two,
    Heat.Spine.plug, CompactForest.append]

private theorem panel_marks {r : Rte} (hr : r ∈ panels) :
    (¬ r.tree.shareLeaf (mark 0 false) (mark 0 true)) ∧
    (¬ r.tree.shareLeaf (mark 1 false) (mark 1 true)) ∧
    r.tree.sharedLevel (mark 1 false) (mark 1 true) = stamp 1 := by
  have hLive : live r := of_decide_eq_true (List.mem_filter.mp hr).2
  refine ⟨hLive.1, ?_⟩
  have hGate := hLive.2
  by_cases hs : r.tree.shareLeaf (mark 1 false) (mark 1 true)
  · simp [clockGateProduct, mixedSplitGates, clockGateFactor, hs] at hGate
  refine ⟨hs, ?_⟩
  by_contra hn
  simp [clockGateProduct, mixedSplitGates, clockGateFactor, hardClockGate, hs, hn] at hGate

private structure PairFork (T : Tree) (p : Level) (i : ℕ) where
  stem : Heat.Spine N
  children : CompactForest N
  tree_eq : T = stem.plug (.fork p children)
  anchor_mem : anchor ∈ forestLabels children
  pair_mem : ∀ e, mark i e ∈ forestLabels children
  separated : separatedAtFork (mark i false) (mark i true) children

private theorem place_pair_fork {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    (σ : Times) {k : Fin 6} (hk : k = 0 ∨ k = 1) {i : ℕ} (hi : i = 0 ∨ i = 1)
    (hl : r.tree.sharedLevel (mark i false) (mark i true) = stamp k) :
    ∃ F : PairFork (r.tree.retimeClocks σ) (σ (stamp k)) i,
      k = 1 → ∀ e, Sum.inl (pastName e) ∈ F.stem.labels := by
  obtain ⟨S, P, he, ha, hm, hsep, hside⟩ := symbolic_fork hr hk hi hl
  let F : PairFork (r.tree.retimeClocks σ) (σ (stamp k)) i :=
    ⟨S.retimeClocks σ, P.retimeClocks σ,
      by rw [he, Heat.Spine.retime_plug]; rfl,
      by simpa only [CompactForest.retime_labels] using ha,
      fun e => by simpa only [CompactForest.retime_labels] using hm e,
      separated_retime σ _ _ P hsep⟩
  exact ⟨F, fun hk e => by simpa only [F, Heat.Spine.retime_labels] using hside hk e⟩

private structure OldPlacement (T : Tree) (q p : Level) : Prop where
  forward : T.forward 0
  nodup : T.labels.Nodup
  oldFork : Nonempty (PairFork T q 0)
  currentFork : ∃ F : PairFork T p 1, ∀ e, Sum.inl (pastName e) ∈ F.stem.labels
  oldLevel : T.sharedLevel (mark 0 false) (mark 0 true) = q
  currentLevel : T.sharedLevel (mark 1 false) (mark 1 true) = p
  oldSeparate : ¬ T.shareLeaf (mark 0 false) (mark 0 true)
  currentSeparate : ¬ T.shareLeaf (mark 1 false) (mark 1 true)
  trimmed : T.trimKeep keepPast = some ((oldStem q).plug (.leaf anchorLeaf))

private theorem old_placement (d : Row) (b : Mode) (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1)
    (r : Rte) (hr : r ∈ panels) (ho : SKSharp.Long.Spine.old r)
    (u : Slots r) (z : LongList) (hz : Good d z) (hw : weight d b h r u z z.2 ≠ 0) :
    OldPlacement (r.tree.retimeClocks (assign d b h r u z z.2)) z.2 (clockAt d b h z) := by
  let σ := assign d b h r u z z.2
  have hR := (List.mem_filter.mp hr).1
  have h0 : σ 0 = 0 := assign_endpoint d b h r hR u z ho (Or.inl rfl)
  have h1 : σ 1 = 1 := assign_endpoint d b h r hR u z ho (Or.inr rfl)
  have hq : σ (stamp 0) = z.2 := by simp [σ, assign]
  have hp : σ (stamp 1) = clockAt d b h z := by simp [σ, assign]
  have ha : r.allowed σ := by
    by_contra hn
    apply hw
    change (coef d b * r.factor (.ofFree d.D.s (freeMeasure d.D)) σ) *
      projectedScalarFactor d.D SKSharp.Long.Spine.left SKSharp.Long.Spine.right 0 1
        (r.tree.retimeClocks σ) = 0
    simp only [Route.factor_eq, ite_eq_right hn, mul_zero, zero_mul]
  have hqp : σ (stamp 0) ≤ σ (stamp 1) := hq.symm ▸ hp.symm ▸ (clock_range d z hz b h hh).1
  have hbase : (SKSharp.Long.Spine.initial.retimeClocks σ).forward (σ 0) := by
    rw [initial_eq]
    exact ⟨h0.symm ▸ (zero_le : (0 : Level) ≤ σ (stamp 0)), trivial, trivial, ⟨hqp, trivial, trivial, trivial⟩, trivial⟩
  obtain ⟨hSep0, hSep1, hLev1⟩ := panel_marks hr
  have hLev0 : r.tree.sharedLevel (mark 0 false) (mark 0 true) = stamp 0 := ho
  obtain ⟨F0, _⟩ := place_pair_fork hR σ (Or.inl rfl) (Or.inl rfl) hLev0
  obtain ⟨F1, hside⟩ := place_pair_fork hR σ (Or.inr rfl) (Or.inr rfl) hLev1
  have hF : ∃ F : PairFork (r.tree.retimeClocks σ) (clockAt d b h z) 1,
      ∀ e, Sum.inl (pastName e) ∈ F.stem.labels := by
    rw [← hp]
    exact ⟨F1, hside rfl⟩
  have hF0 : Nonempty (PairFork (r.tree.retimeClocks σ) z.2 0) := by
    rw [← hq]
    exact ⟨F0⟩
  refine ⟨h0 ▸ forward_route σ hR ha hbase, by simpa using route_nodup hR,
    hF0, hF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CompactTree.retime_sharedLevel σ h1, hLev0, hq]
  · rw [CompactTree.retime_sharedLevel σ h1, hLev1, hp]
  · simpa only [CompactTree.retime_shareLeaf] using hSep0
  · simpa only [CompactTree.retime_shareLeaf] using hSep1
  · simpa only [hq] using trim_past hR σ

local instance : DecidableEq N := Classical.decEq _

private structure Anchoring (T : Tree) where
  stem : Heat.Spine N
  terminal : Multiset N
  tree_eq : T = stem.plug (.leaf terminal)
  anchor_mem : anchor ∈ terminal
  forward : T.forward 0
  nodup : T.labels.Nodup

private abbrev NativePath (D : Trial) := AnisotropicDisorderBrownianSample D.N

private abbrev aRead (D : Trial) {T : Tree} (A : Anchoring T) (M : Finset N) :=
  fun v : AnchoredOutcome D A.stem =>
    readNames M (A.stem.sideSpinShape A.terminal) (A.stem.readSideSpin A.terminal v)

private abbrev fRead (D : Trial) {T : Tree} {p : Level} {i : ℕ}
    (F : PairFork T p i) (M : Finset N) :=
  fun v : Heat.Spine.ForkSample D.N F.stem F.children =>
    readNames M (F.stem.continuationShape (.fork p F.children)) (F.stem.readFork p F.children v)

private theorem measurable_aRead (D : Trial) {T : Tree} (A : Anchoring T) (M : Finset N) :
    Measurable (aRead D A M) := by
  let _ := outcomeSingleton (S := Configuration D.N) (A.stem.sideSpinShape A.terminal)
  exact (measurable_of_finite (readNames M (A.stem.sideSpinShape A.terminal) :
    Outcome (Configuration D.N) _ → _)).comp (A.stem.readSideSpin_measurable A.terminal)

private theorem measurable_fRead (D : Trial) {T : Tree} {p : Level} {i : ℕ}
    (F : PairFork T p i) (M : Finset N) : Measurable (fRead D F M) := by
  let _ := outcomeSingleton (S := Configuration D.N) (F.stem.continuationShape (.fork p F.children))
  exact (measurable_of_finite (readNames M (F.stem.continuationShape (.fork p F.children)) :
    Outcome (Configuration D.N) _ → _)).comp (F.stem.readFork_measurable p F.children)

private theorem anchor_eval (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ T.labels)
    (F : Assignment (Configuration D.N) M → ℝ) (W : NativePath D → ℝ)
    (hW : Measurable W) {K : ℝ} (hb : ∀ ω, ‖W ω‖ ≤ K) :
    T.anchoredNamed (trialCompleted D ht) D.profile.val D.s anchor M F W =
      ∫ v, W v.1.1 * F (aRead D A M v) ∂anchoredLaw D ht A.stem := by
  have hn : (A.stem.plug (.leaf A.terminal)).labels.Nodup := A.tree_eq ▸ A.nodup
  have hf := A.stem.focus_plug anchor A.terminal A.anchor_mem
    (A.stem.omitsOutside_of_plug_nodup (.leaf A.terminal) hn A.anchor_mem)
  have hc (x : N) (hx : x ∈ M) : (A.stem.plug (.leaf A.terminal)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (A.tree_eq ▸ hM x hx)
  conv_lhs =>
    rw [A.tree_eq, CompactTree.anchoredNamed, hf, Option.elim_some]
  exact A.stem.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A.terminal
    M F W hW hb hc

private def readIndicator {V : Type} (a v : V) : ℝ :=
  if v = a then 1 else 0

private theorem integrate_finite_read {Ω E V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → E) (read : Ω → V) (hm : Measurable read) (H : E → V → ℝ)
    (hH : ∀ a, Measurable (fun z => H (path z) a)) {K : ℝ} (hK : ∀ z a, ‖H (path z) a‖ ≤ K) :
    (∫ z, H (path z) (read z) ∂μ) =
      ∑ a, ∫ z, H (path z) a * readIndicator a (read z) ∂μ := by
  classical
  let f (a : V) (z : Ω) := H (path z) a * readIndicator a (read z)
  have hi (a : V) : Integrable (f a) μ := by
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => readIndicator a (read z)) from Measurable.ite
      (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
      K (.of_forall (fun z => ?_))
    by_cases he : read z = a
    · simpa [f, readIndicator, he] using hK z a
    · simpa [f, readIndicator, he] using (norm_nonneg (H (path z) a)).trans (hK z a)
  have he (z : Ω) : H (path z) (read z) = ∑ a, f a z := by
    rw [Finset.sum_eq_single (read z)]
    · simp [f, readIndicator]
    · intro a _ ha
      simp [f, readIndicator, ha.symm]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun a _ => hi a)

private theorem anchor_fork_integral (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T)
    {p : Level} {i : ℕ} (F : PairFork T p i)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ T.labels)
    (H : NativePath D → Assignment (Configuration D.N) M → ℝ)
    (hH : ∀ a, Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω a))
    {K : ℝ} (hK : ∀ ω a, ‖H ω a‖ ≤ K) :
    (∫ v, H v.1.1 (aRead D A M v) ∂anchoredLaw D ht A.stem) =
      ∫ v, H v.1 (fRead D F M v) ∂F.stem.forkLaw (trialCompleted D ht) D.profile.val D.s p F.children := by
  let _ := anchoredLaw_probability D ht A.stem
  let _ := F.stem.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p F.children
  have hHm (a : Assignment (Configuration D.N) M) : Measurable (fun ω => H ω a) :=
    (hH a).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hmA : Measurable (fun v : AnchoredOutcome D A.stem => v.1.1) := measurable_fst.fst
  have hmF : Measurable (fun v : Heat.Spine.ForkSample D.N F.stem F.children => v.1) := measurable_fst
  rw [integrate_finite_read (anchoredLaw D ht A.stem) _ _ (measurable_aRead D A M) H
      (fun a => (hHm a).comp hmA) (fun v a => hK v.1.1 a),
    integrate_finite_read (F.stem.forkLaw (trialCompleted D ht) D.profile.val D.s p F.children)
      _ _ (measurable_fRead D F M) H (fun a => (hHm a).comp hmF) (fun v a => hK v.1 a)]
  apply Finset.sum_congr rfl
  intro a _
  let f := readIndicator a
  have hc (x : N) (hx : x ∈ M) : (F.stem.plug (.fork p F.children)).labels.count x = 1 :=
    F.tree_eq ▸ Multiset.count_eq_one_of_mem A.nodup (hM x hx)
  change (∫ v, H v.1.1 a * f (aRead D A M v) ∂anchoredLaw D ht A.stem) =
    ∫ v, H v.1 a * f (fRead D F M v) ∂F.stem.forkLaw (trialCompleted D ht) D.profile.val D.s p F.children
  rw [← anchor_eval D ht A M hM f _ (hHm a) (fun ω => hK ω a)]
  conv_lhs => rw [F.tree_eq]
  exact CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s
    F.stem p F.children anchor F.anchor_mem (F.tree_eq ▸ A.forward) (F.tree_eq ▸ A.nodup)
    M f hc _ (hH a) (fun ω => hK ω a)

private theorem anchor_trim_integral (D : Trial) (ht : 0 < D.ρ) {T U : Tree}
    (A : Anchoring T) (B : Anchoring U) (keep : N → Prop)
    (hk : keep anchor) (hTrim : T.trimKeep keep = some U) (M : Finset N)
    (hM : ∀ x ∈ M, x ∈ T.labels) (hU : ∀ x ∈ M, x ∈ U.labels) (hK : ∀ x ∈ M, keep x)
    (H : NativePath D → Assignment (Configuration D.N) M → ℝ)
    (hH : ∀ a, Measurable (fun ω => H ω a))
    {C : ℝ} (hC : ∀ ω a, ‖H ω a‖ ≤ C) :
    (∫ v, H v.1.1 (aRead D A M v) ∂anchoredLaw D ht A.stem) =
      ∫ v, H v.1.1 (aRead D B M v) ∂anchoredLaw D ht B.stem := by
  let _ := anchoredLaw_probability D ht A.stem
  let _ := anchoredLaw_probability D ht B.stem
  have hmA : Measurable (fun v : AnchoredOutcome D A.stem => v.1.1) := measurable_fst.fst
  have hmB : Measurable (fun v : AnchoredOutcome D B.stem => v.1.1) := measurable_fst.fst
  rw [integrate_finite_read (anchoredLaw D ht A.stem) _ _ (measurable_aRead D A M) H
      (fun a => (hH a).comp hmA) (fun v a => hC v.1.1 a),
    integrate_finite_read (anchoredLaw D ht B.stem) _ _ (measurable_aRead D B M) H
      (fun a => (hH a).comp hmB) (fun v a => hC v.1.1 a)]
  apply Finset.sum_congr rfl
  intro a _
  let f := readIndicator a
  change (∫ v, H v.1.1 a * f (aRead D A M v) ∂anchoredLaw D ht A.stem) =
    ∫ v, H v.1.1 a * f (aRead D B M v) ∂anchoredLaw D ht B.stem
  rw [← anchor_eval D ht A M hM f _ (hH a) (fun ω => hC ω a),
    ← anchor_eval D ht B M hU f _ (hH a) (fun ω => hC ω a)]
  exact CompactTree.anchoredNamed_onTrim (trialCompleted D ht) D.profile.val D.s anchor T U A.forward
    A.nodup (A.tree_eq.symm ▸ A.stem.mem_plug (.leaf A.terminal) A.anchor_mem)
    M f _ keep hk hK hTrim

private theorem norm_mul_bound {x y a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x * y‖ ≤ a * b := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

private theorem memLp_two_of_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable C (.of_forall hC)

private theorem forest_labels (P : CompactForest N) :
    forestShapeLabels (forestShapeOf P).1 = forestLabels P := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]

private theorem read_a (D : Trial) {T : Tree} (A : Anchoring T) {M : Finset N}
    (v : AnchoredOutcome D A.stem) {x : N} (hx : x ∈ M) :
    readAssignment (aRead D A M v) x = anchoredSpins D A.stem A.terminal v x := read_mem _ hx

private theorem read_f_active (D : Trial) {T : Tree} {p : Level} {i : ℕ} (F : PairFork T p i)
    (hn : T.labels.Nodup) {M : Finset N}
    (v : Heat.Spine.ForkSample D.N F.stem F.children) {x : N} (hx : x ∈ M)
    (hF : x ∈ forestLabels F.children) :
    readAssignment (fRead D F M v) x =
      forestReadName (Configuration D.N) (forestShapeOf F.children).1 x v.2.2 := by
  rw [read_mem _ hx]
  exact F.stem.readPhysicalFork_activeName D p F.children x (by rwa [forest_labels])
    (F.tree_eq ▸ Multiset.nodup_iff_count_le_one.mp hn x)
    (standardSKMarkedCompression (v.1, default), v.2)

private theorem read_f_side (D : Trial) {T : Tree} {p : Level} {i : ℕ} (F : PairFork T p i)
    (hn : T.labels.Nodup) {M : Finset N}
    (v : Heat.Spine.ForkSample D.N F.stem F.children) {x : N} (hx : x ∈ M) (hS : x ∈ F.stem.labels) :
    readAssignment (fRead D F M v) x = Heat.Spine.readSideName D F.stem v.2.1 x := by
  rw [read_mem _ hx]
  exact F.stem.readPhysicalFork_sideName D p F.children x (by rwa [Heat.Spine.sideShape_labels])
    (F.tree_eq ▸ Multiset.nodup_iff_count_le_one.mp hn x)
    (standardSKMarkedCompression (v.1, default), v.2)

private theorem fork_orders {T : Tree} {p : Level} {i : ℕ} (F : PairFork T p i) (hT : T.forward 0) :
    F.stem.sideOrdered ∧ F.children.forward p := by
  have h := (F.stem.clockOrdered_plug 0 (.fork p F.children)).mp (F.tree_eq ▸ hT)
  exact ⟨h.2.1, h.2.2.2⟩

private theorem fork_pair_count {T : Tree} {p : Level} {i : ℕ} (F : PairFork T p i)
    (hn : T.labels.Nodup) (e : Bool) : (forestShapeLabels (forestShapeOf F.children).1).count (mark i e) = 1 := by
  rw [forest_labels]
  have h := F.tree_eq ▸ hn
  rw [Heat.Spine.plug_labels] at h
  exact Multiset.count_eq_one_of_mem (Multiset.nodup_add.mp h).2.1 (F.pair_mem e)

private theorem fork_pair_labels {T : Tree} {p : Level} {i : ℕ} (F : PairFork T p i) (e : Bool) :
    mark i e ∈ T.labels := by
  rw [F.tree_eq]
  exact F.stem.mem_plug (.fork p F.children) (F.pair_mem e)

private theorem anchorPredictor_adapted (D : Trial) (ht : 0 < D.ρ) {q p : Level} (hqp : q ≤ p) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht q) :=
  ((nativePairRead_measurable D ht q _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q)).mono
    ((anisotropicBrownianFiltration D.N).mono (Real.toNNReal_mono hqp)) le_rfl

private def readPair (D : Trial) {T : Tree} (A : Anchoring T) (x y : N)
    (v : AnchoredOutcome D A.stem) : Path.PairSpin D :=
  (anchoredSpins D A.stem A.terminal v x, anchoredSpins D A.stem A.terminal v y)

private theorem readPair_measurable (D : Trial) {T : Tree} (A : Anchoring T) (x y : N) :
    Measurable (readPair D A x y) :=
  (anchoredSpins_measurable D A.stem A.terminal x).prodMk
    (anchoredSpins_measurable D A.stem A.terminal y)

private def residual (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T) (q : Level)
    (i : ℕ) (v : AnchoredOutcome D A.stem) : ℝ :=
  centeredDrawOverlap D q (readPair D A (mark i false) (mark i true) v) -
    anchorPredictor D ht q v.1.1

private theorem residual_measurable (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T)
    (q : Level) (i : ℕ) : Measurable (residual D ht A q i) :=
  ((measurable_of_finite (centeredDrawOverlap D q)).comp (readPair_measurable D A _ _)).sub
    ((anchorPredictor_measurable D ht q).comp measurable_fst.fst)

private theorem residual_bound (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T)
    (q : Level) (i : ℕ) (v : AnchoredOutcome D A.stem) : ‖residual D ht A q i v‖ ≤ 4 :=
  (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D q _)
    (anchorPredictor_bound D ht q _)).trans_eq (by norm_num))

private theorem anchor_residual_square (D : Trial) (ht : 0 < D.ρ) {T : Tree}
    (A : Anchoring T) {p : Level} {i : ℕ} (F : PairFork T p i) :
    (∫ v, residual D ht A p i v ^ 2 ∂anchoredLaw D ht A.stem) = physicalThermalSquare D p := by
  let M : Finset N := {mark i false, mark i true}
  have h0 : mark i false ∈ M := by simp [M]
  have h1 : mark i true ∈ M := by simp [M]
  have hM (x : N) (hx : x ∈ M) : x ∈ T.labels := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fork_pair_labels F false
    · exact fork_pair_labels F true
  let H (ω : NativePath D) (a : Assignment (Configuration D.N) M) :=
    (centeredDrawOverlap D p (readAssignment a (mark i false), readAssignment a (mark i true)) -
      anchorPredictor D ht p ω) ^ 2
  have hm (a : Assignment (Configuration D.N) M) :
      Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω a) :=
    (measurable_const.sub (anchorPredictor_adapted D ht le_rfl)).pow_const 2
  have hb (ω : NativePath D) (a : Assignment (Configuration D.N) M) : ‖H ω a‖ ≤ 16 := by
    dsimp only [H]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (centeredDrawOverlap_bound D p _) (anchorPredictor_bound D ht p ω)).trans_eq
        (show (2 : ℝ) + 2 = 4 by norm_num))) 2).trans_eq (by norm_num)
  have eq := anchor_fork_integral D ht A F M hM H hm hb
  have hside := (fork_orders F A.forward).1
  have hchild := (fork_orders F A.forward).2
  let _ := F.stem.trialSideKernel_markov D
  have hSquare := F.stem.forkResidual_square_path D ht hside p F.children hchild
    (mark i false) (mark i true) F.separated (fork_pair_count F A.nodup false)
    (fork_pair_count F A.nodup true) (fun _ => (1 : ℝ))
  have hOne (ω : Path.Point D) : (F.stem.trialSideKernel D ω).real univ = 1 := by
    have : IsProbabilityMeasure (F.stem.trialSideKernel D ω) :=
      (F.stem.trialSideKernel_markov D).isProbabilityMeasure (ω : Sample D)
    exact probReal_univ
  dsimp only at hSquare
  simp only [integral_const, smul_eq_mul, hOne, mul_one, one_mul, Energy.drawThermal_integral_eq] at hSquare
  apply Eq.trans ?_ hSquare
  simpa only [H, read_a D A _ h0, read_a D A _ h1,
    read_f_active D F A.nodup _ h0 (F.pair_mem false),
    read_f_active D F A.nodup _ h1 (F.pair_mem true), residual, readPair, forkResidual, forkPairTest] using eq

private def pastClip (d : Row) (z : LongList) (s : Path.PairSpin d.D) : ℝ :=
  centeredPairClipAt d.D d.H z.2 s.1 s.2

private theorem pastClip_bound (d : Row) (hH : 0 ≤ d.H) (z : LongList) (s : Path.PairSpin d.D) :
    ‖pastClip d z s‖ ≤ 2 * d.H := by
  let _ : IsProbabilityMeasure (physicalLaw d.D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm : |clipMeanAt d.D d.H z.2| ≤ d.H := by
    rw [← Real.norm_eq_abs]
    simpa only [clipMeanAt, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := physicalLaw d.D)
        (.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact pairClipAt_abs_le d.D hH z.2 ω))
  rw [pastClip, centeredPairClipAt, Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (clip_abs_bound hH) hm).trans_eq (by ring))

private theorem old_names_at_current {T : Tree} {p : Level} (F : PairFork T p 1)
    (hS : ∀ e, Sum.inl (pastName e) ∈ F.stem.labels) (e : Bool) :
    Sum.inl (pastName e) ∈ T.labels := by
  rw [F.tree_eq, Heat.Spine.plug_labels]
  exact Multiset.mem_add.mpr (Or.inl (hS e))

private theorem current_cancel (d : Row) (hH : 0 ≤ d.H) (z : LongList) (hqp : z.2 ≤ z.1)
    {T : Tree} (A : Anchoring T) (F : PairFork T z.1 1) (hS : ∀ e, Sum.inl (pastName e) ∈ F.stem.labels) :
    (∫ v, (pastClip d z (readPair d.D A (.inl (pastName false)) (.inl (pastName true)) v) *
      anchorPredictor d.D d.ht.1 z.2 v.1.1) * residual d.D d.ht.1 A z.1 1 v
      ∂anchoredLaw d.D d.ht.1 A.stem) = 0 := by
  let M : Finset N := {mark 1 false, mark 1 true, Sum.inl (pastName false), Sum.inl (pastName true)}
  have hi0 : mark 1 false ∈ M := by simp [M]
  have hi1 : mark 1 true ∈ M := by simp [M]
  have ho0 : Sum.inl (pastName false) ∈ M := by simp [M]
  have ho1 : Sum.inl (pastName true) ∈ M := by simp [M]
  have hM (x : N) (hx : x ∈ M) : x ∈ T.labels := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact fork_pair_labels F false
    · exact fork_pair_labels F true
    · exact old_names_at_current F hS false
    · exact old_names_at_current F hS true
  let H (ω : NativePath d.D) (a : Assignment (Configuration d.D.N) M) :=
    (pastClip d z (readAssignment a (.inl (pastName false)), readAssignment a (.inl (pastName true))) *
      anchorPredictor d.D d.ht.1 z.2 ω) *
    (centeredDrawOverlap d.D z.1 (readAssignment a (mark 1 false), readAssignment a (mark 1 true)) -
      anchorPredictor d.D d.ht.1 z.1 ω)
  have hHm (a : Assignment (Configuration d.D.N) M) :
      Measurable[anisotropicBrownianFiltration d.D.N (z.1 : ℝ).toNNReal] (fun ω => H ω a) :=
    (measurable_const.mul (anchorPredictor_adapted d.D d.ht.1 hqp)).mul
      (measurable_const.sub (anchorPredictor_adapted d.D d.ht.1 le_rfl))
  have hHb (ω : NativePath d.D) (a : Assignment (Configuration d.D.N) M) :
      ‖H ω a‖ ≤ (2 * d.H * 2) * (2 + 2) :=
    norm_mul_bound (norm_mul_bound (pastClip_bound d hH z _) (anchorPredictor_bound d.D d.ht.1 z.2 ω))
      ((norm_sub_le _ _).trans (add_le_add (centeredDrawOverlap_bound d.D z.1 _)
        (anchorPredictor_bound d.D d.ht.1 z.1 ω)))
  let G (v : NativePath d.D × Heat.Spine.SideOutcome d.D.N F.stem) :=
    pastClip d z (Heat.Spine.readSideName d.D F.stem v.2 (.inl (pastName false)),
      Heat.Spine.readSideName d.D F.stem v.2 (.inl (pastName true))) *
      anchorPredictor d.D d.ht.1 z.2 v.1
  let _ := forestOutcomeSingleton (S := Configuration d.D.N) F.stem.sideShape
  have hG : Measurable G := ((measurable_of_finite
    (fun v : Heat.Spine.SideOutcome d.D.N F.stem => pastClip d z
      (Heat.Spine.readSideName d.D F.stem v (.inl (pastName false)),
        Heat.Spine.readSideName d.D F.stem v (.inl (pastName true))))).comp measurable_snd).mul
    ((anchorPredictor_measurable d.D d.ht.1 z.2).comp measurable_fst)
  have hGb (v : NativePath d.D × Heat.Spine.SideOutcome d.D.N F.stem) : ‖G v‖ ≤ 2 * d.H * 2 :=
    norm_mul_bound (pastClip_bound d hH z _) (anchorPredictor_bound d.D d.ht.1 z.2 v.1)
  have he := anchor_fork_integral d.D d.ht.1 A F M hM H hHm hHb
  have hz := F.stem.forkResidual_known_integral_zero d.D d.ht.1 z.1 F.children (fork_orders F A.forward).2
    (mark 1 false) (mark 1 true) F.separated (fork_pair_count F A.nodup false)
    (fork_pair_count F A.nodup true) G hG hGb
  apply Eq.trans ?_ hz
  simpa only [H, G, read_a d.D A _ hi0, read_a d.D A _ hi1, read_a d.D A _ ho0, read_a d.D A _ ho1,
    read_f_active d.D F A.nodup _ hi0 (F.pair_mem false), read_f_active d.D F A.nodup _ hi1 (F.pair_mem true),
    read_f_side d.D F A.nodup _ ho0 (hS false), read_f_side d.D F A.nodup _ ho1 (hS true),
    residual, readPair, forkResidual, forkPairTest] using he

private theorem measurable_finite_read {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Finite V] [MeasurableSingletonClass V] (read : Ω → V) (hm : Measurable read)
    (H : Ω → V → ℝ) (hH : ∀ v, Measurable (fun ω => H ω v)) :
    Measurable (fun ω => H ω (read ω)) := by
  intro E hE
  have he : (fun ω => H ω (read ω)) ⁻¹' E =
      ⋃ v, (read ⁻¹' {v}) ∩ ((fun ω => H ω v) ⁻¹' E) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨read ω, rfl, h⟩, fun ⟨v, hv, h⟩ => hv.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun v => (hm (measurableSet_singleton v)).inter (hH v hE))

private theorem oldStem_read (D : Trial) (q : Level) (e : Bool)
    (v : AnchoredOutcome D (oldStem q)) :
    anchoredSpins D (oldStem q) anchorLeaf v (.inl (pastName e)) =
      Heat.Spine.readSideName D (oldStem q) v.2 (.inl (pastName e)) := by
  let x : N := .inl (pastName e)
  let S := oldStem q
  have hx : x ∈ forestShapeLabels S.sideShape := by
    cases e <;> simp [x, S, oldStem, Heat.Spine.sideShape_labels, Heat.Spine.labels,
      Heat.Spine.two, forestLabels, labels, twig]
  have h1 : (shapeLabels (S.sideSpinShape anchorLeaf)).count x ≤ 1 := by
    rw [Heat.Spine.sideSpinShape_labels]
    cases e <;> simp [x, S, oldStem, Heat.Spine.plug, Heat.Spine.two, CompactForest.append,
      labels, forestLabels, twig, anchor, SKSharp.Long.Spine.left, pastName]
  have h2 : (shapeLabels (.fork S.sideShape)).count x ≤ 1 := by
    change (forestShapeLabels S.sideShape).count x ≤ 1
    rw [Heat.Spine.sideShape_labels]
    cases e <;> simp [x, S, oldStem, Heat.Spine.labels, Heat.Spine.two, forestLabels, labels, twig]
  obtain ⟨s, hs⟩ := occursForest_exists x S.sideShape v.2 hx
  exact (readName_of_occurs (S.sideSpinShape anchorLeaf) (S.readSideSpin anchorLeaf v) x h1
    (.inl hs)).trans (readName_of_occurs (.fork S.sideShape) v.2 x h2 hs).symm

private theorem read_past_marginal (D : Trial) (ht : 0 < D.ρ) {T : Tree} (A : Anchoring T)
    (q : Level) (hTrim : T.trimKeep keepPast = some ((oldStem q).plug (.leaf anchorLeaf)))
    (hHist : ∀ e, Sum.inl (pastName e) ∈ T.labels)
    (H : NativePath D → Path.PairSpin D → ℝ) (hH : ∀ s, Measurable (fun ω => H ω s))
    {C : ℝ} (hC : ∀ ω s, ‖H ω s‖ ≤ C) :
    (∫ v, H v.1.1 (readPair D A (.inl (pastName false)) (.inl (pastName true)) v)
      ∂anchoredLaw D ht A.stem) =
      ∫ ω, nativePairRead D ht q (H ω.1)
        (anisotropicNativeObservation (trialCompleted D ht) D.profile.val q ω.1) ∂trialNativeLaw D ht := by
  let U := (oldStem q).plug (.leaf anchorLeaf)
  let B : Anchoring U :=
    ⟨oldStem q, anchorLeaf, rfl, Multiset.mem_cons_self _ _, by
      exact ⟨(zero_le : (0 : Level) ≤ q), trivial, trivial, trivial, trivial⟩,
      by simp [U, oldStem, Heat.Spine.plug, Heat.Spine.two, CompactForest.append,
        labels, forestLabels, twig, anchor, SKSharp.Long.Spine.left, pastName]⟩
  have h0 : Sum.inl (pastName false) ∈ pastPair := by simp [pastPair]
  have h1 : Sum.inl (pastName true) ∈ pastPair := by simp [pastPair]
  have hM (x : N) (hx : x ∈ pastPair) : x ∈ T.labels := by
    simp only [pastPair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hHist false
    · exact hHist true
  have hU (x : N) (hx : x ∈ pastPair) : x ∈ U.labels := by
    simp only [pastPair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      simp [U, oldStem, Heat.Spine.plug, Heat.Spine.two, CompactForest.append, labels, forestLabels, twig]
  let H' (ω : NativePath D) (a : Assignment (Configuration D.N) pastPair) :=
    H ω (readAssignment a (.inl (pastName false)), readAssignment a (.inl (pastName true)))
  have he := anchor_trim_integral D ht A B keepPast (Or.inr rfl) hTrim pastPair hM hU
    (fun _ h => Or.inl h) H' (fun a => hH _) (fun ω a => hC ω _)
  have he' : (∫ v, H v.1.1 (readPair D A (.inl (pastName false)) (.inl (pastName true)) v)
      ∂anchoredLaw D ht A.stem) =
      ∫ v, H v.1.1 (readPair D B (.inl (pastName false)) (.inl (pastName true)) v)
        ∂anchoredLaw D ht B.stem := by
    simpa only [H', readPair, read_a D A _ h0, read_a D A _ h1, read_a D B _ h0, read_a D B _ h1] using he
  rw [he']
  let _ := anchoredLaw_probability D ht B.stem
  let _ := B.stem.sideKernel_markov (trialCompleted D ht) D.profile.val
  let f (v : AnchoredOutcome D B.stem) :=
    H v.1.1 (readPair D B (.inl (pastName false)) (.inl (pastName true)) v)
  have hm : Measurable f := measurable_finite_read _ (readPair_measurable D B _ _)
    (fun v s => H v.1.1 s) (fun s => (hH s).comp measurable_fst.fst)
  have hi : Integrable f (anchoredLaw D ht B.stem) :=
    Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun v => hC _ _)
  change (∫ v, f v ∂anchoredLaw D ht B.stem) = _
  refine (Measure.integral_compProd hi).trans ?_
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ s, f (ω, s) ∂((oldStem q).sideKernel (trialCompleted D ht) D.profile.val).comap
    Prod.fst measurable_fst ω) = _
  rw [Kernel.comap_apply]
  have hxy : (Sum.inl (pastName false) : N) ≠ .inl (pastName true) := by simp
  refine Eq.trans ?_ (Heat.Spine.sideLeft_pairRead D ht q hxy (H ω.1) ω.1)
  apply integral_congr_ae (.of_forall fun s => ?_)
  change H ω.1 (anchoredSpins D (oldStem q) anchorLeaf (ω, s) (.inl (pastName false)),
      anchoredSpins D (oldStem q) anchorLeaf (ω, s) (.inl (pastName true))) =
    H ω.1 (Heat.Spine.readSideName D (oldStem q) s (.inl (pastName false)),
      Heat.Spine.readSideName D (oldStem q) s (.inl (pastName true)))
  rw [oldStem_read D q false (ω, s), oldStem_read D q true (ω, s)]

private def clipPrediction (d : Row) (z : LongList) (ω : NativePath d.D) : ℝ :=
  nativePairRead d.D d.ht.1 z.2 (pastClip d z)
    (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 ω)

private def modePrediction (d : Row) (b : Mode) (z : LongList) (ω : NativePath d.D) : ℝ :=
  if b then anchorPredictor d.D d.ht.1 z.1 ω else 1

private def clipResidual (d : Row) (b : Mode) (z : LongList) (ω : NativePath d.D)
    (s : Path.PairSpin d.D) : ℝ :=
  (pastClip d z s - clipPrediction d z ω) * modePrediction d b z ω

private theorem clipPrediction_measurable (d : Row) (z : LongList) : Measurable (clipPrediction d z) :=
  (nativePairRead_measurable d.D d.ht.1 z.2 _).comp (measurable_anisotropicNativeObservation _ _ _)

private theorem clipPrediction_bound (d : Row) (hH : 0 ≤ d.H) (z : LongList) (ω : NativePath d.D) :
    ‖clipPrediction d z ω‖ ≤ 2 * d.H := by
  unfold clipPrediction nativePairRead
  let _ : IsMarkovKernel (nativeTerminal d.D d.ht.1 z.2) := inferInstance
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := (nativeTerminal d.D d.ht.1 z.2 ×ₖ nativeTerminal d.D d.ht.1 z.2) _)
      (.of_forall (pastClip_bound d hH z)))

private theorem modePrediction_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (modePrediction d b z) := by
  cases b
  · exact measurable_const
  · exact anchorPredictor_measurable d.D d.ht.1 z.1

private theorem modePrediction_bound (d : Row) (b : Mode) (z : LongList) (ω : NativePath d.D) :
    ‖modePrediction d b z ω‖ ≤ 2 := by
  cases b
  · change ‖(1 : ℝ)‖ ≤ 2
    norm_num
  · exact anchorPredictor_bound d.D d.ht.1 z.1 ω

private theorem clipResidual_measurable (d : Row) (b : Mode) (z : LongList) (s : Path.PairSpin d.D) :
    Measurable (fun ω => clipResidual d b z ω s) :=
  (measurable_const.sub (clipPrediction_measurable d z)).mul (modePrediction_measurable d b z)

private theorem clipResidual_bound (d : Row) (hH : 0 ≤ d.H) (b : Mode) (z : LongList)
    (ω : NativePath d.D) (s : Path.PairSpin d.D) : ‖clipResidual d b z ω s‖ ≤ (2 * d.H + 2 * d.H) * 2 :=
  norm_mul_bound ((norm_sub_le _ _).trans (add_le_add (pastClip_bound d hH z s)
    (clipPrediction_bound d hH z ω))) (modePrediction_bound d b z ω)

private theorem clip_cancel (d : Row) (hH : 0 ≤ d.H) (b : Mode) (z : LongList)
    {T : Tree} (A : Anchoring T)
    (hTrim : T.trimKeep keepPast = some ((oldStem z.2).plug (.leaf anchorLeaf)))
    (hHist : ∀ e, Sum.inl (pastName e) ∈ T.labels) :
    (∫ v, anchorPredictor d.D d.ht.1 z.2 v.1.1 *
      clipResidual d b z v.1.1 (readPair d.D A (.inl (pastName false)) (.inl (pastName true)) v)
      ∂anchoredLaw d.D d.ht.1 A.stem) = 0 := by
  let H (ω : NativePath d.D) (s : Path.PairSpin d.D) :=
    anchorPredictor d.D d.ht.1 z.2 ω * clipResidual d b z ω s
  have hm (s : Path.PairSpin d.D) : Measurable (fun ω => H ω s) :=
    (anchorPredictor_measurable d.D d.ht.1 z.2).mul (clipResidual_measurable d b z s)
  have hb (ω : NativePath d.D) (s : Path.PairSpin d.D) : ‖H ω s‖ ≤ 2 * ((2 * d.H + 2 * d.H) * 2) :=
    norm_mul_bound (anchorPredictor_bound d.D d.ht.1 z.2 ω) (clipResidual_bound d hH b z ω s)
  refine (read_past_marginal d.D d.ht.1 A z.2 hTrim hHist H hm hb).trans ?_
  refine Eq.trans ?_ (integral_zero (μ := trialNativeLaw d.D d.ht.1) (G := ℝ))
  apply integral_congr_ae (.of_forall fun ω => ?_)
  let _ : IsMarkovKernel (nativeTerminal d.D d.ht.1 z.2) := inferInstance
  simp only [H, nativePairRead, clipResidual, integral_const_mul, integral_mul_const]
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  change anchorPredictor d.D d.ht.1 z.2 ω.1 *
    ((clipPrediction d z ω.1 - clipPrediction d z ω.1) * modePrediction d b z ω.1) = 0
  rw [sub_self, zero_mul, mul_zero]

private theorem physical_clip_read (d : Row) (z : LongList) :
    ∀ᵐ ω ∂physicalLaw d.D,
      (∫ s, pastClip d z s ∂(terminalKernel d.D z.2 ω).prod (terminalKernel d.D z.2 ω)) =
        projectedClipAt d.D d.H z.2 ω := by
  have hW : ∀ᵐ ω ∂physicalLaw d.D, ∀ σ : Configuration d.D.N,
      jointSpinWeight d.D z.2 ω σ = (terminalKernel d.D z.2 ω).real {σ} :=
    ae_all_iff.mpr ((jointSpinVersion d.D d.ht.1).2 z.2)
  filter_upwards [hW] with ω hω
  let _ : IsMarkovKernel (terminalKernel d.D z.2) :=
    vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let K := terminalKernel d.D z.2 ω
  let f (s : Path.PairSpin d.D) :=
    SKUpper.clip d.H (overlap d.D.N s.1 s.2 - expectedSelfOverlap d.D z.2)
  change (∫ s, f s - clipMeanAt d.D d.H z.2 ∂K.prod K) = _
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ, one_smul]
  unfold projectedClipAt
  congr 1
  rw [integral_prod f Integrable.of_finite, integral_fintype Integrable.of_finite]
  unfold pairClipAt
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (terminalKernel d.D z.2 ω).real {σ} *
      ((terminalKernel d.D z.2 ω).real {s} * f (σ, s)) =
    jointSpinWeight d.D z.2 ω σ * jointSpinWeight d.D z.2 ω s * f (σ, s)
  rw [← hω σ, ← hω s]
  ring

private theorem clipPrediction_ae (d : Row) (z : LongList) :
    ∀ᵐ v ∂trialNativeLaw d.D d.ht.1, clipPrediction d z v.1 =
      projectedClipAt d.D d.H z.2 (standardSKMarkedCompression v) := by
  have hm : MeasurePreserving standardSKMarkedCompression (trialNativeLaw d.D d.ht.1)
      (physicalLaw d.D) := ⟨measurable_standardSKMarkedCompression, trialNativeLaw_compression d.D d.ht.1⟩
  filter_upwards [nativeTerminal_ae_eq_trialKernel d.D d.ht.1 z.2,
    hm.quasiMeasurePreserving.ae (physical_clip_read d z)] with v hv hf
  unfold clipPrediction nativePairRead
  rw [Kernel.prod_apply]
  change nativeTerminal d.D d.ht.1 z.2
      (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 v.1) =
    terminalKernel d.D z.2 (standardSKMarkedCompression v) at hv
  rw [hv]
  exact hf

private theorem shifted_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (SKSharp.Long.Spine.shifted d b z true) := by
  let V (ω : Sample d.D) : ℝ := if b then centeredSelf d.D z.1 ω else 1
  have harg (p : Level) : Measurable (fun ω : Sample d.D => (p, ω)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable V := by
    cases b
    · exact measurable_const
    · change Measurable (centeredSelf d.D z.1)
      exact (measurable_vectorSelfOverlap d.D.profile.val d.D.β (oldTime d.D) (oldTimeBound d.D) z.1).sub_const _
  have hp := (projectedClipAt_joint d.D d.ht.1 d.H).comp (harg z.2)
  change Measurable (fun ω : Sample d.D × Path.PairSpin d.D => SKSharp.Long.Spine.shifted d b z true ω)
  simp only [SKSharp.Long.Spine.shifted, ↓reduceIte]
  change Measurable (fun ω : Sample d.D × Path.PairSpin d.D =>
    pastClip d z ω.2 * V ω.1 - projectedClipAt d.D d.H z.2 ω.1 * V ω.1)
  exact (((measurable_of_finite (pastClip d z)).comp measurable_snd).mul (hm.comp measurable_fst)).sub
    ((hp.comp measurable_fst).mul (hm.comp measurable_fst))

private theorem clip_square (d : Row) (hH : 0 ≤ d.H) (b : Mode) (z : LongList)
    {T : Tree} (A : Anchoring T)
    (hTrim : T.trimKeep keepPast = some ((oldStem z.2).plug (.leaf anchorLeaf)))
    (hHist : ∀ e, Sum.inl (pastName e) ∈ T.labels)
    (hInt : Integrable (fun s => SKSharp.Long.Spine.shifted d b z true s ^ 2) (replicaLaw d.D z.2)) :
    (∫ v, clipResidual d b z v.1.1 (readPair d.D A (.inl (pastName false)) (.inl (pastName true)) v) ^ 2
      ∂anchoredLaw d.D d.ht.1 A.stem) =
      ∫ s, SKSharp.Long.Spine.shifted d b z true s ^ 2 ∂replicaLaw d.D z.2 := by
  let H (ω : NativePath d.D) (s : Path.PairSpin d.D) := clipResidual d b z ω s ^ 2
  have hm (s : Path.PairSpin d.D) : Measurable (fun ω => H ω s) :=
    (clipResidual_measurable d b z s).pow_const 2
  have hb (ω : NativePath d.D) (s : Path.PairSpin d.D) : ‖H ω s‖ ≤ ((2 * d.H + 2 * d.H) * 2)^2 := by
    dsimp only [H]
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (clipResidual_bound d hH b z ω s) 2
  refine (read_past_marginal d.D d.ht.1 A z.2 hTrim hHist H hm hb).trans ?_
  let L := terminalKernel d.D z.2
  let _ : IsMarkovKernel L := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let K := L ×ₖ L
  let J (s : Sample d.D × Path.PairSpin d.D) := SKSharp.Long.Spine.shifted d b z true s ^ 2
  let g (ω : Sample d.D) := ∫ s, J (ω, s) ∂K ω
  have hg : Measurable g := ((shifted_measurable d b z).pow_const 2).stronglyMeasurable
    |>.integral_kernel_prod_right' (κ := K) |>.measurable
  have hp : (∫ s, J s ∂replicaLaw d.D z.2) = ∫ ω, g ω ∂physicalLaw d.D :=
    Measure.integral_compProd (μ := physicalLaw d.D) (κ := K) hInt
  rw [hp, ← trialNativeLaw_compression d.D d.ht.1,
    integral_map measurable_standardSKMarkedCompression.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [nativeTerminal_ae_eq_trialKernel d.D d.ht.1 z.2,
    clipPrediction_ae d z, nativeForkPredictor_ae d.D d.ht.1 z.1] with v hv hc hy
  unfold nativePairRead
  rw [Kernel.prod_apply]
  change nativeTerminal d.D d.ht.1 z.2
      (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.2 v.1) =
    L (standardSKMarkedCompression v) at hv
  change anchorPredictor d.D d.ht.1 z.1 v.1 =
    centeredSelf d.D z.1 (standardSKMarkedCompression v) at hy
  rw [hv]
  simp only [g, K, Kernel.prod_apply]
  apply integral_congr_ae (.of_forall fun s => ?_)
  simp only [H, J, clipResidual, modePrediction, SKSharp.Long.Spine.shifted, pastClip, ↓reduceIte]
  rw [hc, hy]
  congr 1
  ring

private def pastTest (d : Row) (z : LongList) (w : O → Configuration d.D.N) : ℝ :=
  pastClip d z (w (pastName false), w (pastName true))

private def pastInputs : Finset O := {pastName false, pastName true}

private theorem pastTest_dep (d : Row) (z : LongList) (v w : O → Configuration d.D.N)
    (h : ∀ x ∈ pastInputs, v x = w x) : pastTest d z v = pastTest d z w := by
  unfold pastTest
  rw [h _ (by simp [pastInputs]), h _ (by simp [pastInputs])]

private theorem pastInputs_kept (x : O) (hx : x ∈ pastInputs) : Sum.inl x ∈ kept := by
  simp only [pastInputs, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp [kept]

private theorem kept_labels {T : Tree} {q : Level} (F : PairFork T q 0)
    (hHist : ∀ e, Sum.inl (pastName e) ∈ T.labels) (x : N) (hx : x ∈ kept) : x ∈ T.labels := by
  simp only [kept, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hHist false
  · exact hHist true
  · exact fork_pair_labels F false
  · exact fork_pair_labels F true

private theorem anchor_ordered {T : Tree} (A : Anchoring T) : A.stem.ordered 0 :=
  ((A.stem.clockOrdered_plug 0 (.leaf A.terminal)).mp (A.tree_eq ▸ A.forward)).1

private theorem anchor_label {T : Tree} (A : Anchoring T) : anchor ∈ T.labels :=
  A.tree_eq.symm ▸ A.stem.mem_plug (.leaf A.terminal) A.anchor_mem

private theorem restore_id {T : Tree} (hT : T.forward 0) :
    Rearranged.restore id 0 T = T :=
  (Rearranged.restore_ordered id 0 T hT).trans (T.retime_eq_of_fixed id (fun _ _ => rfl))

private abbrev pastSpins (d : Row) {T : Tree} (A : Anchoring T) :=
  readPair d.D A (.inl (pastName false)) (.inl (pastName true))

private abbrev oldOverlap (d : Row) (z : LongList) {T : Tree} (A : Anchoring T) :=
  fun v => centeredDrawOverlap d.D z.2 (readPair d.D A (mark 0 false) (mark 0 true) v)

private theorem current_error_read (d : Row) (r : Rte) (z : LongList) {T : Tree}
    (A : Anchoring T) (hT : OldPlacement T z.2 z.1) (F0 : PairFork T z.2 0) :
    payoff d true r z T .currentError =
      ∫ v, (pastClip d z (pastSpins d A v) * oldOverlap d z A v) * residual d.D d.ht.1 A z.1 1 v
        ∂anchoredLaw d.D d.ht.1 A.stem := by
  obtain ⟨F, hS⟩ := hT.currentFork
  have hK := kept_labels F0 (old_names_at_current F hS)
  change productMoment d.D d.ht.1 (pastTest d z) {0,1} (Rearranged.restore id 0 T) -
    mixedProjectedMoment d.D d.ht.1 (pastTest d z) z.1 SKSharp.Long.Spine.left 0 kept T = _
  rw [restore_id A.forward]
  conv_lhs => rw [A.tree_eq]
  rw [anchored_original_projection_error d.D d.ht.1 (pastTest d z) z.1 SKSharp.Long.Spine.left
    0 1 (by decide) kept A.stem A.terminal A.anchor_mem (anchor_ordered A)
    (A.tree_eq ▸ A.forward) (A.tree_eq ▸ A.nodup) pastInputs (pastTest_dep d z)
    pastInputs_kept (fun x hx => A.tree_eq ▸ hK x hx) (fun e => by cases e <;> simp [kept])]
  rw [← A.tree_eq]
  apply integral_congr_ae (.of_forall fun v => ?_)
  simp [pastTest, Heat.Sites.old, markedFluctuation, hT.oldSeparate, hT.currentSeparate,
    hT.oldLevel, hT.currentLevel, residual, readPair, centeredDrawOverlap, atPair]

private theorem predict_read (d : Row) (b : Mode) (z : LongList) {T : Tree} (A : Anchoring T)
    (F0 : PairFork T z.2 0) (hHist : ∀ e, Sum.inl (pastName e) ∈ T.labels)
    (hsep : ¬ T.shareLeaf (mark 0 false) (mark 0 true))
    (hlevel : T.sharedLevel (mark 0 false) (mark 0 true) = z.2) :
    predict d b z T =
      ∫ v, (pastClip d z (pastSpins d A v) * modePrediction d b z v.1.1) * oldOverlap d z A v
        ∂anchoredLaw d.D d.ht.1 A.stem := by
  cases b
  · change productMoment d.D d.ht.1 (pastTest d z) {0} (Rearranged.restore id 0 T) = _
    rw [restore_id A.forward]
    conv_lhs => rw [A.tree_eq]
    rw [productMoment, namedEval_anchored d.D d.ht.1 A.stem (anchor_ordered A) A.terminal
      (A.tree_eq ▸ A.nodup)]
    rw [← A.tree_eq]
    apply integral_congr_ae (.of_forall fun v => ?_)
    simp [Finset.prod_singleton, pastTest, Heat.Sites.old, markedFluctuation, hsep, hlevel,
      modePrediction, readPair, centeredDrawOverlap, atPair]
  · change mixedProjectedMoment d.D d.ht.1 (pastTest d z) z.1 SKSharp.Long.Spine.left 0 kept T = _
    conv_lhs => rw [A.tree_eq]
    rw [mixedProjectedMoment_anchored d.D d.ht.1 (pastTest d z) z.1 SKSharp.Long.Spine.left
      0 kept A.stem A.terminal A.anchor_mem (A.tree_eq ▸ A.forward) (A.tree_eq ▸ A.nodup)
      pastInputs (pastTest_dep d z) pastInputs_kept
      (fun x hx => A.tree_eq ▸ kept_labels F0 hHist x hx) (by simp [kept]) (by simp [kept])]
    rw [← A.tree_eq]
    apply integral_congr_ae (.of_forall fun v => ?_)
    simp [pastTest, Heat.Sites.old, markedFluctuation, hsep, hlevel, modePrediction, readPair,
      centeredDrawOverlap, atPair]
    ring

private theorem prefix_read (d : Row) (hH : 0 ≤ d.H) (b : Mode) (z : LongList) {T : Tree}
    (A : Anchoring T) (F0 : PairFork T z.2 0)
    (hsep : ¬ T.shareLeaf (mark 0 false) (mark 0 true))
    (hlevel : T.sharedLevel (mark 0 false) (mark 0 true) = z.2) :
    prefixPayoff d b z True T =
      ∫ v, (clipPrediction d z v.1.1 * modePrediction d b z v.1.1) * oldOverlap d z A v
        ∂anchoredLaw d.D d.ht.1 A.stem := by
  let W (ω : NativePath d.D) := clipPrediction d z ω * modePrediction d b z ω
  have hW : Measurable W := (clipPrediction_measurable d z).mul (modePrediction_measurable d b z)
  have hB (ω : NativePath d.D) : ‖W ω‖ ≤ 2 * d.H * 2 :=
    norm_mul_bound (clipPrediction_bound d hH z ω) (modePrediction_bound d b z ω)
  have hp (x : N) (hx : x ∈ pairOnly) : x ∈ T.labels := by
    simp only [pairOnly, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact fork_pair_labels F0 false
    · exact fork_pair_labels F0 true
  simp only [prefixPayoff, ↓reduceIte]
  change clippedAnchorNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s anchor T pairOnly
    (fun a => markedFluctuation d.D 0 T (readAssignment a)) W = _
  rw [clippedAnchorNamed_eq (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s anchor T A.forward
    pairOnly _ W A.nodup (anchor_label A), anchor_eval d.D d.ht.1 A pairOnly hp _ W hW hB]
  apply integral_congr_ae (.of_forall fun v => ?_)
  simp [W, markedFluctuation, hsep, hlevel, centeredDrawOverlap, atPair, readPair,
    read_a d.D A v (by simp [pairOnly] : mark 0 false ∈ pairOnly),
    read_a d.D A v (by simp [pairOnly] : mark 0 true ∈ pairOnly)]

private theorem centered_pair_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X B F : Ω → ℝ} (hX : MemLp X ⊤ μ) (hB : MemLp B ⊤ μ) (hF : MemLp F ⊤ μ)
    (hZ : (∫ v, B v * F v ∂μ) = 0) :
    |∫ v, X v * F v ∂μ| ≤
      Real.sqrt (∫ v, (X v - B v)^2 ∂μ) * Real.sqrt (∫ v, F v ^ 2 ∂μ) := by
  have he : (∫ v, X v * F v ∂μ) = ∫ v, (X v - B v) * F v ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub ((hX.fun_mul hF).integrable le_top) ((hB.fun_mul hF).integrable le_top),
      hZ, sub_zero]
  rw [he]
  exact abs_product_integral ((hX.sub hB).mono_exponent le_top) (hF.mono_exponent le_top)

private theorem loss_nonneg (d : Row) (hd : Data d) (b : Mode) (z : LongList) : 0 ≤ loss d b z := by
  have hH := hd.pos.1.le
  have hB := hH.trans hd.pos.2.1
  cases b <;> simp only [loss, tau, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private theorem current_error_bound (d : Row) (hd : Data d) (r : Rte) (z : LongList)
    (hqp : z.2 ≤ z.1) {T : Tree} (A : Anchoring T) (hT : OldPlacement T z.2 z.1)
    (F0 : PairFork T z.2 0) :
    |payoff d true r z T .currentError| ≤ tau d z.2 * loss d true z := by
  let μ := anchoredLaw d.D d.ht.1 A.stem
  let _ : IsProbabilityMeasure μ := anchoredLaw_probability d.D d.ht.1 A.stem
  obtain ⟨F1, hS⟩ := hT.currentFork
  let X := oldOverlap d z A
  let B (v : AnchoredOutcome d.D A.stem) := anchorPredictor d.D d.ht.1 z.2 v.1.1
  let G (v : AnchoredOutcome d.D A.stem) := pastClip d z (pastSpins d A v)
  let R := residual d.D d.ht.1 A z.1 1
  have hG : Measurable G := (measurable_of_finite (pastClip d z)).comp (readPair_measurable d.D A _ _)
  have hR := residual_measurable d.D d.ht.1 A z.1 1
  have hX : MemLp X ⊤ μ := MemLp.of_bound
    (((measurable_of_finite (centeredDrawOverlap d.D z.2)).comp (readPair_measurable d.D A _ _)).aestronglyMeasurable)
    2 (.of_forall fun _ => centeredDrawOverlap_bound d.D z.2 _)
  have hB : MemLp B ⊤ μ := MemLp.of_bound
    (((anchorPredictor_measurable d.D d.ht.1 z.2).comp measurable_fst.fst).aestronglyMeasurable)
    2 (.of_forall fun v => anchorPredictor_bound d.D d.ht.1 z.2 v.1.1)
  have hGb (v : AnchoredOutcome d.D A.stem) : ‖G v‖ ≤ 2 * d.H := pastClip_bound d hd.pos.1.le z _
  have hRb (v : AnchoredOutcome d.D A.stem) : ‖R v‖ ≤ 4 := residual_bound d.D d.ht.1 A z.1 1 v
  have hGR : MemLp (fun v => G v * R v) ⊤ μ :=
    MemLp.of_bound (hG.mul hR).aestronglyMeasurable (2 * d.H * 4)
      (.of_forall fun v => norm_mul_bound (hGb v) (hRb v))
  have hZ : (∫ v, B v * (G v * R v) ∂μ) = 0 := by
    refine (integral_congr_ae (.of_forall fun v => ?_)).trans
      (current_cancel d hd.pos.1.le z hqp A F1 hS)
    ring
  have hCS := centered_pair_bound hX hB hGR hZ
  have hRq : (∫ v, (X v - B v)^2 ∂μ) = physicalThermalSquare d.D z.2 :=
    anchor_residual_square d.D d.ht.1 A F0
  have hRp : (∫ v, R v ^ 2 ∂μ) = physicalThermalSquare d.D z.1 :=
    anchor_residual_square d.D d.ht.1 A F1
  have hSq : (∫ v, (G v * R v)^2 ∂μ) ≤ (2 * d.H)^2 * physicalThermalSquare d.D z.1 := by
    rw [← hRp, ← integral_const_mul]
    apply integral_mono
    · exact (hGR.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable_sq
    · exact (memLp_two_of_bound (μ := μ) hR hRb).integrable_sq.const_mul _
    · intro v
      change (G v * R v)^2 ≤ (2 * d.H)^2 * (R v)^2
      rw [mul_pow (G v) (R v)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg (R v))
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb v) 2
  have hsize : Real.sqrt (∫ v, (G v * R v)^2 ∂μ) ≤ 2 * d.H * tau d z.1 := by
    apply (Real.sqrt_le_sqrt hSq).trans_eq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by norm_num) hd.pos.1.le)]
    rfl
  have hpay : payoff d true r z T .currentError = ∫ v, X v * (G v * R v) ∂μ := by
    rw [current_error_read d r z A hT F0]
    apply integral_congr_ae (.of_forall fun v => ?_)
    change (G v * X v) * R v = X v * (G v * R v)
    ring
  rw [hpay]
  refine hCS.trans ?_
  rw [hRq]
  refine mul_le_mul_of_nonneg_left (hsize.trans ?_) (Real.sqrt_nonneg _)
  have hH := hd.pos.1.le
  have hB0 := hH.trans hd.pos.2.1
  have h0 : 0 ≤ tau d z.2 := Real.sqrt_nonneg _
  have h1 : 0 ≤ tau d z.1 := Real.sqrt_nonneg _
  have h2 := Real.sqrt_nonneg (actualConeAt d.D d.B z)
  simp only [loss, ite_true]
  nlinarith [mul_nonneg hB0 h0, mul_nonneg hH h1, mul_nonneg hH h2]

private theorem clip_error_bound (d : Row) (hd : Data d) (hC : Clip d) (r : Rte)
    (ho : SKSharp.Long.Spine.old r) (b : Mode) (z : LongList) (hz : Good d z)
    {T : Tree} {p : Level} (A : Anchoring T) (hT : OldPlacement T z.2 p)
    (F0 : PairFork T z.2 0) :
    |payoff d b r z T .clipError| ≤ tau d z.2 * loss d b z := by
  let μ := anchoredLaw d.D d.ht.1 A.stem
  let _ : IsProbabilityMeasure μ := anchoredLaw_probability d.D d.ht.1 A.stem
  obtain ⟨F1, hS⟩ := hT.currentFork
  have hHist := old_names_at_current F1 hS
  let X := oldOverlap d z A
  let B (v : AnchoredOutcome d.D A.stem) := anchorPredictor d.D d.ht.1 z.2 v.1.1
  let G (v : AnchoredOutcome d.D A.stem) := pastClip d z (pastSpins d A v)
  let P (v : AnchoredOutcome d.D A.stem) := clipPrediction d z v.1.1
  let W (v : AnchoredOutcome d.D A.stem) := modePrediction d b z v.1.1
  let E (v : AnchoredOutcome d.D A.stem) := clipResidual d b z v.1.1 (pastSpins d A v)
  have hX : MemLp X ⊤ μ := MemLp.of_bound
    (((measurable_of_finite (centeredDrawOverlap d.D z.2)).comp (readPair_measurable d.D A _ _)).aestronglyMeasurable)
    2 (.of_forall fun _ => centeredDrawOverlap_bound d.D z.2 _)
  have hB : MemLp B ⊤ μ := MemLp.of_bound
    (((anchorPredictor_measurable d.D d.ht.1 z.2).comp measurable_fst.fst).aestronglyMeasurable)
    2 (.of_forall fun v => anchorPredictor_bound d.D d.ht.1 z.2 v.1.1)
  have hG : MemLp G ⊤ μ := MemLp.of_bound
    (((measurable_of_finite (pastClip d z)).comp (readPair_measurable d.D A _ _)).aestronglyMeasurable)
    (2 * d.H) (.of_forall fun _ => pastClip_bound d hd.pos.1.le z _)
  have hP : MemLp P ⊤ μ := MemLp.of_bound
    (((clipPrediction_measurable d z).comp measurable_fst.fst).aestronglyMeasurable)
    (2 * d.H) (.of_forall fun _ => clipPrediction_bound d hd.pos.1.le z _)
  have hW : MemLp W ⊤ μ := MemLp.of_bound
    (((modePrediction_measurable d b z).comp measurable_fst.fst).aestronglyMeasurable)
    2 (.of_forall fun _ => modePrediction_bound d b z _)
  have hE : MemLp E ⊤ μ := (hG.sub hP).fun_mul hW
  have hpay : payoff d b r z T .clipError = ∫ v, X v * E v ∂μ := by
    simp only [payoff, ho]
    rw [predict_read d b z A F0 hHist hT.oldSeparate hT.oldLevel,
      prefix_read d hd.pos.1.le b z A F0 hT.oldSeparate hT.oldLevel]
    have hGW : MemLp (G * W) ⊤ μ := hG.fun_mul hW
    have hPW : MemLp (P * W) ⊤ μ := hP.fun_mul hW
    have hGWX : MemLp (G * W * X) ⊤ μ := hGW.fun_mul hX
    have hPWX : MemLp (P * W * X) ⊤ μ := hPW.fun_mul hX
    change (∫ v, (G * W * X) v ∂μ) - (∫ v, (P * W * X) v ∂μ) = _
    refine (integral_sub (hGWX.integrable le_top) (hPWX.integrable le_top)).symm.trans ?_
    apply integral_congr_ae (.of_forall fun v => ?_)
    change G v * W v * X v - P v * W v * X v = X v * ((G v - P v) * W v)
    ring
  have hZ : (∫ v, B v * E v ∂μ) = 0 := clip_cancel d hd.pos.1.le b z A hT.trimmed hHist
  obtain ⟨hi, hSq⟩ := hC b z hz true
  have hEq := clip_square d hd.pos.1.le b z A hT.trimmed hHist hi
  rw [hpay]
  refine (centered_pair_bound hX hB hE hZ).trans ?_
  have hRq : (∫ v, (X v - B v)^2 ∂μ) = physicalThermalSquare d.D z.2 :=
    anchor_residual_square d.D d.ht.1 A F0
  rw [hRq]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt (hEq.trans_le hSq)).trans_eq (Real.sqrt_sq (loss_nonneg d hd b z))

private theorem old_pair_payoff (d : Row) (hd : Data d) (hC : Clip d) (b : Mode)
    (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1) (r : Rte) (hr : r ∈ panels)
    (ho : SKSharp.Long.Spine.old r) (j : Stage) (hj : Err j)
    (z : LongList) (hz : Good d z) (u : Slots r)
    (hw : SKSharp.Long.Spine.weight d b h r u z z.2 ≠ 0) :
    |payoff d b r z (r.tree.retimeClocks (assign d b h r u z z.2)) j| ≤ tau d z.2 * loss d b z := by
  let T := r.tree.retimeClocks (assign d b h r u z z.2)
  have hT : OldPlacement T z.2 (clockAt d b h z) := old_placement d b h hh r hr ho u z hz hw
  obtain ⟨F0⟩ := hT.oldFork
  have ha : anchor ∈ T.labels :=
    F0.tree_eq.symm ▸ F0.stem.mem_plug (.fork z.2 F0.children) F0.anchor_mem
  obtain ⟨S, _, hTree, hAnchor, _⟩ := T.focus_of_nodup anchor hT.nodup ha
  let A : Anchoring T := ⟨S.stem, S.terminal, hTree, hAnchor, hT.forward, hT.nodup⟩
  rcases hj with rfl | rfl
  · cases b
    · have hzero : payoff d false r z T .currentError = 0 := by simp [payoff, predict]
      change |payoff d false r z T .currentError| ≤ _
      rw [hzero, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (loss_nonneg d hd false z)
    · exact current_error_bound d hd r z hz.2.1 A hT F0
  · exact clip_error_bound d hd hC r ho b z hz A hT F0

public theorem SpineOldPair : SKSharp.Long.Spine.OldPairStatement := by
  intro _ _ d hd hC b h hh r hr ho j hj z hz
  apply Filter.Eventually.of_forall
  intro u
  have he : slice d b h r u j z =
      SKSharp.Long.Spine.weight d b h r u z z.2 *
        payoff d b r z (r.tree.retimeClocks (assign d b h r u z z.2)) j := by
    simp [slice, integrand, SKSharp.Long.Spine.weight, ho]
  rw [he, abs_mul, mul_assoc]
  by_cases hw : SKSharp.Long.Spine.weight d b h r u z z.2 = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_left (old_pair_payoff d hd hC b h hh r hr ho j hj z hz u hw) (abs_nonneg _)

end

end SKSharp.Long.Proofs
