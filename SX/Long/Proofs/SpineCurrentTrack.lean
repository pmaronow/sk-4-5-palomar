module
public import SX.Long.Statements.SpineThermal
import ShortMixedAnchorPriceRead
import ShortMixedAnchorForkRead
import ShortMixedForkThermal
import ShortMixedResidualPayoff
import ShortMixedSlotStamp
import PlacementRoutePrune
import PlacementStem
import KSpineOutsideSupport
import UQClipExterior

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.Placement Heat.MarkedNames Heat.Sites
open SKSharp.Long.Spine Thermal Scalar
open scoped Classical ENNReal

noncomputable section

local instance : DecidableEq N := Classical.decEq _

private abbrev ChartTree := CompactTree N
private abbrev ChartForest := CompactForest N
private abbrev ChartSpine := Heat.Spine N
private abbrev baseTree : ChartTree := SKSharp.Long.Spine.initial

private theorem stamp_inj : Function.Injective stamp := by
  intro i j h
  have h' := congrArg (fun q : Level => (q : ℝ)) h
  change ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 at h'
  exact Fin.ext (Nat.cast_injective (by linarith : (i.val : ℝ) = j.val))

private theorem stamp_lt_one (i : Fin 6) : stamp i < 1 := by
  change ((i.val : ℝ) + 1) / 8 < 1
  have hi : (i.val : ℝ) < 6 := by exact_mod_cast i.isLt
  linarith

private theorem stamp_pos (i : Fin 6) : 0 < stamp i := by
  change (0 : ℝ) < ((i.val : ℝ) + 1) / 8
  positivity

private theorem stamp_ne {i j : Fin 6} (h : i ≠ j) : stamp i ≠ stamp j :=
  fun he => h (stamp_inj he)

private def sideName (b : Bool) : N := .inl (some 0,b)
private def currentName (b : Bool) : N := .inl (none,b)

private theorem initial_eq : baseTree =
    .fork (stamp 0) (.cons (twig (sideName false)) (.cons (twig (sideName true))
      (.cons (.fork (stamp 1) (.cons (twig (currentName false))
        (.cons (twig (currentName true)) .nil))) .nil))) := by
  rfl

private theorem initial_nodes : baseTree.forkNodes = {stamp 0, stamp 1} := by
  simp [initial_eq, forkNodes, forestForkNodes, twig]

private theorem chart_unused : Unused 0 baseTree insertions := by
  simp [Unused, insertions, initial_nodes, stamp_ne (by decide : (2 : Fin 6) ≠ 0),
    stamp_ne (by decide : (2 : Fin 6) ≠ 1), stamp_ne (by decide : (3 : Fin 6) ≠ 0),
    stamp_ne (by decide : (3 : Fin 6) ≠ 1), stamp_ne (by decide : (4 : Fin 6) ≠ 0),
    stamp_ne (by decide : (4 : Fin 6) ≠ 1), stamp_ne (by decide : (5 : Fin 6) ≠ 0),
    stamp_ne (by decide : (5 : Fin 6) ≠ 1), stamp_ne (by decide : (2 : Fin 6) ≠ 3),
    stamp_ne (by decide : (2 : Fin 6) ≠ 4), stamp_ne (by decide : (2 : Fin 6) ≠ 5),
    stamp_ne (by decide : (3 : Fin 6) ≠ 4), stamp_ne (by decide : (3 : Fin 6) ≠ 5),
    stamp_ne (by decide : (4 : Fin 6) ≠ 5), ne_of_gt (stamp_pos _)]

private theorem chart_clocks {r : Rte} (hr : r ∈ routes 0 insertions baseTree) :
    (r.tree.windowForks univ).Nodup := by
  apply route_unique_clocks chart_unused hr
  simp [initial_eq, CompactTree.windowForks, CompactForest.windowForks, twig,
    stamp_ne (by decide : (0 : Fin 6) ≠ 1)]

private theorem free_insertion {r : Rte} (hr : r ∈ routes 0 insertions baseTree) {x : Level}
    (hx : x ∈ r.freeSlots) : x = stamp 2 ∨ x = stamp 3 ∨ x = stamp 4 ∨ x = stamp 5 := by
  have hm := (freeSlots_sub hr).subset hx
  simpa [insertions] using hm

private theorem free_not_old {r : Rte} (hr : r ∈ routes 0 insertions baseTree) {x : Level}
    (hx : x ∈ r.freeSlots) : x ≠ stamp 0 ∧ x ≠ stamp 1 ∧ x ≠ 0 ∧ x ≠ 1 := by
  rcases free_insertion hr hx with rfl | rfl | rfl | rfl
  all_goals exact ⟨stamp_ne (by decide),stamp_ne (by decide),(stamp_pos _).ne',(stamp_lt_one _).ne⟩

private theorem chart_names {r : Rte} (hr : r ∈ routes 0 insertions baseTree) :
    r.tree.labels = (currentName false ::ₘ sideName true ::ₘ sideName false ::ₘ
      mark 0 false ::ₘ mark 0 true ::ₘ mark 1 false ::ₘ mark 1 true ::ₘ currentName true ::ₘ 0) := by
  rw [route_names hr]
  simp [initial_eq, insertions, labels, forestLabels, twig, ← Multiset.cons_coe, Multiset.add_cons]

private theorem chart_nodup {r : Rte} (hr : r ∈ routes 0 insertions baseTree) :
    r.tree.labels.Nodup := by
  rw [chart_names hr]
  simp [mark, sideName, currentName]

private theorem named_marks {r : Rte} (hr : r ∈ routes 0 insertions baseTree) (b : Bool) :
    sideName b ∈ r.tree.labels ∧ currentName b ∈ r.tree.labels ∧
      mark 0 b ∈ r.tree.labels ∧ mark 1 b ∈ r.tree.labels := by
  cases b <;> simp [chart_names hr]

private theorem live_splits {r : Rte} (h : live r) :
    ¬ r.tree.shareLeaf (mark 0 false) (mark 0 true) ∧ split r ≠ stamp 1 ∧
    ¬ r.tree.shareLeaf (mark 1 false) (mark 1 true) ∧
    r.tree.sharedLevel (mark 1 false) (mark 1 true) = stamp 1 := by
  have hg : (1 - hardClockGate (stamp 1) (split r)) *
      (if r.tree.shareLeaf (mark 1 false) (mark 1 true) then 0
        else hardClockGate (stamp 1) (r.tree.sharedLevel (mark 1 false) (mark 1 true))) = 1 := by
    simpa [clockGateProduct, mixedSplitGates, clockGateFactor, h.1, split] using h.2
  have hn : split r ≠ stamp 1 := by
    intro he
    simp [hardClockGate, he] at hg
  have hs : ¬ r.tree.shareLeaf (mark 1 false) (mark 1 true) := by
    intro he
    simp [he] at hg
  refine ⟨h.1, hn, hs, ?_⟩
  simpa [hardClockGate, hn, hs] using hg

private theorem split_free {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hl : live r) (hf : ¬ old r) : split r ∈ r.freeSlots := by
  have hNode := sharedLevel_mem (chart_nodup hr) (named_marks hr false).2.2.1
    (named_marks hr true).2.2.1 hl.1
  apply ((route_has_slot hr _).mp hNode).resolve_right
  rw [initial_nodes, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hf, (live_splits hl).2.1⟩

private theorem assign_base (d : Row) (h : ℝ) (r : Rte) (u : Slots r) (z : LongList)
    (y : Level) : assign d true h r u z y (stamp 0) = z.2 ∧
      assign d true h r u z y (stamp 1) = z.1 := by
  simp [assign, clockAt, stamp_ne (by decide : (1 : Fin 6) ≠ 0)]

private theorem assign_endpoints (d : Row) (h : ℝ) {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hs : split r ∈ r.freeSlots) (u : Slots r) (z : LongList) (y : Level) :
    assign d true h r u z y 0 = 0 ∧ assign d true h r u z y 1 = 1 := by
  obtain ⟨_,_,hs0,hs1⟩ := free_not_old hr hs
  have hum (x : Level) (hx : x ∈ outerSlots r) : x ∈ r.freeSlots :=
    List.mem_toFinset.mp (Finset.mem_erase.mp hx).2
  have h0 : (0 : Level) ∉ outerSlots r := fun h => (free_not_old hr (hum _ h)).2.2.1 rfl
  have h1 : (1 : Level) ∉ outerSlots r := fun h => (free_not_old hr (hum _ h)).2.2.2 rfl
  simp [assign, (stamp_pos _).ne, (stamp_lt_one _).ne', hs0.symm, hs1.symm, h0, h1]

private theorem assign_change (d : Row) (h : ℝ) {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hs : split r ∈ r.freeSlots) (u : Slots r) (z : LongList) (y₀ y : Level) :
    assign d true h r u z y = Function.update (assign d true h r u z y₀) (split r) y := by
  funext t
  by_cases ht : t = split r
  · subst t
    have hne := free_not_old hr hs
    simp [assign, hne.1, hne.2.1]
  simp [assign, ht]

mutual
  private theorem forward_step {σ : Times} {x : N} {u a : Level} (T : ChartTree)
      {s : Step ChartTree} (hs : s ∈ steps x u a T)
      (ho : (T.retimeClocks σ).forward (σ a)) (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨ho.1, forward_steps P hs ho.2 ha⟩
      · exact ⟨ho.1, trivial, ho.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, ho.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_steps {σ : Times} {x : N} {u a : Level} (P : ChartForest)
      {s : Step ChartForest} (hs : s ∈ forestSteps x u a P)
      (ho : (P.retimeClocks σ).forward (σ a)) (ha : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases P with
    | nil => simp [forestSteps] at hs
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨forward_step T hs ho.1 ha, ho.2⟩
      · exact ⟨ho.1, forward_steps P hs ho.2 ha⟩
  termination_by structural P
end

private theorem forward_route {σ : Times} {a : Level} {xs : List (N × Level)} {T : ChartTree}
    {r : Rte} (hr : r ∈ routes a xs T) (ho : (T.retimeClocks σ).forward (σ a))
    (ha : r.allowed σ) : (r.tree.retimeClocks σ).forward (σ a) := by
  induction xs generalizing T r with
  | nil =>
    have he : r = ⟨[], T⟩ := by simpa only [routes, List.mem_singleton] using hr
    subst r
    exact ho
  | cons e es ih =>
    obtain ⟨x,u⟩ := e
    rw [routes] at hr
    obtain ⟨s,hs,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    exact ih (r := r) hr' (forward_step T hs ho (ha _ List.mem_cons_self))
      (fun i hi => ha i (List.mem_cons_of_mem _ hi))

private theorem chart_forward (d : Row) (h : ℝ) {r : Rte}
    (hr : r ∈ routes 0 insertions baseTree) (hs : split r ∈ r.freeSlots)
    (u : Slots r) (z : LongList) (hz : z.2 ≤ z.1) (y : Level)
    (hw : SKSharp.Long.Spine.weight d true h r u z y ≠ 0) :
    (r.tree.retimeClocks (assign d true h r u z y)).forward 0 := by
  let σ := assign d true h r u z y
  have hAllowed : r.allowed σ := by
    by_contra hNo
    apply hw
    unfold SKSharp.Long.Spine.weight scalar
    rw [Route.factor_eq, ite_eq_right hNo, mul_zero, zero_mul]
  have hab := assign_base d h r u z y
  change σ (stamp 0) = z.2 ∧ σ (stamp 1) = z.1 at hab
  have hZero : σ 0 = 0 := (assign_endpoints d h hr hs u z y).1
  have hInitial : (baseTree.retimeClocks σ).forward (σ 0) := by
    rw [initial_eq]
    change σ 0 ≤ σ (stamp 0) ∧ True ∧ True ∧
      (σ (stamp 0) ≤ σ (stamp 1) ∧ True ∧ True ∧ True) ∧ True
    rw [hZero, hab.1, hab.2]
    exact ⟨bot_le, trivial, trivial, ⟨hz, trivial, trivial, trivial⟩, trivial⟩
  have hRet := forward_route hr hInitial hAllowed
  rwa [hZero] at hRet

mutual
  private def forkList : ChartTree → List Level
    | .leaf _ => []
    | .fork q P => q :: forestList P
  termination_by structural T => T

  private def forestList : ChartForest → List Level
    | .nil => []
    | .cons T P => forkList T ++ forestList P
  termination_by structural P => P
end

mutual
  private theorem forkList_eq (T : ChartTree) : (↑(forkList T) : Multiset Level) = T.windowForks univ := by
    cases T with
    | leaf A => rfl
    | fork q P =>
      simp only [forkList, CompactTree.windowForks, mem_univ, ite_true, ← Multiset.cons_coe, forestList_eq]
  termination_by structural T

  private theorem forestList_eq (P : ChartForest) :
      (↑(forestList P) : Multiset Level) = P.windowForks univ := by
    cases P with
    | nil => rfl
    | cons T P =>
      simp only [forestList, CompactForest.windowForks, ← Multiset.coe_add, forkList_eq, forestList_eq]
  termination_by structural P
end

mutual
  private theorem forkList_strict (T : ChartTree) (σ : Times) (a : Level)
      (h : (a :: forkList T).Pairwise (fun x y => σ x < σ y)) :
      StrictAt (σ a) (T.retimeClocks σ) := by
    cases T with
    | leaf A => exact strict_leaf ..
    | fork q P =>
      rw [forkList, List.pairwise_cons] at h
      exact (strict_fork ..).2 ⟨h.1 _ List.mem_cons_self, forestList_strict P σ q h.2⟩
  termination_by structural T

  private theorem forestList_strict (P : ChartForest) (σ : Times) (a : Level)
      (h : (a :: forestList P).Pairwise (fun x y => σ x < σ y)) :
      orderedForest (σ a) (P.retimeClocks σ) := by
    cases P with
    | nil => trivial
    | cons T P =>
      rw [forestList, List.pairwise_cons, List.pairwise_append] at h
      apply (ordered_cons ..).2
      exact ⟨forkList_strict T σ a (List.pairwise_cons.mpr
        ⟨fun q hq => h.1 q (List.mem_append_left _ hq), h.2.1⟩),
        forestList_strict P σ a (List.pairwise_cons.mpr
          ⟨fun q hq => h.1 q (List.mem_append_right _ hq), h.2.2.1⟩)⟩
  termination_by structural P
end

private theorem chart_surrogate {r : Rte} (hr : r ∈ routes 0 insertions baseTree) :
    ∃ σ : Times, σ 1 = 1 ∧ StrictAt (σ 0) (r.tree.retimeClocks σ) ∧
      Set.InjOn σ (↑(insert 1 r.tree.forkNodes) : Set Level) := by
  let l := 0 :: (forkList r.tree ++ [1])
  have hm (q : Level) : q ∈ forkList r.tree ↔ q ∈ r.tree.forkNodes := by
    rw [← Multiset.mem_coe, forkList_eq, CompactTree.mem_windowForks]
    simp
  have hEnds (q : Level) (hq : q ∈ forkList r.tree) : q ≠ 0 ∧ q ≠ 1 := by
    rcases (route_has_slot hr q).1 ((hm q).1 hq) with hf | ho
    · exact (free_not_old hr hf).2.2
    · rw [initial_nodes, Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl
      all_goals exact ⟨(stamp_pos _).ne', (stamp_lt_one _).ne⟩
  have hn : l.Nodup := by
    have hF : (forkList r.tree).Nodup := Multiset.coe_nodup.mp (forkList_eq _ ▸ chart_clocks hr)
    change (0 :: (forkList r.tree ++ [1])).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hF, by simp, ?_⟩⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => (hEnds 0 h).1 rfl, zero_ne_one⟩
    · intro x hx y hy he
      exact (hEnds x hx).2 (he.trans (List.mem_singleton.mp hy))
  have hlen : 0 < l.length - 1 := by simp [l]
  let σ (q : Level) : Level :=
    ⟨min (l.idxOf q : ℝ) (l.length - 1 : ℕ) / (l.length - 1 : ℕ), by
      have hp : (0 : ℝ) < ((l.length - 1 : ℕ) : ℝ) := by exact_mod_cast hlen
      exact ⟨div_nonneg (le_min (Nat.cast_nonneg _) hp.le) hp.le,
        (div_le_one hp).2 (min_le_right ..)⟩⟩
  have hVal (q : Level) (hq : q ∈ l) :
      (σ q : ℝ) = (l.idxOf q : ℝ) / (l.length - 1 : ℕ) := by
    have hi := List.idxOf_lt_length_of_mem hq
    have hb : l.idxOf q ≤ l.length - 1 := by omega
    exact congrArg (fun x : ℝ => x / (l.length - 1 : ℕ)) (min_eq_left (by exact_mod_cast hb))
  have hOrd : l.Pairwise (fun x y => σ x < σ y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    change (σ l[i] : ℝ) < (σ l[j] : ℝ)
    rw [hVal _ (List.getElem_mem hi), hVal _ (List.getElem_mem hj),
      hn.idxOf_getElem i, hn.idxOf_getElem j, div_lt_div_iff_of_pos_right (by exact_mod_cast hlen)]
    exact_mod_cast hij
  have hLast : l[l.length - 1]'(by omega) = 1 := by
    have he : l = (0 :: forkList r.tree) ++ [1] := by simp [l]
    simp [he, List.getElem_append_right]
  have h1 : σ 1 = 1 := by
    apply Subtype.ext
    change (σ 1 : ℝ) = 1
    rw [← hLast, hVal _ (List.getElem_mem _), hn.idxOf_getElem _, div_self (by exact_mod_cast hlen.ne')]
  refine ⟨σ, h1, forkList_strict _ _ _ (hOrd.sublist ?_), ?_⟩
  · have he : l = (0 :: forkList r.tree) ++ [1] := by simp [l]
    rw [he]
    exact List.sublist_append_left ..
  · have hL (q : Level) (hq : q ∈ (↑(insert 1 r.tree.forkNodes) : Set Level)) : q ∈ l := by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simp [l]
      · simp [l, (hm q).2 hq]
    intro p hp q hq he
    have hv := congrArg (fun x : Level => (x : ℝ)) he
    rw [hVal p (hL p hp), hVal q (hL q hq), div_left_inj' (by exact_mod_cast hlen.ne')] at hv
    exact (List.idxOf_inj (hL p hp)).1 (by exact_mod_cast hv)

private abbrev Native (d : Row) := AnisotropicDisorderBrownianSample d.D.N
private abbrev State (d : Row) := AnisotropicObservationState d.D.N
private abbrev Focus := LeafFocus N
private abbrev Spins (d : Row) := N → Configuration d.D.N
private abbrev Read (d : Row) (M : Finset N) := Assignment (Configuration d.D.N) M
private abbrev ALaw (d : Row) (F : Focus) := anchoredLaw d.D d.ht.1 F.stem
private abbrev AOutcome (d : Row) (F : Focus) := AnchoredOutcome d.D F.stem
private abbrev FLaw (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest) :=
  S.forkLaw (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s q P
private abbrev FOutcome (d : Row) (S : ChartSpine) (P : ChartForest) :=
  Native d × (Heat.Spine.SideOutcome d.D.N S × Heat.Spine.ForkOutcome d.D.N P)

private def nativeAt (d : Row) (q : Level) (ω : Native d) : State d :=
  anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val q ω

private theorem nativeAt_adapted (d : Row) (q : Level) :
    Measurable[anisotropicBrownianFiltration d.D.N (q : ℝ).toNNReal] (nativeAt d q) :=
  adapted_anisotropicNativeObservation _ _ _

private def aSpins (d : Row) (F : Focus) (ω : AOutcome d F) : Spins d :=
  anchoredSpins d.D F.stem F.terminal ω

private def fSpins (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest)
    (ω : FOutcome d S P) : Spins d :=
  readName (S.continuationShape (.fork q P)) (S.readFork q P ω)

private def aRead (d : Row) (F : Focus) (M : Finset N) (ω : AOutcome d F) :
    Native d × Read d M := (ω.1.1, fun x => aSpins d F ω x)

private def fRead (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest) (M : Finset N)
    (ω : FOutcome d S P) : State d × Read d M :=
  (nativeAt d q ω.1, fun x => fSpins d S q P ω x)

private theorem aRead_meas (d : Row) (F : Focus) (M : Finset N) :
    Measurable (aRead d F M) :=
  measurable_fst.fst.prodMk (Measurable.of_eval fun x =>
    anchoredSpins_measurable d.D F.stem F.terminal x)

private theorem fRead_meas (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest) (M : Finset N) :
    Measurable (fRead d S q P M) := by
  let _ := outcomeSingleton (S := Configuration d.D.N) (S.continuationShape (.fork q P))
  exact ((nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
      |>.comp measurable_fst).prodMk
    ((measurable_of_finite (fun u : Outcome (Configuration d.D.N) (S.continuationShape (.fork q P)) =>
      (fun x : M => readName (S.continuationShape (.fork q P)) u x : Read d M))).comp
        (S.readFork_measurable q P))

private theorem product_map_eq {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {P : Measure α} {Q : Measure β}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : α → γ × δ} {b : β → γ × δ}
    (ha : Measurable a) (hb : Measurable b)
    (h : ∀ (W : γ → ℝ) (G : δ → ℝ), Measurable W → (∀ x, ‖W x‖ ≤ 1) →
      (∫ x, W (a x).1 * G (a x).2 ∂P) = ∫ x, W (b x).1 * G (b x).2 ∂Q) :
    P.map a = Q.map b := by
  apply Measure.ext_prod
  intro A B hA hB
  have he (x : γ × δ) :
      (A ×ˢ B).indicator (1 : γ × δ → ℝ) x =
        A.indicator (1 : γ → ℝ) x.1 * B.indicator (1 : δ → ℝ) x.2 := by
    by_cases hx : x.1 ∈ A <;> by_cases hy : x.2 ∈ B <;> simp [hx, hy]
  have hW : Measurable (A.indicator (1 : γ → ℝ)) := measurable_const.indicator hA
  have hWB (x : γ) : ‖A.indicator (1 : γ → ℝ) x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hABm : Measurable ((A ×ˢ B).indicator (1 : γ × δ → ℝ)) := measurable_const.indicator hAB
  have hh : (P.map a).real (A ×ˢ B) = (Q.map b).real (A ×ˢ B) := by
    rw [← integral_indicator_one hAB, ← integral_indicator_one hAB,
      integral_map ha.aemeasurable hABm.aestronglyMeasurable,
      integral_map hb.aemeasurable hABm.aestronglyMeasurable]
    simp_rw [he]
    exact h _ _ hW hWB
  have hi := congrArg ENNReal.ofReal hh
  rwa [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at hi

private theorem integral_of_same_map {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure α} {Q : Measure β} {a : α → γ} {b : β → γ}
    (ha : Measurable a) (hb : Measurable b) (h : P.map a = Q.map b)
    (f : γ → ℝ) (hf : Measurable f) :
    (∫ x, f (a x) ∂P) = ∫ x, f (b x) ∂Q := by
  rw [← integral_map ha.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hb.aemeasurable hf.aestronglyMeasurable, h]

private theorem aRead_eval (d : Row) {T : ChartTree} {a : N} {F : Focus}
    (hF : T.focus a = some F) (hn : T.labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ T.labels) (G : Read d M → ℝ)
    (W : Native d → ℝ) (hW : Measurable W) {C : ℝ} (hC : ∀ ω, ‖W ω‖ ≤ C) :
    T.anchoredNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s a M G W =
      ∫ ω, W (aRead d F M ω).1 * G (aRead d F M ω).2 ∂ALaw d F := by
  have ht := (T.focus_facts a F hF).1
  have hc (x : N) (hx : x ∈ M) : (F.stem.plug (.leaf F.terminal)).labels.count x = 1 := by
    rw [← ht]
    exact Multiset.count_eq_one_of_mem hn (hM x hx)
  rw [CompactTree.anchoredNamed, hF, Option.elim_some,
    Heat.Spine.anchoredNamed_sideLaw _ _ _ _ _ _ _ _ hW hC hc]
  rfl

private theorem fork_prefix_law (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest)
    {a : N} (ha : a ∈ forestLabels P) {F : Focus}
    (hF : (S.plug (.fork q P)).focus a = some F)
    (ho : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, x ∈ (S.plug (.fork q P)).labels) :
    let f := fun ω => (nativeAt d q (aRead d F M ω).1, (aRead d F M ω).2)
    (ALaw d F).map f = (FLaw d S q P).map (fRead d S q P M) := by
  intro f
  let _ := anchoredLaw_probability d.D d.ht.1 F.stem
  let _ := S.forkLaw_probability (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s q P
  have hm : Measurable f := by
    have h := (nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F M).fst).prodMk (aRead_meas d F M).snd
  apply product_map_eq hm (fRead_meas d S q P M)
  intro W G hW hB
  let w : Native d → ℝ := W ∘ nativeAt d q
  have hwm : Measurable[anisotropicBrownianFiltration d.D.N (q : ℝ).toNNReal] w :=
    hW.comp (nativeAt_adapted d q)
  have hwg := hwm.mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
  have hc (x : N) (hx : x ∈ M) : (S.plug (.fork q P)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (hM x hx)
  exact (aRead_eval d hF hn M hM G w hwg (fun v => hB _)).symm.trans
    (CompactTree.anchoredNamed_at_fork _ _ _ S q P a ha ho hn M G hc w hwm (fun v => hB _))

private theorem trim_read_law (d : Row) (T J : ChartTree) (σ : Times) (v q : Level)
    (keep : N → Prop) {a : N} (ha : a ∈ T.labels) (hk : keep a)
    (hn : T.labels.Nodup) (hTrim : T.trimKeep keep = some J) (hv : v ∉ J.forkNodes)
    (ho : (T.retimeClocks (Function.update σ v q)).forward 0) {F E : Focus}
    (hF : (T.retimeClocks (Function.update σ v q)).focus a = some F)
    (hE : (J.retimeClocks σ).focus a = some E) (hJ : J.labels.Nodup)
    (M : Finset N) (hM : ∀ x ∈ M, keep x) (hMT : ∀ x ∈ M, x ∈ T.labels)
    (hMJ : ∀ x ∈ M, x ∈ J.labels) :
    (ALaw d F).map (aRead d F M) = (ALaw d E).map (aRead d E M) := by
  let _ := anchoredLaw_probability d.D d.ht.1 F.stem
  let _ := anchoredLaw_probability d.D d.ht.1 E.stem
  apply product_map_eq (aRead_meas d F M) (aRead_meas d E M)
  intro W G hW hB
  exact (aRead_eval d hF (by simpa only [CompactTree.retime_labels] using hn) M
    (fun x hx => by simpa only [CompactTree.retime_labels] using hMT x hx) G W hW hB).symm.trans
    ((CompactTree.anchoredNamed_trim_moving _ _ _ a T J keep hk hTrim hn ha
      M hM G W σ v q hv ho).trans
      (aRead_eval d hE (by simpa only [CompactTree.retime_labels] using hJ) M
        (fun x hx => by simpa only [CompactTree.retime_labels] using hMJ x hx) G W hW hB))

private theorem fSpins_active (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest)
    (hn : (S.plug (.fork q P)).labels.Nodup) (x : N) (hx : x ∈ forestLabels P) (ω : FOutcome d S P) :
    fSpins d S q P ω x = forestReadName (Configuration d.D.N) (forestShapeOf P).1 x ω.2.2 := by
  let V := S.continuationShape (.fork q P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hP : (forestShapeLabels (forestShapeOf P).1).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf P).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels (forestShapeOf P).1 := by
    rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
    exact hx
  obtain ⟨s,hs⟩ := occursForest_exists x (forestShapeOf P).1 ω.2.2 hx'
  exact (readName_of_occurs V (S.readFork q P ω) x hV (.inr (.inl hs))).trans
    (readName_of_occurs (.fork (forestShapeOf P).1) ω.2.2 x hP hs).symm

private theorem fSpins_exterior (d : Row) (S : ChartSpine) (q : Level) (P : ChartForest)
    (hn : (S.plug (.fork q P)).labels.Nodup) {x : N}
    (hx : x ∈ (S.plug (.fork q P)).labels) (he : x ∉ forestLabels P)
    (ω : FOutcome d S P) :
    fSpins d S q P ω x = forestReadName (Configuration d.D.N) S.sideShape x ω.2.1 := by
  let V := S.continuationShape (.fork q P)
  have hV : (shapeLabels V).count x ≤ 1 := by
    rw [S.continuationShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    change ((forestShapeLabels S.sideShape + (forestShapeLabels (forestShapeOf P).1 + 0))).count x ≤ 1 at hV
    simp only [Multiset.add_zero, Multiset.count_add] at hV
    omega
  have hx' : x ∈ forestShapeLabels S.sideShape := by
    rw [Heat.Spine.sideShape_labels]
    rw [Heat.Spine.plug_labels, Multiset.mem_add] at hx
    exact hx.resolve_right he
  obtain ⟨s,hs⟩ := occursForest_exists x S.sideShape ω.2.1 hx'
  exact (readName_of_occurs V (S.readFork q P ω) x hV (.inl hs)).trans
    (readName_of_occurs (.fork S.sideShape) ω.2.1 x hS hs).symm

private structure Fork (T : ChartTree) (v : Level) where
  stem : ChartSpine
  forest : ChartForest
  tree_eq : T = stem.plug (.fork v forest)
  avoids : stem.avoidsWindow {v}
  fresh : forest.windowForks {v} = 0

private theorem has_fork {T : ChartTree} {v : Level} (hn : (T.windowForks univ).Nodup)
    (hv : v ∈ T.forkNodes) : Nonempty (Fork T v) := by
  obtain ⟨S,P,he,hs,hp⟩ := T.windowFork_unique_spine {v} v (unique_slot hn hv)
  exact ⟨⟨S,P,he,hs,hp⟩⟩

private theorem fork_nodup {T : ChartTree} {v : Level} (K : Fork T v)
    (hn : T.labels.Nodup) : (forestLabels K.forest).Nodup := by
  rw [K.tree_eq, Heat.Spine.plug_labels] at hn
  exact (Multiset.nodup_add.mp hn).2.1

private theorem fork_retime {T : ChartTree} {v : Level} (K : Fork T v) (σ : Times) :
    T.retimeClocks σ = (K.stem.retimeClocks σ).plug (.fork (σ v) (K.forest.retimeClocks σ)) := by
  exact (congrArg (CompactTree.retimeClocks σ) K.tree_eq).trans (Heat.Spine.retime_plug ..)

private theorem separated_of_children {x y : N} (P : ChartForest)
    (h : ∀ V ∈ P.trees, ¬ (x ∈ V.labels ∧ y ∈ V.labels)) : separatedAtFork x y P := by
  cases P with
  | nil => trivial
  | cons V P =>
    exact ⟨h V List.mem_cons_self, separated_of_children P
      (fun A hA => h A (List.mem_cons_of_mem _ hA))⟩
termination_by structural P

private theorem separated_retime {x y : N} (P : ChartForest) (σ : Times) (h : separatedAtFork x y P) :
    separatedAtFork x y (P.retimeClocks σ) := by
  cases P with
  | nil => trivial
  | cons V P =>
    exact ⟨fun he => h.1 (by simpa only [CompactTree.retime_labels] using he),
      separated_retime P σ h.2⟩
termination_by structural P

private theorem fork_pair {T : ChartTree} {v : Level} (K : Fork T v)
    (hv : v < 1) (hn : T.labels.Nodup) {x y : N} (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (he : T.sharedLevel x y = v) :
    x ∈ forestLabels K.forest ∧ y ∈ forestLabels K.forest ∧ separatedAtFork x y K.forest := by
  let A : ChartTree := .fork v K.forest
  have hT : T = K.stem.plug A := K.tree_eq
  have hS := K.stem.excludesClock_of_avoidsWindow {v} v (Set.mem_singleton _) K.avoids
  have hBoth := K.stem.mem_of_sharedLevel_excluded A v hv hS x y (hT ▸ hx) (hT ▸ hy) (hT ▸ he)
  refine ⟨hBoth.1, hBoth.2, separated_of_children _ (fun V hV hB => ?_)⟩
  have hi := K.stem.level_in_plug A (hT ▸ hn) hBoth.1 hBoth.2
  have hj := CompactForest.sameChild_level (fork_nodup K hn) v hV hB.1 hB.2
  have hnF : v ∉ forestForkNodes K.forest := by
    intro hm
    have ht := (CompactForest.mem_windowForks {v} v K.forest).mpr ⟨Set.mem_singleton _, hm⟩
    simp only [K.fresh, Multiset.notMem_zero] at ht
  have hchild (P : ChartForest) (h : V ∈ P.trees) : V.forkNodes ⊆ forestForkNodes P := by
    induction P using CompactForest.rec (motive_1 := fun _ => True) with
    | leaf | fork => trivial
    | nil => exact (List.not_mem_nil h).elim
    | cons U P _ ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Finset.subset_union_left
      · exact (ih h).trans Finset.subset_union_right
  have hnV : v ∉ V.forkNodes := fun hm => hnF (hchild K.forest hV hm)
  exact (V.sharedLevel_ne_noClock v hv x y hnV) (hj.symm.trans (hi.symm.trans (hT ▸ he)))

private theorem oldLabels_stay {r : Rte}
    (hr : r ∈ routes 0 insertions baseTree) (K : Fork r.tree (stamp 1)) (b : Bool) :
    currentName b ∈ forestLabels K.forest ∧ sideName b ∉ forestLabels K.forest := by
  have ha : Below (stamp 1) (currentName b) True baseTree := by
    cases b <;> simp [initial_eq, Below, BelowForest, forestLabels, labels, twig,
      currentName, stamp_ne (by decide : (0 : Fin 6) ≠ 1)]
  have hb : Below (stamp 1) (sideName b) False baseTree := by
    cases b <;> simp [initial_eq, Below, BelowForest, forestLabels, labels, twig,
      currentName, sideName, stamp_ne (by decide : (0 : Fin 6) ≠ 1)]
  have hA := ha.route hr (by
    intro e he
    cases b <;> simp [insertions] at he <;> rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨stamp_ne (by decide), by simp [mark, currentName]⟩)
  have hB := hb.route hr (by
    intro e he
    cases b <;> simp [insertions] at he <;> rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨stamp_ne (by decide), by simp [mark, sideName]⟩)
  rw [K.tree_eq] at hA hB
  exact ⟨(hA.in_fork K.stem).mpr trivial, fun h => (hB.in_fork K.stem).mp h⟩

private theorem cross_split (S : ChartSpine) (T : ChartTree)
    (hn : (S.plug T).labels.Nodup) {x x' y : N}
    (hx : x ∈ T.labels) (hx' : x' ∈ T.labels)
    (hy : y ∉ T.labels) (hY : y ∈ (S.plug T).labels) :
    (S.plug T).sharedLevel x y = (S.plug T).sharedLevel x' y := by
  induction S with
  | hole => exact (hy hY).elim
  | fork p L S R ih =>
    have ho := (Heat.Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx
    have ho' := (Heat.Spine.fork p L S R).omitsOutside_of_plug_nodup T hn hx'
    simp only [Heat.Spine.plug, sharedLevel, Rearranged.append_level,
      Rearranged.skip _ (fun h : x ∈ forestLabels L ∧ y ∈ forestLabels L => ho.1 h.1),
      Rearranged.skip _ (fun h : x' ∈ forestLabels L ∧ y ∈ forestLabels L => ho'.1 h.1),
      sharedLevelForest, S.mem_plug T hx, S.mem_plug T hx', true_and]
    by_cases hm : y ∈ (S.plug T).labels
    · simp only [hm, ite_true]
      apply ih ?_ hm
      simp only [Heat.Spine.plug, labels, Heat.Spine.append_labels, forestLabels,
        Multiset.nodup_add] at hn
      exact hn.2.1.1
    · simp only [hm, ite_false]
      rw [Rearranged.skip _ (fun h : x ∈ forestLabels R ∧ y ∈ forestLabels R => ho.2.2 h.1),
        Rearranged.skip _ (fun h : x' ∈ forestLabels R ∧ y ∈ forestLabels R => ho'.2.2 h.1)]

private def retained : Finset N := {sideName false, sideName true, mark 1 false, mark 1 true}
private def observed : Finset N := retained ∪ pairOnly

private theorem side_retained (b : Bool) : sideName b ∈ retained := by
  cases b <;> simp [retained]

private theorem pair_retained (b : Bool) : mark 1 b ∈ retained := by
  cases b <;> simp [retained]

private theorem side_observed (b : Bool) : sideName b ∈ observed :=
  Finset.mem_union_left _ (side_retained b)

private theorem pair_observed (i : ℕ) (hi : i = 0 ∨ i = 1) (b : Bool) : mark i b ∈ observed := by
  rcases hi with rfl | rfl
  · exact Finset.mem_union_right _ (by cases b <;> simp [pairOnly])
  · exact Finset.mem_union_left _ (pair_retained b)

private theorem original_observations {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    {x : N} (hx : x ∈ observed) : x ∈ r.tree.labels := by
  simp only [observed, retained, pairOnly, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | rfl | rfl) <;> simp [chart_names hr]

private def originalName : N → Prop
  | .inl _ => True
  | .inr _ => False

private theorem original_trim {r : Rte} (hr : r ∈ routes 0 insertions baseTree) :
    r.tree.trimKeep originalName = some baseTree := by
  rw [route_prune (keep := originalName) (by
    intro e he
    simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact not_false) hr]
  simp [initial_eq, trimKeep, CompactForest.trimKeep, twig, sideName, currentName, originalName]

private theorem original_pair_avoids {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hs : split r ∈ r.freeSlots) {σ : Times} (hTop : σ 1 = 1)
    (ho : (r.tree.retimeClocks σ).orderedForks)
    (hinj : Set.InjOn σ (↑(insert 1 r.tree.forkNodes) : Set Level)) {x y : N}
    (hx : x ∈ r.tree.labels) (hy : y ∈ r.tree.labels) (hx' : originalName x) (hy' : originalName y) :
    r.tree.sharedLevel x y ≠ split r := by
  have hT : (r.tree.retimeClocks σ).trimKeep originalName = some (baseTree.retimeClocks σ) := by
    rw [CompactTree.retime_trim, original_trim hr, Option.map_some]
  have hn : (r.tree.retimeClocks σ).labels.Nodup := by
    rw [CompactTree.retime_labels]
    exact chart_nodup hr
  have hc (x : N) (h : x ∈ r.tree.labels) : (r.tree.retimeClocks σ).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (by rwa [CompactTree.retime_labels])
  have hg := (CompactTree.trim_pair_geometry originalName _ _ ho hx' hy' (hc x hx) (hc y hy) hT).2
  rw [CompactTree.retime_sharedLevel σ hTop, CompactTree.retime_sharedLevel σ hTop] at hg
  have hB : baseTree.sharedLevel x y ∈ insert 1 r.tree.forkNodes := by
    rcases Finset.mem_insert.mp (sharedLevel_in_slots x y baseTree) with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem ((route_has_slot hr _).2 (Or.inr he))
  have hEq := hinj (sharedLevel_in_slots x y r.tree) hB hg
  intro hV
  have hV' : split r = baseTree.sharedLevel x y := hV.symm.trans hEq
  have hZ := sharedLevel_in_slots x y baseTree
  rw [← hV', initial_nodes] at hZ
  obtain ⟨h0,h1,_,hTop'⟩ := free_not_old hr hs
  simp [h0, h1, hTop'] at hZ

private theorem retained_pair_avoids {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hs : split r ∈ r.freeSlots) (hl : live r) {σ : Times} (hTop : σ 1 = 1)
    (ho : (r.tree.retimeClocks σ).orderedForks)
    (hinj : Set.InjOn σ (↑(insert 1 r.tree.forkNodes) : Set Level))
    (K : Fork r.tree (stamp 1))
    (hM : ∀ b, mark 1 b ∈ forestLabels K.forest)
    {x y : N} (hx : x ∈ retained) (hy : y ∈ retained) (hne : x ≠ y) :
    r.tree.sharedLevel x y ≠ split r := by
  have hSplit (a b : Bool) : r.tree.sharedLevel (sideName a) (sideName b) ≠ split r :=
    original_pair_avoids hr hs hTop ho hinj (named_marks hr a).1 (named_marks hr b).1 trivial trivial
  have hCross (a b : Bool) : r.tree.sharedLevel (mark 1 a) (sideName b) ≠ split r := by
    have hb := oldLabels_stay hr K b
    have h := cross_split K.stem (.fork (stamp 1) K.forest) (K.tree_eq ▸ chart_nodup hr)
      (hM a) hb.1 hb.2 (K.tree_eq ▸ (named_marks hr b).1)
    have he : r.tree.sharedLevel (mark 1 a) (sideName b) =
        r.tree.sharedLevel (currentName b) (sideName b) := K.tree_eq.symm ▸ h
    rw [he]
    exact original_pair_avoids hr hs hTop ho hinj (named_marks hr b).2.1 (named_marks hr b).1 trivial trivial
  have hRet (a b : Bool) (h : mark 1 a ≠ (mark 1 b : N)) :
      r.tree.sharedLevel (mark 1 a) (mark 1 b) ≠ split r := by
    cases a <;> cases b
    · exact (h rfl).elim
    · rw [(live_splits hl).2.2.2]
      exact (live_splits hl).2.1.symm
    · rw [sharedLevel_comm, (live_splits hl).2.2.2]
      exact (live_splits hl).2.1.symm
    · exact (h rfl).elim
  have hg (z : N) (hz : z ∈ retained) :
      (∃ b, z = sideName b) ∨ (∃ b, z = mark 1 b) := by
    simp only [retained, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩
  rcases hg x hx with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases hg y hy with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · exact hSplit a b
  · rw [sharedLevel_comm]
    exact hCross b a
  · exact hCross a b
  · exact hRet a b hne

private theorem fork_inside_ge {T : ChartTree} {v : Level} (K : Fork T v) (hn : T.labels.Nodup)
    {σ : Times} (hTop : σ 1 = 1) (hO : (T.retimeClocks σ).forward 0)
    {x y : N} (hx : x ∈ forestLabels K.forest) (hy : y ∈ forestLabels K.forest) :
    σ v ≤ σ (T.sharedLevel x y) := by
  let S := K.stem.retimeClocks σ
  let P := K.forest.retimeClocks σ
  have he : T.retimeClocks σ = S.plug (.fork (σ v) P) := fork_retime K σ
  rw [he] at hO
  have hf := (S.clockOrdered_plug 0 (.fork (σ v) P)).mp hO
  have hn' : (S.plug (.fork (σ v) P)).labels.Nodup := by
    rw [← he, CompactTree.retime_labels]
    exact hn
  have hx' : x ∈ (CompactTree.fork (σ v) P).labels := by
    change x ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hy' : y ∈ (CompactTree.fork (σ v) P).labels := by
    change y ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  rw [← CompactTree.retime_sharedLevel σ hTop, he, S.level_in_plug _ hn' hx' hy']
  exact Heat.Spine.sharedLevel_ge_clock x y (σ v) (.fork (σ v) P) ⟨le_rfl, hf.2.2.2⟩

private theorem fork_cross_lt {T : ChartTree} {v : Level} (K : Fork T v) (hn : T.labels.Nodup)
    {σ : Times} (hTop : σ 1 = 1) (hO : StrictAt (σ 0) (T.retimeClocks σ))
    {x y : N} (hx : x ∈ forestLabels K.forest) (hy : y ∉ forestLabels K.forest)
    (hY : y ∈ T.labels) : σ (T.sharedLevel x y) < σ v := by
  let S := K.stem.retimeClocks σ
  let P := K.forest.retimeClocks σ
  have he : T.retimeClocks σ = S.plug (.fork (σ v) P) := fork_retime K σ
  rw [he] at hO
  rw [← CompactTree.retime_sharedLevel σ hTop, he]
  have hn' : (S.plug (.fork (σ v) P)).labels.Nodup := by
    rw [← he, CompactTree.retime_labels]
    exact hn
  have hx' : x ∈ (CompactTree.fork (σ v) P).labels := by
    change x ∈ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hy' : y ∉ (CompactTree.fork (σ v) P).labels := by
    change y ∉ forestLabels (K.forest.retimeClocks σ)
    rwa [CompactForest.retime_labels]
  have hY' : y ∈ (S.plug (.fork (σ v) P)).labels := by
    rwa [← he, CompactTree.retime_labels]
  exact ((stem_bounds S hO).2 _ (Placement.crossing S _ hn' hx' hy' hY')).2

private theorem trim_at_fork {T : ChartTree} {v : Level} (K : Fork T v) (hn : T.labels.Nodup)
    (hkeep : ∀ x ∈ retained, ∀ y ∈ retained, x ≠ y → T.sharedLevel x y ≠ v)
    (hx : mark 0 false ∈ forestLabels K.forest) :
    ∃ (a : N) (J : ChartTree), a ∈ forestLabels K.forest ∧
      (mark 1 false ∈ forestLabels K.forest → a = mark 1 false) ∧
      v ∉ J.forkNodes ∧ T.trimKeep (fun x => x ∈ retained ∨ x = a) = some J := by
  obtain ⟨n,B,hB'⟩ := K.forest.exists_indexedForest
  have hB := hB'.symm
  have hChild {k : ℕ} (G : Fin k → ChartTree) (i : Fin k) :
      G i ∈ (indexedForest G).trees := by
    induction k with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      cases i using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem _ (ih (fun j => G j.succ) i)
  have hNodes {k : ℕ} (G : Fin k → ChartTree) (i : Fin k) :
      (G i).forkNodes ⊆ forestForkNodes (indexedForest G) := by
    induction k with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      cases i using Fin.cases with
      | zero => exact Finset.subset_union_left
      | succ i => exact (ih (fun j => G j.succ) i).trans Finset.subset_union_right
  have hnB : (forestLabels (indexedForest B)).Nodup := hB ▸ fork_nodup K hn
  have hT : T = K.stem.plug (.fork v (indexedForest B)) :=
    K.tree_eq.trans (congrArg (fun P => K.stem.plug (.fork v P)) hB)
  have hNo : v ∉ forestForkNodes (indexedForest B) := by
    intro hm
    have ht := (CompactForest.mem_windowForks {v} v K.forest).mpr ⟨Set.mem_singleton _, hB.symm ▸ hm⟩
    simp only [K.fresh, Multiset.notMem_zero] at ht
  have hS := K.stem.excludesClock_of_avoidsWindow {v} v (Set.mem_singleton _) K.avoids
  have hUnique (i j : Fin n) (hi : ∃ x ∈ (B i).labels, x ∈ retained)
      (hj : ∃ x ∈ (B j).labels, x ∈ retained) : i = j := by
    by_contra hij
    obtain ⟨x,hxI,hxR⟩ := hi
    obtain ⟨y,hyJ,hyR⟩ := hj
    have hne : x ≠ y := fun e => hij (Cubic.unique_child_index B hnB hxI (e.symm ▸ hyJ))
    have hV := CompactForest.distinctChildren_level hnB v (hChild B i)
      (hChild B j)
      (fun e => hij (Cubic.unique_child_index B hnB hxI (by rw [← e]; exact hxI))) hxI hyJ
    have hp (z : N) (hz : ∃ i, z ∈ (B i).labels) : z ∈ (CompactTree.fork v (indexedForest B)).labels :=
      (mem_indexedForest_labels B z).2 hz
    have hh := K.stem.level_in_plug (.fork v (indexedForest B)) (hT ▸ hn)
      (hp x ⟨i,hxI⟩) (hp y ⟨j,hyJ⟩)
    exact hkeep x hxR y hyR hne ((congrArg (fun U : ChartTree => U.sharedLevel x y) hT).trans (hh.trans hV))
  by_cases hm : mark 1 false ∈ forestLabels K.forest
  · let a : N := mark 1 false
    obtain ⟨i,hi⟩ := (mem_indexedForest_labels B a).mp (hB ▸ hm)
    let keep (x : N) := x ∈ retained ∨ x = a
    have hOther (j : Fin n) (hj : j ≠ i) (x : N) (hxJ : x ∈ (B j).labels) : ¬keep x := by
      rintro (h | rfl)
      · exact hj (hUnique j i ⟨x,hxJ,h⟩ ⟨a,hi,pair_retained false⟩)
      · exact hj (Cubic.unique_child_index B hnB hxJ hi)
    obtain ⟨V,hV⟩ := Sites.keep_member keep a (Or.inr rfl) (B i) hi
    have hTrim : (CompactTree.fork v (indexedForest B)).trimKeep keep = some V := by
      rw [CompactTree.trimKeep, indexedForest_trim_one B i keep V hV hOther]
    have hNoV : v ∉ V.forkNodes := fun h =>
      hNo ((show (B i).forkNodes ⊆ forestForkNodes (indexedForest B) from
        hNodes B i) ((CompactTree.trimKeep_forkNodes keep _ _ hV) h))
    exact ⟨a, (K.stem.trimSide keep).plug V, hm, fun _ => rfl,
      (K.stem.trimSide keep).notMem_plug_forkNodes V (K.stem.trimSide_excludesClock keep hS) hNoV,
      (congrArg (CompactTree.trimKeep keep) hT).trans (K.stem.trim_side_plug keep _ _ hTrim)⟩
  · have hOff (i : Fin n) : v ∉ (B i).forkNodes := fun hi => hNo (hNodes B i hi)
    obtain ⟨a,i,J,ha,hJ,hTrim⟩ := trim_late_anchor B K.stem v hS hOff (fun x => x ∈ retained)
      hnB hUnique (mark 0 false) (hB ▸ hx)
    exact ⟨a,J,hB.symm ▸ (mem_indexedForest_labels B a).2 ⟨i,ha⟩,fun h => (hm h).elim,hJ,
      (congrArg (CompactTree.trimKeep (fun x => x ∈ retained ∨ x = a)) hT).trans hTrim⟩

private def clipWeight (d : Row) (z : LongList) (w : Spins d) : ℝ :=
  UpperFlank.centeredPairClipAt d.D d.H z.2 (w (sideName false)) (w (sideName true))

private def pairValue (d : Row) (q : Level) (i : ℕ) (w : Spins d) : ℝ :=
  centeredDrawOverlap d.D q (w (mark i false), w (mark i true))

private def currentResidual (d : Row) (z : LongList) {M : Finset N} (a : Native d × Read d M) : ℝ :=
  clipWeight d z (readAssignment a.2) *
    (pairValue d z.1 1 (readAssignment a.2) - anchorPredictor d.D d.ht.1 z.1 a.1)

private theorem currentResidual_meas (d : Row) (z : LongList) (M : Finset N) :
    Measurable (currentResidual d z (M := M)) := by
  let G := fun a : Read d M => clipWeight d z (readAssignment a)
  let X := fun a : Read d M => pairValue d z.1 1 (readAssignment a)
  exact (measurable_of_finite G |>.comp measurable_snd).mul
    ((measurable_of_finite X |>.comp measurable_snd).sub
      ((anchorPredictor_measurable d.D d.ht.1 z.1).comp measurable_fst))

private theorem currentResidual_read (d : Row) (z : LongList) (F : Focus)
    (ω : AOutcome d F) :
    currentResidual d z (aRead d F observed ω) = currentResidual d z (aRead d F retained ω) := by
  unfold currentResidual clipWeight pairValue
  rw [read_mem _ (side_observed false), read_mem _ (side_observed true),
    read_mem _ (side_retained false), read_mem _ (side_retained true),
    read_mem _ (pair_observed 1 (Or.inr rfl) false), read_mem _ (pair_observed 1 (Or.inr rfl) true),
    read_mem _ (pair_retained false), read_mem _ (pair_retained true)]
  rfl

private def forkPayoff (d : Row) (z : LongList) (y : Level) (v : State d × Read d observed) : ℝ :=
  clipWeight d z (readAssignment v.2) *
    (pairValue d z.1 1 (readAssignment v.2) - nativeForkPredictor d.D d.ht.1 z.1 v.1) *
    pairValue d y 0 (readAssignment v.2)

private theorem forkPayoff_meas (d : Row) (z : LongList) (y : Level) :
    Measurable (forkPayoff d z y) := by
  let G := fun a : Read d observed => clipWeight d z (readAssignment a)
  let X := fun a : Read d observed => pairValue d z.1 1 (readAssignment a)
  let Y := fun a : Read d observed => pairValue d y 0 (readAssignment a)
  exact ((measurable_of_finite G |>.comp measurable_snd).mul
    ((measurable_of_finite X |>.comp measurable_snd).sub
      ((nativePairRead_measurable d.D d.ht.1 z.1 (centeredDrawOverlap d.D z.1)).comp
        measurable_fst))).mul (measurable_of_finite Y |>.comp measurable_snd)

private theorem payoff_original (d : Row) (z : LongList) (y : Level) (r : Rte) (T : ChartTree)
    (ho : T.forward 0) (hn : T.labels.Nodup) (hM : ∀ x ∈ observed, x ∈ T.labels)
    (h₀ : ¬ T.shareLeaf (mark 0 false) (mark 0 true))
    (h₁ : ¬ T.shareLeaf (mark 1 false) (mark 1 true))
    (hy : T.sharedLevel (mark 0 false) (mark 0 true) = y)
    (hp : T.sharedLevel (mark 1 false) (mark 1 true) = z.1)
    {F : Focus} (hF : T.focus (currentName false) = some F) :
    payoff d true r z T .currentError =
      ∫ ω, currentResidual d z (aRead d F observed ω) * pairValue d y 0 (aSpins d F ω) ∂ALaw d F := by
  obtain ⟨he,ha⟩ := T.focus_facts _ F hF
  have hO : (F.stem.plug (.leaf F.terminal)).forward 0 := he ▸ ho
  have hS := ((F.stem.clockOrdered_plug 0 (.leaf F.terminal)).mp hO).1
  let R : Finset O := {(some 0,false), (some 0,true)}
  let G := (args d.D d.H z).2
  have hG (f g : O → Configuration d.D.N) (h : ∀ x ∈ R, f x = g x) : G f = G g := by
    simp only [G, args]
    rw [h (some 0,false) (by simp [R]), h (some 0,true) (by simp [R])]
  have hRM (x : O) (hx : x ∈ R) : Sum.inl x ∈ kept := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [kept]
  have hM' (x : N) (hx : x ∈ kept) : x ∈ (F.stem.plug (.leaf F.terminal)).labels := by
    rw [← he]
    apply hM
    simp only [kept, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact side_observed false
    · exact side_observed true
    · exact pair_observed 0 (Or.inl rfl) false
    · exact pair_observed 0 (Or.inl rfl) true
  have H := anchored_original_projection_error d.D d.ht.1 G z.1 left 0 1 (by decide)
    kept F.stem F.terminal ha hS hO (he ▸ hn) R hG hRM hM'
    (fun b => by cases b <;> simp [kept])
  have hR : Rearranged.restore id 0 T = T := by
    rw [Rearranged.restore_ordered _ _ _ ho]
    exact T.retime_eq_of_fixed id (fun _ _ => rfl)
  change productMoment d.D d.ht.1 G {0,1} (Rearranged.restore id 0 T) -
    mixedProjectedMoment d.D d.ht.1 G z.1 left 0 kept T = _
  rw [hR]
  have H' : _ = _ := H
  rw [← he] at H'
  rw [H']
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (clipWeight d z (aSpins d F ω) * markedFluctuation d.D 0 T (aSpins d F ω)) *
    (markedFluctuation d.D 1 T (aSpins d F ω) - anchorPredictor d.D d.ht.1 z.1 ω.1.1) = _
  rw [markedFluctuation, ite_eq_right h₀, hy, markedFluctuation, ite_eq_right h₁, hp]
  change clipWeight d z (aSpins d F ω) * pairValue d y 0 (aSpins d F ω) *
    (pairValue d z.1 1 (aSpins d F ω) - anchorPredictor d.D d.ht.1 z.1 ω.1.1) = _
  unfold currentResidual clipWeight pairValue
  rw [read_mem _ (side_observed false), read_mem _ (side_observed true),
    read_mem _ (pair_observed 1 (Or.inr rfl) false), read_mem _ (pair_observed 1 (Or.inr rfl) true)]
  dsimp only [aRead]
  ring

private theorem payoff_fork (d : Row) (z : LongList) (y : Level) (r : Rte)
    (S : ChartSpine) (P : ChartForest) (ho : (S.plug (.fork z.1 P)).forward 0)
    (hn : (S.plug (.fork z.1 P)).labels.Nodup)
    (hM : ∀ x ∈ observed, x ∈ (S.plug (.fork z.1 P)).labels)
    (ha : currentName false ∈ forestLabels P)
    (h₀ : ¬ (S.plug (.fork z.1 P)).shareLeaf (mark 0 false) (mark 0 true))
    (h₁ : ¬ (S.plug (.fork z.1 P)).shareLeaf (mark 1 false) (mark 1 true))
    (hy : (S.plug (.fork z.1 P)).sharedLevel (mark 0 false) (mark 0 true) = y)
    (hp : (S.plug (.fork z.1 P)).sharedLevel (mark 1 false) (mark 1 true) = z.1) :
    payoff d true r z (S.plug (.fork z.1 P)) .currentError =
      ∫ ω, forkPayoff d z y (fRead d S z.1 P observed ω) ∂FLaw d S z.1 P := by
  obtain ⟨F,hF,_,_,_⟩ := (S.plug (.fork z.1 P)).focus_of_nodup (currentName false) hn (S.mem_plug _ ha)
  rw [payoff_original d z y r _ ho hn hM h₀ h₁ hy hp hF]
  have E := fork_prefix_law d S z.1 P ha hF ho hn observed hM
  let f := fun ω : AOutcome d F => (nativeAt d z.1 (aRead d F observed ω).1, (aRead d F observed ω).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted d z.1).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F observed).fst).prodMk (aRead_meas d F observed).snd
  calc
    _ = ∫ ω, forkPayoff d z y (f ω) ∂ALaw d F := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      unfold forkPayoff pairValue
      rw [read_mem _ (pair_observed 0 (Or.inl rfl) false), read_mem _ (pair_observed 0 (Or.inl rfl) true)]
      rfl
    _ = _ := integral_of_same_map hm (fRead_meas d S z.1 P observed) E _ (forkPayoff_meas d z y)

private theorem fork_to_anchor (d : Row) (z : LongList) (y : Level)
    (S : ChartSpine) (P : ChartForest) {a : N} (ha : a ∈ forestLabels P) {F : Focus}
    (hF : (S.plug (.fork z.1 P)).focus a = some F)
    (ho : (S.plug (.fork z.1 P)).forward 0) (hn : (S.plug (.fork z.1 P)).labels.Nodup)
    (hM : ∀ x ∈ observed, x ∈ (S.plug (.fork z.1 P)).labels) :
    (∫ ω, forkPayoff d z y (fRead d S z.1 P observed ω) ∂FLaw d S z.1 P) =
      ∫ ω, currentResidual d z (aRead d F retained ω) * pairValue d y 0 (aSpins d F ω)
        ∂ALaw d F := by
  have E := fork_prefix_law d S z.1 P ha hF ho hn observed hM
  let f := fun ω : AOutcome d F => (nativeAt d z.1 (aRead d F observed ω).1, (aRead d F observed ω).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted d z.1).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F observed).fst).prodMk (aRead_meas d F observed).snd
  rw [← integral_of_same_map hm (fRead_meas d S z.1 P observed) E _ (forkPayoff_meas d z y)]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  rw [← currentResidual_read d z F ω]
  unfold forkPayoff pairValue
  rw [read_mem _ (pair_observed 0 (Or.inl rfl) false), read_mem _ (pair_observed 0 (Or.inl rfl) true)]
  rfl

private theorem forkPayoff_exterior (d : Row) (z : LongList) (y : Level)
    (S : ChartSpine) (P : ChartForest)
    (ho : (S.plug (.fork z.1 P)).forward 0) (hn : (S.plug (.fork z.1 P)).labels.Nodup)
    (hM : ∀ x ∈ observed, x ∈ (S.plug (.fork z.1 P)).labels)
    (hx : ∀ b, mark 1 b ∈ forestLabels P) (hs : separatedAtFork (mark 1 false) (mark 1 true) P)
    (he : ∀ b, sideName b ∉ forestLabels P ∧ mark 0 b ∉ forestLabels P) :
    (∫ ω, forkPayoff d z y (fRead d S z.1 P observed ω) ∂FLaw d S z.1 P) = 0 := by
  let F (w : Heat.Spine.SideOutcome d.D.N S) : ℝ :=
    clipWeight d z (fun x => forestReadName (Configuration d.D.N) S.sideShape x w) *
      pairValue d y 0 (fun x => forestReadName (Configuration d.D.N) S.sideShape x w)
  let R := forkResidual d.D d.ht.1 z.1 P (mark 1 false) (mark 1 true)
  have hread (ω : FOutcome d S P) :
      forkPayoff d z y (fRead d S z.1 P observed ω) = F ω.2.1 * R (ω.1,ω.2.2) := by
    simp only [forkPayoff, clipWeight, pairValue, F, R, forkResidual, forkPairTest, centeredDrawOverlap]
    rw [read_mem _ (side_observed false), read_mem _ (side_observed true),
      read_mem _ (pair_observed 0 (Or.inl rfl) false), read_mem _ (pair_observed 0 (Or.inl rfl) true),
      read_mem _ (pair_observed 1 (Or.inr rfl) false), read_mem _ (pair_observed 1 (Or.inr rfl) true)]
    dsimp only [fRead]
    rw [fSpins_active d S z.1 P hn _ (hx false), fSpins_active d S z.1 P hn _ (hx true),
      fSpins_exterior d S z.1 P hn (hM _ (side_observed false)) (he false).1,
      fSpins_exterior d S z.1 P hn (hM _ (side_observed true)) (he true).1,
      fSpins_exterior d S z.1 P hn (hM _ (pair_observed 0 (Or.inl rfl) false)) (he false).2,
      fSpins_exterior d S z.1 P hn (hM _ (pair_observed 0 (Or.inl rfl) true)) (he true).2]
    change _ * (_ - nativeForkPredictor d.D d.ht.1 z.1 (nativeAt d z.1 ω.1)) * _ =
      _ * _ * (_ - nativeForkPredictor d.D d.ht.1 z.1 (nativeAt d z.1 ω.1))
    ring
  simp_rw [hread]
  rw [S.forkLaw_conditional _ _ _ _ _ F R (forkResidual_measurable ..) (fun ω => forkResidual_bound d.D d.ht.1 z.1 P (mark 1 false) (mark 1 true) ω)]
  trans ∫ _ : Native d, (0 : ℝ) ∂anisotropicMeasureSampleLaw (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
  · apply integral_congr_ae (.of_forall fun ω => ?_)
    let P' := (forestShapeOf P).1
    let _ := forestOutcomeSingleton (S := Configuration d.D.N) P'
    let _ := forestKernel_markov (trialCompleted d.D d.ht.1) d.D.profile.val z.1 P' (forestShapeOf P).2
    have hc (b : Bool) : (forestShapeLabels P').count (mark 1 b) = 1 := by
      rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
      apply Multiset.count_eq_one_of_mem _ (hx b)
      rw [Heat.Spine.plug_labels] at hn
      exact (Multiset.nodup_add.mp hn).2.1
    have hs' : separatesPair (mark 1 false) (mark 1 true) P' :=
      (separatesPair_iff_realize _ _ _ _).2 (by rwa [realize_forestShapeOf])
    have hf : forestClockOrdered z.1 P' (forestShapeOf P).2 :=
      ((S.clockOrdered_plug 0 (.fork z.1 P)).mp ho).2.2.2
    have hi := forkPairTest_integral d.D d.ht.1 z.1 P' (forestShapeOf P).2 hf
      _ _ hs' (hc false) (hc true)
      (anisotropicNativeObservation (trialCompleted d.D d.ht.1) d.D.profile.val z.1 ω)
    dsimp only [R, forkResidual]
    rw [integral_sub Integrable.of_finite (integrable_const _), hi, integral_const, probReal_univ, one_smul]
    change _ * (nativeForkPredictor d.D d.ht.1 z.1 (nativeAt d z.1 ω) -
      nativeForkPredictor d.D d.ht.1 z.1 (nativeAt d z.1 ω)) = 0
    rw [sub_self, mul_zero]
  · exact integral_zero _ _

private theorem residual_square (d : Row) (q : Level) (S : ChartSpine) (P : ChartForest)
    {a : N} (ha : a ∈ forestLabels P) {F : Focus} (hF : (S.plug (.fork q P)).focus a = some F)
    (ho : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (hM : ∀ x ∈ observed, x ∈ (S.plug (.fork q P)).labels)
    (i : ℕ) (hi : i = 0 ∨ i = 1) (hx : ∀ b, mark i b ∈ forestLabels P)
    (hs : separatedAtFork (mark i false) (mark i true) P) :
    (∫ ω, (pairValue d q i (aSpins d F ω) - anchorPredictor d.D d.ht.1 q ω.1.1) ^ 2
      ∂ALaw d F) = physicalThermalSquare d.D q := by
  let f := fun ω : AOutcome d F => (nativeAt d q (aRead d F observed ω).1, (aRead d F observed ω).2)
  have hm : Measurable f := by
    have h := (nativeAt_adapted d q).mono ((anisotropicBrownianFiltration d.D.N).le _) le_rfl
    exact (h.comp (aRead_meas d F observed).fst).prodMk (aRead_meas d F observed).snd
  let g (v : State d × Read d observed) :=
    (pairValue d q i (readAssignment v.2) - nativeForkPredictor d.D d.ht.1 q v.1) ^ 2
  have hg : Measurable g :=
    (((measurable_of_finite (fun a : Read d observed => pairValue d q i (readAssignment a))).comp
      measurable_snd).sub ((nativePairRead_measurable d.D d.ht.1 q (centeredDrawOverlap d.D q)).comp
        measurable_fst)).pow_const 2
  have hc (b : Bool) : (forestShapeLabels (forestShapeOf P).1).count (mark i b) = 1 := by
    rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]
    apply Multiset.count_eq_one_of_mem _ (hx b)
    rw [Heat.Spine.plug_labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  let _ := S.trialSideKernel_markov d.D
  calc
    _ = ∫ ω, g (f ω) ∂ALaw d F := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      unfold g pairValue
      rw [read_mem _ (pair_observed i hi false), read_mem _ (pair_observed i hi true)]
      rfl
    _ = ∫ ω, g (fRead d S q P observed ω) ∂FLaw d S q P :=
      integral_of_same_map hm (fRead_meas d S q P observed)
        (fork_prefix_law d S q P ha hF ho hn observed hM) g hg
    _ = ∫ ω, (forkResidual d.D d.ht.1 q P (mark i false) (mark i true) (ω.1,ω.2.2)) ^ 2
          ∂FLaw d S q P := by
      apply integral_congr_ae (.of_forall fun ω => ?_)
      unfold g pairValue
      rw [read_mem _ (pair_observed i hi false), read_mem _ (pair_observed i hi true)]
      dsimp only [fRead]
      rw [fSpins_active d S q P hn _ (hx false), fSpins_active d S q P hn _ (hx true)]
      rfl
    _ = _ := by
      obtain ⟨_,hS,_,hP⟩ := (S.clockOrdered_plug 0 (.fork q P)).mp ho
      rw [← Energy.drawThermal_integral_eq]
      have hmass (ω : Path.Point d.D) : ((S.trialSideKernel d.D) ω).real univ = 1 := by
        let _ := (S.trialSideKernel_markov d.D).isProbabilityMeasure ω
        exact probReal_univ
      simpa only [integral_const, hmass, one_smul, one_mul] using
        S.forkResidual_square_path d.D d.ht.1 hS q P hP _ _ hs (hc false) (hc true) (fun _ => 1)

private theorem carrier_through_current {T : ChartTree} {p v : Level} (K : Fork T p) (Y : Fork T v)
    (hn : T.labels.Nodup) {σ : Times} (hTop : σ 1 = 1) (ho : StrictAt (σ 0) (T.retimeClocks σ))
    {a : N} (ha : a ∈ forestLabels Y.forest)
    (hPrefer : mark 1 false ∈ forestLabels Y.forest → a = mark 1 false)
    (hp : mark 1 false ∈ forestLabels K.forest)
    (hx : ∃ b, mark 0 b ∈ forestLabels K.forest)
    (hy : ∀ b, mark 0 b ∈ forestLabels Y.forest) : a ∈ forestLabels K.forest := by
  by_cases hm : mark 1 false ∈ forestLabels Y.forest
  · rw [hPrefer hm]
    exact hp
  obtain ⟨b,hb⟩ := hx
  have ho' := Sites.forward 0 _ (Deletion.from_strict ho.2)
  have hM := K.stem.mem_plug (.fork p K.forest) hp
  have hL := fork_inside_ge K hn hTop ho' hb hp
  have hU := fork_cross_lt Y hn hTop ho (hy b) hm (K.tree_eq.symm ▸ hM)
  have hlt := hL.trans_lt hU
  by_contra hNo
  have hA := Y.stem.mem_plug (.fork v Y.forest) ha
  have h₁ := fork_inside_ge Y hn hTop ho' (hy b) ha
  have h₂ := fork_cross_lt K hn hTop ho hb hNo (Y.tree_eq.symm ▸ hA)
  exact (hlt.trans_le h₁).not_gt h₂

private theorem tau_nonneg (d : Row) (q : Level) : 0 ≤ tau d q := Real.sqrt_nonneg _

private theorem tau_sq (d : Row) (q : Level) : (tau d q)^2 = physicalThermalSquare d.D q :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem loss_bound (d : Row) (hd : SKSharp.Long.Spine.Data d) (z : LongList) :
    2 * d.H * tau d z.1 ≤ loss d true z := by
  have hh := hd.pos.1.le
  have hb := hh.trans hd.pos.2.1
  have h1 := mul_nonneg hb (tau_nonneg d z.2)
  have h2 := mul_nonneg hh (tau_nonneg d z.1)
  have h3 := mul_nonneg hh (Real.sqrt_nonneg (UpperFlank.actualConeAt d.D d.B z))
  simp only [loss, ite_true]
  rw [mul_add]
  linarith

private theorem zero_track (d : Row) {e : ℝ} (he : 0 ≤ e) {c f : Level → ℝ}
    (hf : ∀ y, f y = 0) : Track d e c f := by
  refine ⟨Sample d.D, inferInstance, physicalLaw d.D, id, fun _ => 0,
    vectorMeasureSpinPathLaw_probability _ _ _ _ _, MeasurePreserving.id _, measurable_const,
    ?_, ?_, ?_⟩
  · simp
  · simpa using (sq_nonneg e)
  · exact .of_forall fun y => by
      simp [hf y, mul_nonneg (mul_nonneg (abs_nonneg (c y)) he) (tau_nonneg d y)]

private theorem center_meas (d : Row) (y : Level) : Measurable (centeredSelf d.D y) :=
  (measurable_vectorSelfOverlap d.D.profile.val d.D.β (oldTime d.D) (oldTimeBound d.D) y).sub_const _

private theorem center_bound (d : Row) (y : Level) (ω : Sample d.D) : ‖centeredSelf d.D y ω‖ ≤ 2 := by
  have h1 := vectorSelfOverlap_bounds d.D.positiveSize d.D.profile.val d.D.β (oldTime d.D)
    (oldTimeBound d.D) y ω
  have h2 := vectorMeanOverlap_nonneg_le_one (n := d.D.N) d.D.profile.val d.D.β
    (oldTime d.D) d.D.s (oldTimeBound d.D) y
  change ‖selfOverlap d.D y ω - expectedSelfOverlap d.D y‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (show 0 ≤ selfOverlap d.D y ω from h1.1),
      abs_of_nonneg (show 0 ≤ expectedSelfOverlap d.D y from h2.1)]
    exact (add_le_add h1.2 h2.2).trans_eq (by norm_num))

private theorem bounded_lp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ ω, ‖f ω‖ ≤ B) : MemLp f ⊤ μ :=
  MemLp.of_bound hm.aestronglyMeasurable B (.of_forall hb)

private theorem residual_bound (d : Row) (q : Level) (i : ℕ) (F : Focus) (ω : AOutcome d F) :
    ‖pairValue d q i (aSpins d F ω) - anchorPredictor d.D d.ht.1 q ω.1.1‖ ≤ 4 :=
  (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound ..) (anchorPredictor_bound ..)).trans_eq
    (by norm_num))

private theorem current_lp (d : Row) (z : LongList) (hH : 0 ≤ d.H) (F : Focus) :
    MemLp (fun ω => currentResidual d z (aRead d F retained ω)) ⊤ (ALaw d F) := by
  let _ := anchoredLaw_probability d.D d.ht.1 F.stem
  apply bounded_lp ((currentResidual_meas d z retained).comp (aRead_meas d F retained))
    (B := (2 * d.H) * 4)
  intro ω
  change ‖currentResidual d z (aRead d F retained ω)‖ ≤ (2 * d.H) * 4
  rw [currentResidual, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · rw [Real.norm_eq_abs]
    exact UpperFlank.centeredPairClipAt_bound d.D hH _ _ _
  · unfold pairValue
    rw [read_mem _ (pair_retained false), read_mem _ (pair_retained true)]
    exact residual_bound d z.1 1 F ω

private theorem current_sq_bound (d : Row) (z : LongList) (hd : SKSharp.Long.Spine.Data d)
    (F : Focus)
    (hSq : (∫ ω, (pairValue d z.1 1 (aSpins d F ω) -
        anchorPredictor d.D d.ht.1 z.1 ω.1.1)^2 ∂ALaw d F) = physicalThermalSquare d.D z.1) :
    (∫ ω, (currentResidual d z (aRead d F retained ω))^2 ∂ALaw d F) ≤ (loss d true z)^2 := by
  let _ := anchoredLaw_probability d.D d.ht.1 F.stem
  let R (ω : AOutcome d F) :=
    pairValue d z.1 1 (aSpins d F ω) - anchorPredictor d.D d.ht.1 z.1 ω.1.1
  have hm : Measurable R := (anchoredSpins_function_measurable d.D F.stem F.terminal
    (pairValue d z.1 1)).sub ((anchorPredictor_measurable d.D d.ht.1 z.1).comp measurable_fst.fst)
  have hi := ((Power.boundedPow (bounded_lp (μ := ALaw d F) hm (residual_bound d z.1 1 F)) 2).integrable
    le_top).const_mul ((2*d.H)^2)
  calc
    _ ≤ ∫ ω, (2*d.H)^2 * (R ω)^2 ∂ALaw d F := by
      apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
      apply Filter.Eventually.of_forall
      intro ω
      change (currentResidual d z (aRead d F retained ω)) ^ 2 ≤ (2*d.H)^2 * (R ω)^2
      have he : pairValue d z.1 1 (readAssignment (aRead d F retained ω).2) -
          anchorPredictor d.D d.ht.1 z.1 (aRead d F retained ω).1 = R ω := by
        unfold R pairValue
        rw [read_mem _ (pair_retained false), read_mem _ (pair_retained true)]
        rfl
      rw [currentResidual, he, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (UpperFlank.centeredPairClipAt_bound d.D hd.pos.1.le _ _ _) _
    _ = (2*d.H)^2 * (tau d z.1)^2 := by rw [integral_const_mul, tau_sq, hSq]
    _ ≤ (loss d true z)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.pos.1.le) (tau_nonneg d _)) (loss_bound d hd z) 2

private theorem current_prefix_error (d : Row) (z : LongList) (hd : SKSharp.Long.Spine.Data d)
    (F : Focus) (y : Level)
    (hU : (∫ ω, (currentResidual d z (aRead d F retained ω))^2 ∂ALaw d F) ≤ (loss d true z)^2)
    (hSq : (∫ ω, (pairValue d y 0 (aSpins d F ω) -
        anchorPredictor d.D d.ht.1 y ω.1.1)^2 ∂ALaw d F) = physicalThermalSquare d.D y) :
    |(∫ ω, currentResidual d z (aRead d F retained ω) * pairValue d y 0 (aSpins d F ω) ∂ALaw d F) -
      (∫ ω, currentResidual d z (aRead d F retained ω) * anchorPredictor d.D d.ht.1 y ω.1.1 ∂ALaw d F)| ≤
      loss d true z * tau d y := by
  let _ := anchoredLaw_probability d.D d.ht.1 F.stem
  let U := fun ω => currentResidual d z (aRead d F retained ω)
  let X := fun ω : AOutcome d F => pairValue d y 0 (aSpins d F ω)
  let B := fun ω : AOutcome d F => anchorPredictor d.D d.ht.1 y ω.1.1
  have hu : MemLp U ⊤ (ALaw d F) := current_lp d z hd.pos.1.le F
  have hx : MemLp X ⊤ (ALaw d F) :=
    bounded_lp (anchoredSpins_function_measurable d.D F.stem F.terminal (pairValue d y 0))
      (fun _ => centeredDrawOverlap_bound ..)
  have hb : MemLp B ⊤ (ALaw d F) :=
    bounded_lp ((anchorPredictor_measurable d.D d.ht.1 y).comp measurable_fst.fst)
      (fun _ => anchorPredictor_bound ..)
  change |(∫ ω, U ω * X ω ∂ALaw d F) - (∫ ω, U ω * B ω ∂ALaw d F)| ≤ _
  rw [← integral_sub (hu.fun_mul hx |>.integrable le_top) (hu.fun_mul hb |>.integrable le_top)]
  simp_rw [← mul_sub]
  have h := Energy.weighted_real_mul_abs_le (H := fun _ : AOutcome d F => 1)
    (memLp_const _) (.of_forall fun _ => zero_le_one) hu (hx.sub hb)
  simp only [one_mul] at h
  change |∫ ω, U ω * (X ω - B ω) ∂ALaw d F| ≤ _
  change |∫ ω, U ω * (X ω - B ω) ∂ALaw d F| ≤
    Real.sqrt (∫ ω, (U ω)^2 ∂ALaw d F) * Real.sqrt (∫ ω, (X ω - B ω)^2 ∂ALaw d F) at h
  rw [show (∫ ω, (X ω - B ω)^2 ∂ALaw d F) = physicalThermalSquare d.D y from hSq] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hU) (tau_nonneg d y) |>.trans_eq ?_)
  rw [Real.sqrt_sq ((mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.pos.1.le) (tau_nonneg d z.1)).trans (loss_bound d hd z))]

private theorem assign_split (d : Row) (h : ℝ) {r : Rte} (hr : r ∈ routes 0 insertions baseTree)
    (hs : split r ∈ r.freeSlots) (u : Slots r) (z : LongList) (y : Level) :
    assign d true h r u z y (split r) = y := by
  have hne := free_not_old hr hs
  simp [assign, hne.1, hne.2.1]

private theorem integrand_current (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) :
    integrand d b h r u .currentError z y =
      SKSharp.Long.Spine.weight d b h r u z y *
        payoff d b r z (r.tree.retimeClocks (assign d b h r u z y)) .currentError := rfl

set_option maxHeartbeats 600000 in

private theorem mixed_track (d : Row) (hd : SKSharp.Long.Spine.Data d) (h : ℝ)
    (r : Rte) (hr : r ∈ routes 0 insertions baseTree) (hl : live r) (hf : ¬ old r)
    (z : LongList) (hz : z.2 ≤ z.1) (u : Slots r) :
    Track d (loss d true z) (SKSharp.Long.Spine.weight d true h r u z)
      (integrand d true h r u .currentError z) := by
  let c := SKSharp.Long.Spine.weight d true h r u z
  have hE : 0 ≤ loss d true z :=
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd.pos.1.le) (tau_nonneg d z.1)).trans (loss_bound d hd z)
  by_cases hw₀ : ∃ y, c y ≠ 0
  swap
  · push Not at hw₀
    apply zero_track d hE
    intro y
    rw [integrand_current]
    change c y * _ = 0
    rw [hw₀ y, zero_mul]
  obtain ⟨y₀, hw₀⟩ := hw₀
  have hs := split_free hr hl hf
  have hn := chart_nodup hr
  have hLive := live_splits hl
  obtain ⟨σ,hTop,hσ,hInj⟩ := chart_surrogate hr
  let φ := assign d true h r u z
  let T (y : Level) := r.tree.retimeClocks (φ y)
  obtain ⟨K⟩ := has_fork (chart_clocks hr) ((route_has_slot hr (stamp 1)).mpr
    (Or.inr (by simp [initial_nodes])))
  obtain ⟨Y⟩ := has_fork (chart_clocks hr) ((route_has_slot hr (split r)).mpr (Or.inl hs))
  have hp := fork_pair K (stamp_lt_one 1) hn (named_marks hr false).2.2.2
    (named_marks hr true).2.2.2 hLive.2.2.2
  have hy := fork_pair Y (by
    rcases free_insertion hr hs with h | h | h | h
    all_goals rw [h]; exact stamp_lt_one _) hn (named_marks hr false).2.2.1 (named_marks hr true).2.2.1 rfl
  have hRet (b : Bool) : mark 1 b ∈ forestLabels K.forest := by
    cases b
    · exact hp.1
    · exact hp.2.1
  have hOff (b : Bool) : mark 0 b ∈ forestLabels Y.forest := by
    cases b
    · exact hy.1
    · exact hy.2.1
  let S (y : Level) := K.stem.retimeClocks (φ y)
  let P (y : Level) := K.forest.retimeClocks (φ y)
  let S' (y : Level) := Y.stem.retimeClocks (φ y)
  let P' (y : Level) := Y.forest.retimeClocks (φ y)
  have hpT (y : Level) : T y = (S y).plug (.fork z.1 (P y)) := by
    have ha : φ y (stamp 1) = z.1 := (assign_base d h r u z y).2
    exact (fork_retime K (φ y)).trans (congrArg (fun p => (S y).plug (.fork p (P y))) ha)
  have hyT (y : Level) : T y = (S' y).plug (.fork y (P' y)) := by
    have ha : φ y (split r) = y := assign_split d h hr hs u z y
    exact (fork_retime Y (φ y)).trans (congrArg (fun p => (S' y).plug (.fork p (P' y))) ha)
  have hN (y : Level) : (T y).labels.Nodup := by simpa only [T, CompactTree.retime_labels] using hn
  have hM (y : Level) (x : N) (hx : x ∈ observed) : x ∈ (T y).labels := by
    simpa only [T, CompactTree.retime_labels] using original_observations hr hx
  have hFor (y : Level) (hw : c y ≠ 0) : (T y).forward 0 := chart_forward d h hr hs u z hz y hw
  have hPay (y : Level) (hw : c y ≠ 0) :
      payoff d true r z (T y) .currentError =
        ∫ ω, forkPayoff d z y (fRead d (S y) z.1 (P y) observed ω) ∂FLaw d (S y) z.1 (P y) := by
    rw [hpT y]
    refine payoff_fork d z y r _ _ (hpT y ▸ hFor y hw) (hpT y ▸ hN y) (hpT y ▸ hM y)
      (by simpa only [P, CompactForest.retime_labels] using (oldLabels_stay hr K false).1) ?_ ?_ ?_ ?_
    · rw [← hpT y, CompactTree.retime_shareLeaf]
      exact hLive.1
    · rw [← hpT y, CompactTree.retime_shareLeaf]
      exact hLive.2.2.1
    · rw [← hpT y, CompactTree.retime_sharedLevel _ (assign_endpoints d h hr hs u z y).2]
      exact assign_split d h hr hs u z y
    · rw [← hpT y, CompactTree.retime_sharedLevel _ (assign_endpoints d h hr hs u z y).2, hLive.2.2.2]
      exact (assign_base d h r u z y).2
  by_cases hAny : ∃ b, mark 0 b ∈ forestLabels K.forest
  swap
  · apply zero_track d hE
    intro y
    rw [integrand_current]
    change c y * _ = 0
    by_cases hwy : c y = 0
    · rw [hwy, zero_mul]
    rw [hPay y hwy, forkPayoff_exterior d z y (S y) (P y) (hpT y ▸ hFor y hwy)
      (hpT y ▸ hN y) (hpT y ▸ hM y) (fun b => by simpa only [P, CompactForest.retime_labels] using hRet b)
      (separated_retime _ _ hp.2.2), mul_zero]
    intro b
    simpa only [P, CompactForest.retime_labels] using
      And.intro (oldLabels_stay hr K b).2 (fun h => hAny ⟨b,h⟩)
  obtain ⟨a,J,ha,hPref,hJ,hTrim⟩ := trim_at_fork Y hn
    (fun _ hx _ hy' hd' => retained_pair_avoids hr hs hl hTop hσ.2 hInj K hRet hx hy' hd') (hOff false)
  have haP := carrier_through_current K Y hn hTop hσ ha hPref hp.1 hAny hOff
  have haT : a ∈ r.tree.labels := Y.tree_eq.symm ▸ Y.stem.mem_plug (.fork (split r) Y.forest) ha
  have hJT := CompactTree.trim_preserves _ hn hTrim
  have haJ : a ∈ J.labels := hJT.2 a haT (Or.inr rfl)
  let J₀ := J.retimeClocks (φ 0)
  obtain ⟨E,hEf,_,_,_⟩ := J₀.focus_of_nodup a
    (by simpa only [J₀, CompactTree.retime_labels] using hJT.1)
    (by simpa only [J₀, CompactTree.retime_labels] using haJ)
  have hMove (y : Level) : φ y = Function.update (φ 0) (split r) y := assign_change d h hr hs u z 0 y
  have hTransfer (y : Level) (hwy : c y ≠ 0) (F : Focus) (hF : (T y).focus a = some F) :
      (ALaw d F).map (aRead d F retained) = (ALaw d E).map (aRead d E retained) := by
    have ht := hFor y hwy
    change (r.tree.retimeClocks (φ y)).forward 0 at ht
    rw [hMove y] at ht
    change (r.tree.retimeClocks (φ y)).focus a = some F at hF
    rw [hMove y] at hF
    have hs' (x : N) (hx : x ∈ retained) : x ∈ r.tree.labels :=
      original_observations hr (Finset.mem_union_left _ hx)
    exact trim_read_law d r.tree J (φ 0) (split r) y _
      haT (Or.inr rfl) hn hTrim hJ ht hF hEf hJT.1 retained
      (fun _ hx => Or.inl hx) hs' (fun x hx => hJT.2 x (hs' x hx) (Or.inl hx))
  let U (ω : AOutcome d E) := currentResidual d z (aRead d E retained ω)
  let path (ω : AOutcome d E) : Sample d.D := standardSKMarkedCompression ω.1
  let _ := anchoredLaw_probability d.D d.ht.1 E.stem
  have hU := current_lp d z hd.pos.1.le E
  have hUSq : (∫ ω, (U ω)^2 ∂ALaw d E) ≤ (loss d true z)^2 := by
    obtain ⟨F,hF,_,_,_⟩ := (T y₀).focus_of_nodup a (hN y₀)
      (by simpa only [T, CompactTree.retime_labels] using haT)
    have hf' := hF
    rw [hpT y₀] at hf'
    have hS := residual_square d z.1 (S y₀) (P y₀)
      (by simpa only [P, CompactForest.retime_labels] using haP) hf'
      (hpT y₀ ▸ hFor y₀ hw₀) (hpT y₀ ▸ hN y₀) (hpT y₀ ▸ hM y₀) 1 (Or.inr rfl)
      (fun b => by simpa only [P, CompactForest.retime_labels] using hRet b)
      (separated_retime _ _ hp.2.2)
    rw [← integral_of_same_map (aRead_meas d F retained) (aRead_meas d E retained)
      (hTransfer y₀ hw₀ F hF) _ ((currentResidual_meas d z retained).pow_const 2)]
    exact current_sq_bound d z hd F hS
  have hpath : MeasurePreserving path (ALaw d E) (physicalLaw d.D) :=
    anchoredLaw_path_preserving d.D d.ht.1 E.stem
  refine ⟨AOutcome d E, inferInstance, ALaw d E, path, U, inferInstance, hpath,
    (currentResidual_meas d z retained).comp (aRead_meas d E retained),
    (Power.boundedPow hU 2).integrable le_top, hUSq, ?_⟩
  apply Filter.Eventually.of_forall
  intro y
  refine ⟨(hU.fun_mul (bounded_lp ((center_meas d y).comp hpath.measurable)
    (fun ω => center_bound d y (path ω)))).integrable le_top, ?_⟩
  rw [integrand_current]
  change |c y * payoff d true r z (T y) .currentError -
    c y * (∫ ω, U ω * centeredSelf d.D y (path ω) ∂ALaw d E)| ≤ |c y| * loss d true z * tau d y
  by_cases hwy : c y = 0
  · simp [hwy]
  obtain ⟨F,hF,_,_,_⟩ := (T y).focus_of_nodup a (hN y)
    (by simpa only [T, CompactTree.retime_labels] using haT)
  have hSame := hTransfer y hwy F hF
  have hF₁ := hF
  rw [hpT y] at hF₁
  have hF₀ := hF
  rw [hyT y] at hF₀
  have hA := fork_to_anchor d z y (S y) (P y)
    (by simpa only [P, CompactForest.retime_labels] using haP) hF₁
    (hpT y ▸ hFor y hwy) (hpT y ▸ hN y) (hpT y ▸ hM y)
  have hS := residual_square d y (S' y) (P' y)
    (by simpa only [P', CompactForest.retime_labels] using ha) hF₀
    (hyT y ▸ hFor y hwy) (hyT y ▸ hN y) (hyT y ▸ hM y) 0 (Or.inl rfl)
    (fun b => by simpa only [P', CompactForest.retime_labels] using hOff b)
    (separated_retime _ _ hy.2.2)
  have hSq : (∫ ω, (currentResidual d z (aRead d F retained ω))^2 ∂ALaw d F) ≤ (loss d true z)^2 :=
    (integral_of_same_map (aRead_meas d F retained) (aRead_meas d E retained)
      hSame _ ((currentResidual_meas d z retained).pow_const 2)).le.trans hUSq
  have hB : (∫ ω, U ω * centeredSelf d.D y (path ω) ∂ALaw d E) =
      ∫ ω, currentResidual d z (aRead d F retained ω) * anchorPredictor d.D d.ht.1 y ω.1.1 ∂ALaw d F := by
    calc
      _ = ∫ ω, U ω * anchorPredictor d.D d.ht.1 y ω.1.1 ∂ALaw d E := by
        apply integral_congr_ae
        filter_upwards [anchoredPredictor_eq_path d.D d.ht.1 y E.stem] with ω hω
        exact congrArg (U ω * ·) hω.symm
      _ = _ := (integral_of_same_map (aRead_meas d F retained) (aRead_meas d E retained) hSame
        (fun a => currentResidual d z a * anchorPredictor d.D d.ht.1 y a.1)
        ((currentResidual_meas d z retained).mul
          ((anchorPredictor_measurable d.D d.ht.1 y).comp measurable_fst))).symm

  rw [hPay y hwy, hA, hB, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (current_prefix_error d z hd F y hSq hS) (abs_nonneg _)

public theorem SpineCurrentTrack : SKSharp.Long.Spine.CurrentTrackStatement := by
  intro _ _ d hd b h _ r hr hf z hz
  apply Filter.Eventually.of_forall
  intro u
  cases b
  · apply zero_track d (e := loss d false z)
    · simp only [loss, Bool.false_eq_true, ite_false]
      exact mul_nonneg (by norm_num) (tau_nonneg d z.2)
    · intro y
      rw [integrand_current]
      simp [payoff, predict]
  · obtain ⟨hR,hL⟩ := List.mem_filter.mp hr
    exact mixed_track d hd h r hR (of_decide_eq_true hL) hf z hz.2.1 u

end
end SKSharp.Long.Proofs
