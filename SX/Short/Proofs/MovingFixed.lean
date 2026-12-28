module
public import SX.Short.Statements.MovingExterior
import ShortMixedProjectionReadout
import ShortMixedAnchorPriceRead
import ShortMixedAnchorForkRead
import ShortMixedForkThermal
import ShortMixedJointFork
import HeatSharedChild
import KSpineOutsideSupport
import KScalarPairMarginal
import PlacementComb
import EnergyPhysicalWeak
import KSitesSpineProjection
import KSpineExteriorSplit
import KSpineDescendantGate
import EnergySpineNamedPlacement
import EnergyDrawThermalLaw
import ShortMixedPrefixTrim
import ShortMixedTrim
import ShortMixedAnchorTrim
import ShortMixedResidualPayoff

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.Short.Proofs

open SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Sites SKSharp.Heat.CompactTree
  SKSharp.Heat.CompactShape SKSharp.Heat.Placement SKSharp.Scalar SKSharp.Thermal

noncomputable section

section Forks
variable {h : ℕ}

private theorem forest_append (L R : CompactForest (MovingPlacement.N h)) :
    MovingPlacement.forest (L.append R) =
      MovingPlacement.forest L + MovingPlacement.forest R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, MovingPlacement.forest]
  | cons T ts _ ih =>
    simp only [CompactForest.append, MovingPlacement.forest, ih, add_assoc]

private theorem forks_plug (S : Spine (MovingPlacement.N h)) (T : MovingPlacement.Tree h) :
    MovingPlacement.forks (S.plug T) =
      MovingPlacement.forks (S.plug (.leaf 0)) + MovingPlacement.forks T := by
  induction S with
  | hole => simp [Spine.plug, MovingPlacement.forks]
  | fork p L S R ih =>
    simp only [Spine.plug, MovingPlacement.forks, forest_append, MovingPlacement.forest, ih]
    simp only [Multiset.cons_add]
    congr 1
    abel

private theorem level_mem_forks (T : MovingPlacement.Tree h) (hn : T.labels.Nodup)
    {x y : MovingPlacement.N h} (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hS : ¬ T.shareLeaf x y) :
    T.sharedLevel x y ∈ MovingPlacement.forks T := by
  obtain ⟨S, p, P, U, V, hT, -, -, -, -, -, hp⟩ := splitPair_fork T hn hx hy hS
  rw [hp, hT, forks_plug]
  exact Multiset.mem_add.mpr (Or.inr (by simp [MovingPlacement.forks]))

end Forks

section Share
variable {Y : Type}

private theorem share_mem {x y : Y} (T : CompactTree Y) (h : T.shareLeaf x y) :
    x ∈ T.labels ∧ y ∈ T.labels := by
  induction T using CompactTree.rec
    (motive_2 := fun cs => shareLeafForest x y cs →
      x ∈ CompactTree.forestLabels cs ∧ y ∈ CompactTree.forestLabels cs) with
  | leaf A => exact h
  | fork q cs ih => exact ih h
  | nil =>
    rename_i h
    exact h.elim
  | cons t ts iht ihts =>
    rename_i h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := iht h
      exact ⟨Multiset.mem_add.mpr (.inl h1), Multiset.mem_add.mpr (.inl h2)⟩
    · obtain ⟨h1, h2⟩ := ihts h
      exact ⟨Multiset.mem_add.mpr (.inr h1), Multiset.mem_add.mpr (.inr h2)⟩

private theorem share_level {x y : Y} (T : CompactTree Y) (hn : T.labels.Nodup)
    (h : T.shareLeaf x y) : T.sharedLevel x y = 1 := by
  induction T using CompactTree.rec
    (motive_2 := fun cs => ∀ q, (CompactTree.forestLabels cs).Nodup → shareLeafForest x y cs →
      sharedLevelForest x y q cs = 1) with
  | leaf A => rfl
  | fork q cs ih => exact ih q hn h
  | nil =>
    rename_i h
    exact h.elim
  | cons t ts iht ihts =>
    rename_i q hn h
    have hn' : (t.labels + CompactTree.forestLabels ts).Nodup := hn
    obtain ⟨hnt, hnts, hd⟩ := Multiset.nodup_add.mp hn'
    rcases h with h | h
    · have hm := share_mem t h
      simp only [sharedLevelForest, hm, and_self, ite_true]
      exact iht hnt h
    · have hm := share_mem (.fork q ts) h
      have hx : x ∉ t.labels := fun hx => Multiset.disjoint_left.mp hd hx hm.1
      simp only [sharedLevelForest, hx, false_and, ite_false]
      exact ihts q hnts h

end Share

section Locate
variable {h : ℕ}

private theorem below_fork (S : Spine (MovingPlacement.N h)) (q : ClockLevel)
    (Q : CompactForest (MovingPlacement.N h))
    (hn : (S.plug (.fork q Q)).labels.Nodup) (hO : (S.plug (.fork q Q)).orderedForks)
    (hB : Sites.Before 0 (S.plug (.fork q Q)))
    (hnd : (MovingPlacement.forks (S.plug (.fork q Q))).Nodup) (hq0 : 0 < q) (hq1 : q < 1)
    {a b : MovingPlacement.N h} (ha : a ∈ (S.plug (.fork q Q)).labels)
    (hb : b ∈ (S.plug (.fork q Q)).labels)
    (hab : (S.plug (.fork q Q)).sharedLevel a b = q) :
    a ∈ CompactTree.forestLabels Q := by
  by_contra haQ
  have hSo : S.ordered 0 := Spine.ordered_of_strict_plug 0 S _ hO hB
  have hcut : S.cut 0 < q := Spine.cut_lt_of_strict_plug_fork S 0 q Q hO (fun _ => hq0)
  by_cases hbQ : b ∈ CompactTree.forestLabels Q
  · have h1 := S.sharedLevel_cross_le_cut 0 (.fork q Q) hSo hn (x := b) (y := a) hbQ haQ ha
    rw [CompactTree.sharedLevel_comm, hab] at h1
    exact absurd (h1.trans_lt hcut) (lt_irrefl _)
  · have haS : a ∈ S.labels := by
      rw [Spine.plug_labels] at ha
      rcases Multiset.mem_add.mp ha with h | h
      · exact h
      · exact absurd h haQ
    have hbS : b ∈ S.labels := by
      rw [Spine.plug_labels] at hb
      rcases Multiset.mem_add.mp hb with h | h
      · exact h
      · exact absurd h hbQ
    have hrep := S.sharedLevel_exterior_replace (.fork q Q) (.leaf 0) a b haS hbS haQ hbQ
      (Multiset.notMem_zero a) (Multiset.notMem_zero b)
    rw [hab] at hrep
    have hn0 : (S.plug (.leaf 0)).labels.Nodup := by
      have h := hn
      rw [Spine.plug_labels] at h ⊢
      simpa [CompactTree.labels] using (Multiset.nodup_add.mp h).1
    have ha0 : a ∈ (S.plug (.leaf 0)).labels := by
      rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl haS)
    have hb0 : b ∈ (S.plug (.leaf 0)).labels := by
      rw [Spine.plug_labels]; exact Multiset.mem_add.mpr (.inl hbS)
    have hns : ¬ (S.plug (.leaf 0)).shareLeaf a b := by
      intro hs
      have := share_level _ hn0 hs
      rw [← hrep] at this
      exact absurd this hq1.ne
    have hm := level_mem_forks _ hn0 ha0 hb0 hns
    rw [← hrep] at hm
    have hnd' := hnd
    rw [forks_plug] at hnd'
    have hq : q ∈ MovingPlacement.forks (CompactTree.fork q Q : MovingPlacement.Tree h) := by
      simp [MovingPlacement.forks]
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd').2.2 hm hq

end Locate

section Comb
variable {Y : Type}

private theorem comb_append (A B : Observations Y) : comb (A ++ B) = (comb A).attach (comb B) := by
  induction A with
  | nil => rfl
  | cons o A ih =>
    obtain ⟨q, c, d⟩ := o
    simp only [List.cons_append, comb, Spine.attach, ih]

private theorem twig_keep (keep : Y → Prop) (x : Y) (h : keep x) :
    (CompactTree.twig x).trimKeep keep = some (CompactTree.twig x) := by
  simp [CompactTree.twig, CompactTree.trimKeep, h]

private theorem twig_drop (keep : Y → Prop) (x : Y) (h : ¬ keep x) :
    (CompactTree.twig x).trimKeep keep = none := by
  simp [CompactTree.twig, CompactTree.trimKeep, h]

private theorem comb_trimSide (keep : Y → Prop) : ∀ (A : Observations Y),
    (∀ o ∈ A, keep o.2.1 ∧ keep o.2.2) → (comb A).trimSide keep = comb A
  | [], _ => rfl
  | (q, c, d) :: A, h => by
    have h1 := h (q, c, d) List.mem_cons_self
    have ih := comb_trimSide keep A (fun o ho => h o (List.mem_cons_of_mem _ ho))
    have hL : CompactForest.trimKeep keep
        (.cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil)) =
        .cons (CompactTree.twig c) (.cons (CompactTree.twig d) .nil) := by
      simp only [CompactForest.trimKeep, twig_keep keep c h1.1, twig_keep keep d h1.2]
    simp only [comb, Spine.trimSide, hL, ih]
    split_ifs
    all_goals first
      | rfl
      | (exfalso; simp_all)

private theorem comb_ordered_cut (p : ClockLevel) (b : Observations Y) :
    ∀ a : ClockLevel, (a :: (b.map Prod.fst ++ [p])).Pairwise (· ≤ ·) →
      Spine.ordered a (comb b) ∧ Spine.cut a (comb b) ≤ p := by
  induction b with
  | nil =>
    intro a h
    have hap : a ≤ p := (List.pairwise_cons.mp h).1 p (by simp)
    exact ⟨trivial, hap⟩
  | cons z b ih =>
    intro a h
    obtain ⟨q, c, d⟩ := z
    have h2 : (a :: q :: (b.map Prod.fst ++ [p])).Pairwise (· ≤ ·) := h
    obtain ⟨h0, h1⟩ := List.pairwise_cons.mp h2
    have haq : a ≤ q := h0 q (by simp)
    obtain ⟨hord, hcut⟩ := ih q h1
    exact ⟨⟨haq, hord⟩, hcut⟩

private theorem comb_sideOrdered : ∀ b : Observations Y, Spine.sideOrdered (comb b)
  | [] => trivial
  | (_, _, _) :: b => by
    refine ⟨?_, ?_, comb_sideOrdered b⟩
    · simp [CompactTree.twig, shapeOf, forestShapeOf, forestClockOrdered, clockOrdered]
    · simp [forestShapeOf, forestClockOrdered]

private theorem comb_leaf_ordered (A : Multiset Y) : ∀ b : Observations Y,
    (b.map Prod.fst).Pairwise (· < ·) → ((comb b).plug (.leaf A)).orderedForks
  | [], _ => trivial
  | (q, c, d) :: b, h => by
    have h' := List.pairwise_cons.mp h
    have ih := comb_leaf_ordered A b h'.2
    have hfirst : ∀ p cs, (comb b).plug (.leaf A) = CompactTree.fork p cs → q < p := by
      intro p cs he
      cases b with
      | nil => cases he
      | cons z b =>
        obtain ⟨q', c', d'⟩ := z
        simp only [comb, Spine.plug] at he
        cases he
        exact h'.1 p (by simp)
    change orderedForest q (.cons (CompactTree.twig c) (.cons (CompactTree.twig d)
      (.cons ((comb b).plug (.leaf A)) .nil)))
    refine ⟨fun p cs he => by simp [CompactTree.twig] at he, trivial,
      ⟨fun p cs he => by simp [CompactTree.twig] at he, trivial, ⟨hfirst, ih, trivial⟩⟩⟩

end Comb

section Joint
variable {h : ℕ}

private abbrev JN (h : ℕ) := Name (JointName h)

private def combList (x : JointTimes h) : List (JN h) :=
  (jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none, false), Sum.inl (none, true)]

private theorem past_mem_form (x : JointTimes h) (a : JN h)
    (hm : a ∈ (jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp hm
  unfold jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem past_nodup (x : JointTimes h) :
    ((jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem combList_nodup (x : JointTimes h) : (combList x).Nodup := by
  unfold combList
  rw [List.nodup_append']
  refine ⟨past_nodup x, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := past_mem_form x a ha
  simp at hb

private theorem combList_mem (x : JointTimes h) (a : JN h) :
    a ∈ combList x ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro hm
    unfold combList at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i, c, rfl⟩ := past_mem_form x a hm
      exact ⟨_, rfl⟩
    · simp at hm
      rcases hm with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨p, c⟩ := o
    unfold combList
    cases p with
    | none =>
      cases c
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)
    | some i =>
      have hz : (x.1 i, Sum.inl (some i, false), Sum.inl (some i, true)) ∈ jointPast x.1 := by
        unfold jointPast
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem joint_labels (x : JointTimes h) :
    (jointTree x).labels = ((combList x : List (JN h)) : Multiset (JN h)) := by
  unfold jointTree combList
  rw [comb_labels]
  rfl

private theorem joint_nodup (x : JointTimes h) : (jointTree x).labels.Nodup := by
  rw [joint_labels]
  exact Multiset.coe_nodup.mpr (combList_nodup x)

private theorem joint_mem (x : JointTimes h) (o : JointName h) :
    (Sum.inl o : JN h) ∈ (jointTree x).labels := by
  rw [joint_labels, Multiset.mem_coe, combList_mem]
  exact ⟨o, rfl⟩

private theorem joint_forward (x : JointTimes h) (hx : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·)) :
    (jointTree x).forward 0 := by
  have hmap : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hpos : (0 :: (List.ofFn x.1 ++ [x.2])).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun y _ => (show (0 : ClockLevel) ≤ y from y.property.1), hx⟩
  obtain ⟨hord, hcut⟩ := comb_ordered_cut x.2 (jointPast x.1) 0 (by rw [hmap]; exact hpos)
  have hside := comb_sideOrdered (jointPast x.1)
  exact (Spine.clockOrdered_plug (comb (jointPast x.1)) 0
      (scalarPairTree (Sum.inl ((none, false) : JointName h)) (Sum.inl (none, true)) x.2)).mpr
        ⟨hord, hside, ⟨hcut, trivial, trivial, trivial⟩⟩

private theorem past_split (v : Fin h → Level) (i : Fin h) :
    jointPast v = (jointPast v).take i ++
      (v i, (Sum.inl (some i, false) : JN h), (Sum.inl (some i, true) : JN h)) ::
        (jointPast v).drop (i + 1) := by
  have hi : (i : ℕ) < (jointPast v).length := by simp [jointPast]
  conv_lhs => rw [← List.take_append_drop i (jointPast v)]
  rw [List.drop_eq_getElem_cons hi]
  simp [jointPast]

private theorem joint_split (x : JointTimes h) (i : Fin h) :
    jointTree x = (comb ((jointPast x.1).take i)).plug
      (.fork (x.1 i) (.cons (CompactTree.twig (Sum.inl (some i, false)))
        (.cons (CompactTree.twig (Sum.inl (some i, true)))
          (.cons (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) x.2
            ((jointPast x.1).drop (i + 1))) .nil)))) := by
  unfold jointTree
  conv_lhs => rw [past_split x.1 i]
  unfold combTree Spine.pairChart
  rw [comb_append, Spine.attach_plug]
  rfl

private def keepA (h : ℕ) (z : JN h) : Prop :=
  MovingPlacement.old z ∨ z = Sum.inl (none, false)

private theorem past_old (v : Fin h → Level) :
    ∀ o ∈ jointPast v, keepA h o.2.1 ∧ keepA h o.2.2 := by
  intro o ho
  unfold jointPast at ho
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ho
  exact ⟨Or.inl trivial, Or.inl trivial⟩

private theorem joint_trimA (x : JointTimes h) :
    (jointTree x).trimKeep (keepA h) =
      some ((comb (jointPast x.1)).plug (CompactTree.twig (Sum.inl (none, false)))) := by
  have hkf : keepA h (Sum.inl (none, false)) := Or.inr rfl
  have hkt : ¬ keepA h (Sum.inl (none, true)) := by
    simp [keepA, MovingPlacement.old]
  have hpair : (scalarPairTree (Sum.inl ((none, false) : JointName h)) (Sum.inl (none, true)) x.2).trimKeep
      (keepA h) = some (CompactTree.twig (Sum.inl (none, false))) := by
    simp only [scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep,
      twig_keep _ _ hkf, twig_drop _ _ hkt]
  unfold jointTree combTree Spine.pairChart
  rw [Spine.trim_side_plug _ _ _ _ hpair, comb_trimSide _ _ (past_old x.1)]

private theorem trimA_nodup (x : JointTimes h) :
    ((comb (jointPast x.1)).plug (CompactTree.twig (Sum.inl (none, false)))).labels.Nodup := by
  have hL := CompactTree.trimKeep_labels (keepA h) (jointTree x)
  rw [joint_trimA, Option.elim_some] at hL
  rw [hL]
  exact (joint_nodup x).filter _

private theorem trimA_level (x : JointTimes h) (i : Fin h) :
    ((comb (jointPast x.1)).plug (CompactTree.twig (Sum.inl (none, false)))).sharedLevel
      (Sum.inl (some i, false)) (Sum.inl (some i, true)) = x.1 i := by
  have hn := trimA_nodup x
  rw [past_split x.1 i, comb_append, Spine.attach_plug] at hn ⊢
  let ts : CompactForest (JN h) := .cons (CompactTree.twig (Sum.inl (some i, false)))
    (.cons (CompactTree.twig (Sum.inl (some i, true)))
      (.cons ((comb ((jointPast x.1).drop (i + 1))).plug
        (CompactTree.twig (Sum.inl (none, false)))) .nil))
  change ((comb ((jointPast x.1).take i)).plug (.fork (x.1 i) ts)).sharedLevel _ _ = _
  change ((comb ((jointPast x.1).take i)).plug (.fork (x.1 i) ts)).labels.Nodup at hn
  have hnT : (CompactTree.fork (x.1 i) ts).labels.Nodup := by
    rw [Spine.plug_labels] at hn
    exact (Multiset.nodup_add.mp hn).2.1
  have hxa : (Sum.inl (some i, false) : JN h) ∈ (CompactTree.twig (Sum.inl (some i, false))).labels := by
    simp [CompactTree.twig, CompactTree.labels]
  have hxb : (Sum.inl (some i, true) : JN h) ∈ (CompactTree.twig (Sum.inl (some i, true))).labels := by
    simp [CompactTree.twig, CompactTree.labels]
  have hta : CompactTree.twig (Sum.inl (some i, false)) ∈ ts.trees := by simp [ts, CompactForest.trees]
  have htb : CompactTree.twig (Sum.inl (some i, true)) ∈ ts.trees := by simp [ts, CompactForest.trees]
  have hne : (CompactTree.twig (Sum.inl (some i, false)) : CompactTree (JN h)) ≠
      CompactTree.twig (Sum.inl (some i, true)) := by
    simp [CompactTree.twig]
  have hma : (Sum.inl (some i, false) : JN h) ∈ (CompactTree.fork (x.1 i) ts).labels :=
    (CompactForest.label_mem_trees ts _).mpr ⟨_, hta, hxa⟩
  have hmb : (Sum.inl (some i, true) : JN h) ∈ (CompactTree.fork (x.1 i) ts).labels :=
    (CompactForest.label_mem_trees ts _).mpr ⟨_, htb, hxb⟩
  rw [Spine.level_in_plug _ _ hn hma hmb]
  exact CompactForest.distinctChildren_level hnT (x.1 i) hta htb hne hxa hxb

private theorem pair_level (x : JointTimes h) (hstrict : (List.ofFn x.1).Pairwise (· < ·))
    (i : Fin h) (U : MovingPlacement.Tree h) (hO : U.orderedForks) (hn : U.labels.Nodup)
    (hold : U.trimKeep MovingPlacement.old = (jointTree x).trimKeep MovingPlacement.old)
    (ha : (Sum.inl (some i, false) : JN h) ∈ U.labels)
    (hb : (Sum.inl (some i, true) : JN h) ∈ U.labels) :
    U.sharedLevel (Sum.inl (some i, false)) (Sum.inl (some i, true)) = x.1 i := by
  let V : CompactTree (JN h) := (comb (jointPast x.1)).plug (CompactTree.twig (Sum.inl (none, false)))
  have hsub := CompactTree.trimKeep_subset MovingPlacement.old (keepA h) (fun z hz => Or.inl hz)
    (jointTree x)
  rw [joint_trimA, Option.bind_some] at hsub
  have hmap : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hVO : V.orderedForks := comb_leaf_ordered _ _ (by rw [hmap]; exact hstrict)
  have hVn : V.labels.Nodup := trimA_nodup x
  have hVa : (Sum.inl (some i, false) : JN h) ∈ V.labels := by
    have hL := CompactTree.trimKeep_labels (keepA h) (jointTree x)
    rw [joint_trimA, Option.elim_some] at hL
    rw [hL, Multiset.mem_filter]
    exact ⟨joint_mem x _, Or.inl trivial⟩
  have hVb : (Sum.inl (some i, true) : JN h) ∈ V.labels := by
    have hL := CompactTree.trimKeep_labels (keepA h) (jointTree x)
    rw [joint_trimA, Option.elim_some] at hL
    rw [hL, Multiset.mem_filter]
    exact ⟨joint_mem x _, Or.inl trivial⟩
  cases hW : U.trimKeep MovingPlacement.old with
  | none =>
    have hf := trimKeep_none_label_filter MovingPlacement.old U hW
    have : (Sum.inl (some i, false) : JN h) ∈ U.labels.filter MovingPlacement.old :=
      Multiset.mem_filter.mpr ⟨ha, trivial⟩
    rw [hf] at this
    exact absurd this (Multiset.notMem_zero _)
  | some W =>
    have h1 := trim_pair_geometry MovingPlacement.old U W hO (x := Sum.inl (some i, false))
      (y := Sum.inl (some i, true)) trivial trivial (by convert Multiset.count_eq_one_of_mem hn ha)
      (by convert Multiset.count_eq_one_of_mem hn hb) hW
    have hW' : V.trimKeep MovingPlacement.old = some W := hsub.trans (hold.symm.trans hW)
    have h2 := trim_pair_geometry MovingPlacement.old V W hVO (x := Sum.inl (some i, false))
      (y := Sum.inl (some i, true)) trivial trivial (by convert Multiset.count_eq_one_of_mem hVn hVa)
      (by convert Multiset.count_eq_one_of_mem hVn hVb) hW'
    rw [h1.2, ← h2.2]
    exact trimA_level x i

end Joint

section Residual

private theorem sep_of_bad {X : Type} (x y : X) :
    (P : CompactForest X) → (∀ W ∈ P.trees, ¬(x ∈ W.labels ∧ y ∈ W.labels)) →
      separatedAtFork x y P
  | .nil, _ => trivial
  | .cons T P, h => ⟨h T List.mem_cons_self,
      sep_of_bad x y P (fun W hW => h W (List.mem_cons_of_mem _ hW))⟩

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
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => readIndicator a (read z)) from
      Measurable.ite (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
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

private theorem forest_labels {X : Type} (P : CompactForest X) :
    forestShapeLabels (forestShapeOf P).1 = forestLabels P := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]

private theorem anchorPredictor_adapted (D : Trial) (ht : 0 < D.ρ) (q : Level) :
    Measurable[anisotropicBrownianFiltration D.N (q : ℝ).toNNReal] (anchorPredictor D ht q) :=
  (nativePairRead_measurable D ht q _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val q)

private theorem residual_square {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (a : Name O) (Sa : Spine (Name O)) (A : Multiset (Name O))
    (hfoc : T.focus a = some ⟨Sa, A⟩) (S : Spine (Name O)) (p : Level) (Q : CompactForest (Name O))
    (hTe : T = S.plug (.fork p Q)) (hfwd : T.forward 0) (hn : T.labels.Nodup)
    (ha : a ∈ forestLabels Q) (x y : Name O) (hx : x ∈ forestLabels Q) (hy : y ∈ forestLabels Q)
    (hsep : separatedAtFork x y Q) :
    (∫ v, (centeredDrawOverlap D p (anchoredSpins D Sa A v x, anchoredSpins D Sa A v y) -
      anchorPredictor D ht p v.1.1)^2 ∂anchoredLaw D ht Sa) = physicalThermalSquare D p := by
  let _ : DecidableEq (Name O) := fun a b => Classical.propDecidable (a = b)
  let M : Finset (Name O) := {x, y}
  have h0 : x ∈ M := by simp [M]
  have h1 : y ∈ M := by simp [M]
  have hn' : (S.plug (.fork p Q)).labels.Nodup := hTe ▸ hn
  have hfwd' : (S.plug (.fork p Q)).forward 0 := hTe ▸ hfwd
  have hQn : (forestLabels Q).Nodup := by
    have h := hn'
    rw [Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hmemT (z : Name O) (hz : z ∈ forestLabels Q) : z ∈ (S.plug (.fork p Q)).labels :=
    S.mem_plug (.fork p Q) hz
  have hcM (z : Name O) (hz : z ∈ M) : (S.plug (.fork p Q)).labels.count z = 1 := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Multiset.count_eq_one_of_mem hn' (hmemT _ hx)
    · exact Multiset.count_eq_one_of_mem hn' (hmemT _ hy)
  have hcA (z : Name O) (hz : z ∈ M) : (Sa.plug (.leaf A)).labels.count z = 1 := by
    rw [← (CompactTree.focus_facts a T ⟨Sa, A⟩ hfoc).1, hTe]
    exact hcM z hz
  let H (ω : AnisotropicDisorderBrownianSample D.N) (b : Assignment (Configuration D.N) M) :=
    (centeredDrawOverlap D p (readAssignment b x, readAssignment b y) - anchorPredictor D ht p ω) ^ 2
  have hHf (b : Assignment (Configuration D.N) M) :
      Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω b) :=
    (measurable_const.sub (anchorPredictor_adapted D ht p)).pow_const 2
  have hHm (b : Assignment (Configuration D.N) M) : Measurable (fun ω => H ω b) :=
    (hHf b).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hHb (ω : AnisotropicDisorderBrownianSample D.N) (b : Assignment (Configuration D.N) M) :
      ‖H ω b‖ ≤ 16 := by
    dsimp only [H]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (centeredDrawOverlap_bound D p _) (anchorPredictor_bound D ht p ω)).trans_eq
        (show (2 : ℝ) + 2 = 4 by norm_num))) 2).trans_eq (by norm_num)
  let aRead := fun v : AnchoredOutcome D Sa =>
    readNames M (Sa.sideSpinShape A) (Sa.readSideSpin A v)
  let fRead := fun v : Heat.Spine.ForkSample D.N S Q =>
    readNames M (S.continuationShape (.fork p Q)) (S.readFork p Q v)
  have hmA : Measurable aRead := by
    let _ := outcomeSingleton (S := Configuration D.N) (Sa.sideSpinShape A)
    exact (measurable_of_finite (readNames M (Sa.sideSpinShape A) :
      Outcome (Configuration D.N) _ → _)).comp (Sa.readSideSpin_measurable A)
  have hmF : Measurable fRead := by
    let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p Q))
    exact (measurable_of_finite (readNames M (S.continuationShape (.fork p Q)) :
      Outcome (Configuration D.N) _ → _)).comp (S.readFork_measurable p Q)
  let _ := anchoredLaw_probability D ht Sa
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p Q
  have eq : (∫ v, H v.1.1 (aRead v) ∂anchoredLaw D ht Sa) =
      ∫ v, H v.1 (fRead v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q := by
    rw [integrate_finite_read (anchoredLaw D ht Sa) _ _ hmA H
        (fun b => (hHm b).comp measurable_fst.fst) (fun v b => hHb v.1.1 b),
      integrate_finite_read (S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q)
        _ _ hmF H (fun b => (hHm b).comp measurable_fst) (fun v b => hHb v.1 b)]
    apply Finset.sum_congr rfl
    intro b _
    let f := readIndicator b
    change (∫ v, H v.1.1 b * f (aRead v) ∂anchoredLaw D ht Sa) =
      ∫ v, H v.1 b * f (fRead v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Q
    have hL : T.anchoredNamed (trialCompleted D ht) D.profile.val D.s a M f (fun ω => H ω b) =
        ∫ v, H v.1.1 b * f (aRead v) ∂anchoredLaw D ht Sa := by
      rw [CompactTree.anchoredNamed, hfoc, Option.elim_some]
      exact Sa.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M f _ (hHm b)
        (fun ω => hHb ω b) hcA
    rw [← hL, hTe]
    exact CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s
      S p Q a ha hfwd' hn' M f hcM _ (hHf b) (fun ω => hHb ω b)
  have hClock := (S.clockOrdered_plug 0 (.fork p Q)).mp hfwd'
  have hside : S.sideOrdered := hClock.2.1
  have hchild : Q.forward p := hClock.2.2.2
  have hcx : (forestShapeLabels (forestShapeOf Q).1).count x = 1 := by
    rw [forest_labels]; exact Multiset.count_eq_one_of_mem hQn hx
  have hcy : (forestShapeLabels (forestShapeOf Q).1).count y = 1 := by
    rw [forest_labels]; exact Multiset.count_eq_one_of_mem hQn hy
  let _ := S.trialSideKernel_markov D
  have hSquare := S.forkResidual_square_path D ht hside p Q hchild x y hsep hcx hcy
    (fun _ => (1 : ℝ))
  have hOne (ω : Path.Point D) : (S.trialSideKernel D ω).real univ = 1 := by
    have : IsProbabilityMeasure (S.trialSideKernel D ω) :=
      (S.trialSideKernel_markov D).isProbabilityMeasure (ω : Sample D)
    exact probReal_univ
  dsimp only at hSquare
  simp only [integral_const, smul_eq_mul, hOne, mul_one, one_mul,
    Energy.drawThermal_integral_eq] at hSquare
  have hra (v : AnchoredOutcome D Sa) (z : Name O) (hz : z ∈ M) :
      readAssignment (aRead v) z = anchoredSpins D Sa A v z := read_mem _ hz
  have hrf (v : Heat.Spine.ForkSample D.N S Q) (z : Name O) (hz : z ∈ M)
      (hzQ : z ∈ forestLabels Q) :
      readAssignment (fRead v) z =
        forestReadName (Configuration D.N) (forestShapeOf Q).1 z v.2.2 := by
    rw [read_mem _ hz]
    exact S.readPhysicalFork_activeName D p Q z (by rwa [forest_labels])
      (Multiset.nodup_iff_count_le_one.mp hn' z)
      (standardSKMarkedCompression (v.1, default), v.2)
  calc
    _ = ∫ v, H v.1.1 (aRead v) ∂anchoredLaw D ht Sa := by
      apply integral_congr_ae
      exact .of_forall fun v => by
        simp only [H, hra v x h0, hra v y h1]
    _ = _ := eq
    _ = _ := by
      rw [← hSquare]
      apply integral_congr_ae
      exact .of_forall fun v => by
        simp only [H, hrf v x h0 hx, hrf v y h1 hy, forkResidual, forkPairTest]

end Residual

section Anchored
variable {O : Type} (D : Trial) (ht : 0 < D.ρ)

private def aRead (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (ω : AnchoredOutcome D S) :
    AnisotropicDisorderBrownianSample D.N × Assignment (Configuration D.N) M :=
  (ω.1.1, fun x => anchoredSpins D S A ω x)

private theorem aRead_eval {T : CompactTree (Name O)} {a : Name O} {S : Spine (Name O)}
    {A : Multiset (Name O)} (hF : T.focus a = some ⟨S, A⟩) (hn : T.labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (G : Assignment (Configuration D.N) M → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W) {K : ℝ}
    (hC : ∀ ω, ‖W ω‖ ≤ K) :
    T.anchoredNamed (trialCompleted D ht) D.profile.val D.s a M G W =
      ∫ ω, W (aRead D S A M ω).1 * G (aRead D S A M ω).2 ∂anchoredLaw D ht S := by
  have hT := (T.focus_facts a ⟨S, A⟩ hF).1
  have hc (x : Name O) (hx : x ∈ M) : (S.plug (.leaf A)).labels.count x = 1 := by
    have := Multiset.count_eq_one_of_mem hn (hM x hx)
    rw [hT] at this
    convert this
  rw [CompactTree.anchoredNamed, hF, Option.elim_some,
    Spine.anchoredNamed_sideLaw _ _ _ _ _ _ _ _ hW hC (fun x hx => by convert hc x hx)]
  rfl

private theorem anch_eval {T : CompactTree (Name O)} {a : Name O} {S : Spine (Name O)}
    {A : Multiset (Name O)} (hF : T.focus a = some ⟨S, A⟩) (hn : T.labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (H : (Name O → Configuration D.N) → ℝ)
    (hH : ∀ w w', (∀ x ∈ M, w x = w' x) → H w = H w')
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W) {K : ℝ}
    (hC : ∀ ω, ‖W ω‖ ≤ K) :
    T.anchoredNamed (trialCompleted D ht) D.profile.val D.s a M (fun b => H (readAssignment b)) W =
      ∫ z, W z.1.1 * H (anchoredSpins D S A z) ∂anchoredLaw D ht S := by
  rw [aRead_eval D ht hF hn M hM _ W hW hC]
  apply integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [aRead]
  congr 1
  apply hH
  intro x hx
  rw [read_mem _ hx]

private theorem anchoredSpins_side (S : Spine (Name O)) (A : Multiset (Name O))
    (hn : (S.plug (.leaf A)).labels.Nodup) {x : Name O} (hx : x ∈ S.labels)
    (z : AnchoredOutcome D S) :
    anchoredSpins D S A z x = S.readSide z.2 x := by
  have hV : (shapeLabels (S.sideSpinShape A)).count x ≤ 1 := by
    rw [S.sideSpinShape_labels]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    have h := Multiset.nodup_iff_count_le_one.mp hn x
    rw [Spine.plug_labels, Multiset.count_add, ← S.sideShape_labels] at h
    omega
  have hx' : x ∈ forestShapeLabels S.sideShape := by
    rw [Spine.sideShape_labels]
    exact hx
  obtain ⟨u, hu⟩ := occursForest_exists x S.sideShape z.2 hx'
  exact (readName_of_occurs (S.sideSpinShape A) (S.readSideSpin A z) x (by convert hV)
    (.inl hu)).trans (readName_of_occurs (.fork S.sideShape) z.2 x (by convert hS using 2; simp [shapeLabels]) hu).symm

private theorem side_path [Fintype O] (S : Spine (Name O)) (hS : S.sideOrdered)
    (G : (O → Configuration D.N) → ℝ) (q : Level) :
    (∫ z, anchorPredictor D ht q z.1.1 * G (fun o => S.readSide z.2 (.inl o)) ∂anchoredLaw D ht S) =
      ∫ ω, rawPrefixRead D S G ω * centeredSelf D q ω ∂Path.law D := by
  let ν := trialNativeLaw D ht
  let K : Kernel (AnisotropicDisorderBrownianSample D.N × Configuration D.N)
      (Spine.SideOutcome D.N S) :=
    (S.sideKernel (trialCompleted D ht) D.profile.val).comap Prod.fst measurable_fst
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  let _ := anchoredLaw_probability D ht S
  let Gs := fun y : Spine.SideOutcome D.N S => G (fun o => S.readSide y (.inl o))
  have hGs : Measurable Gs := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
    exact measurable_of_finite Gs
  let C := ∑ w : O → Configuration D.N, ‖G w‖
  have hC (y : Spine.SideOutcome D.N S) : ‖Gs y‖ ≤ C :=
    Finset.single_le_sum (f := fun w : O → Configuration D.N => ‖G w‖)
      (fun w _ => norm_nonneg _) (Finset.mem_univ _)
  have hF : Integrable (fun z : AnchoredOutcome D S => anchorPredictor D ht q z.1.1 * Gs z.2)
      (anchoredLaw D ht S) := by
    refine Integrable.of_bound (((anchorPredictor_measurable D ht q).comp measurable_fst.fst).mul
      (hGs.comp measurable_snd)).aestronglyMeasurable (2 * C) (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (anchorPredictor_bound D ht q z.1.1) (hC _) (norm_nonneg _) (by norm_num)
  let g := fun ω : Sample D => rawPrefixRead D S G ω * centeredSelf D q ω
  have hg : Measurable g := (rawPrefixRead_measurable D S G).mul
    ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub
      measurable_const)
  calc
    _ = ∫ z, anchorPredictor D ht q z.1.1 * Gs z.2 ∂(ν ⊗ₘ K) := rfl
    _ = ∫ z1, ∫ y, anchorPredictor D ht q z1.1 * Gs y ∂K z1 ∂ν := Measure.integral_compProd hF
    _ = ∫ z1, g (standardSKMarkedCompression z1) ∂ν := by
      apply integral_congr_ae
      filter_upwards [nativeForkPredictor_ae D ht q] with z1 hz
      rw [integral_const_mul, Kernel.comap_apply, S.trialSideKernel_completed D ht hS z1]
      change nativeForkPredictor D ht q (trialState D ht q z1) *
        rawPrefixRead D S G (standardSKMarkedCompression z1) = g (standardSKMarkedCompression z1)
      rw [hz]
      dsimp only [g]
      ring
    _ = ∫ ω, g ω ∂physicalLaw D := by
      rw [← trialNativeLaw_compression D ht,
        integral_map measurable_standardSKMarkedCompression.aemeasurable hg.aestronglyMeasurable]
    _ = _ := (Energy.integral_measure_completion (physicalLaw D) g hg).symm

end Anchored

section Old
variable {h : ℕ}

private def oldSet (h : ℕ) : Finset (JN h) :=
  (Finset.univ.filter (fun o : JointName h => o.1.isSome)).map ⟨Sum.inl, Sum.inl_injective⟩

private theorem mem_oldSet (z : JN h) : z ∈ oldSet h ↔ MovingPlacement.old z := by
  rcases z with ⟨_ | j, c⟩ | m
  · simp [oldSet, MovingPlacement.old]
  · simp [oldSet, MovingPlacement.old]
  · simp [oldSet, MovingPlacement.old]

private theorem old_some (o : JointName h) (ho : o ≠ (none, false)) (ho' : o ≠ (none, true)) :
    (Sum.inl o : JN h) ∈ oldSet h := by
  rcases o with ⟨_ | j, c⟩
  · cases c <;> simp_all
  · simp [oldSet]

variable (D : Trial) (ht : 0 < D.ρ)

private theorem old_congr (G : JointTest h D.N)
    (hG : IgnoresMovingPair (D := D) G (none, false) (none, true))
    (w w' : JN h → Configuration D.N) (hw : ∀ z ∈ oldSet h, w z = w' z) :
    G (Sites.old w) = G (Sites.old w') :=
  hG _ _ (fun o h1 h2 => hw _ (old_some o h1 h2))

private theorem old_joint (x : JointTimes h) (z : JN h) (hz : MovingPlacement.old z) :
    z ∈ (jointTree x).labels := by
  rcases z with o | m
  · exact joint_mem x o
  · exact hz.elim

private theorem phi_trim (x : JointTimes h) (hle : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (U : MovingPlacement.Tree h) (hfwd : U.forward 0) (hn : U.labels.Nodup)
    (hold : U.trimKeep MovingPlacement.old = (jointTree x).trimKeep MovingPlacement.old)
    {a : JN h} (ha : MovingPlacement.old a) (haU : a ∈ U.labels)
    (F : Assignment (Configuration D.N) (oldSet h) → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) :
    U.anchoredNamed (trialCompleted D ht) D.profile.val D.s a (oldSet h) F W =
      (jointTree x).anchoredNamed (trialCompleted D ht) D.profile.val D.s a (oldSet h) F W := by
  have hM : ∀ z ∈ oldSet h, MovingPlacement.old z := fun z hz => (mem_oldSet z).mp hz
  cases hW : U.trimKeep MovingPlacement.old with
  | none =>
    have hf := trimKeep_none_label_filter MovingPlacement.old U hW
    have : a ∈ U.labels.filter MovingPlacement.old := Multiset.mem_filter.mpr ⟨haU, ha⟩
    rw [hf] at this
    exact absurd this (Multiset.notMem_zero _)
  | some W0 =>
    rw [CompactTree.anchoredNamed_onTrim _ _ _ a U W0 hfwd hn haU _ F W _ ha hM hW,
      CompactTree.anchoredNamed_onTrim _ _ _ a (jointTree x) W0 (joint_forward x hle)
        (joint_nodup x) (old_joint x a ha) _ F W _ ha hM (hold ▸ hW)]

private theorem phi_switch (x : JointTimes h) (hle : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (i : Fin h) (F : Assignment (Configuration D.N) (oldSet h) → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration D.N ((x.1 i : Level) : ℝ).toNNReal] W)
    {C : ℝ} (hB : ∀ ω, ‖W ω‖ ≤ C) :
    (jointTree x).anchoredNamed (trialCompleted D ht) D.profile.val D.s
        (Sum.inl (some i, false)) (oldSet h) F W =
      (jointTree x).anchoredNamed (trialCompleted D ht) D.profile.val D.s
        (Sum.inl (none, false)) (oldSet h) F W := by
  have hT := joint_forward x hle
  have hn := joint_nodup x
  have hM : ∀ z ∈ oldSet h, (jointTree x).labels.count z = 1 := fun z hz =>
    Multiset.count_eq_one_of_mem hn (old_joint x z ((mem_oldSet z).mp hz))
  rw [joint_split x i] at hT hn hM ⊢
  have ha : (Sum.inl (some i, false) : JN h) ∈ CompactTree.forestLabels
      (.cons (CompactTree.twig (Sum.inl (some i, false)))
        (.cons (CompactTree.twig (Sum.inl (some i, true)))
          (.cons (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) x.2
            ((jointPast x.1).drop (i + 1))) .nil))) := by
    simp [CompactTree.forestLabels, CompactTree.twig, CompactTree.labels]
  have ha' : (Sum.inl (none, false) : JN h) ∈ CompactTree.forestLabels
      (.cons (CompactTree.twig (Sum.inl (some i, false)))
        (.cons (CompactTree.twig (Sum.inl (some i, true)))
          (.cons (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) x.2
            ((jointPast x.1).drop (i + 1))) .nil))) := by
    simp [CompactTree.forestLabels, comb_labels]
  rw [CompactTree.anchoredNamed_at_fork _ _ _ _ _ _ _ ha hT hn _ F (fun z hz => by convert hM z hz)
      W hW hB,
    CompactTree.anchoredNamed_at_fork _ _ _ _ _ _ _ ha' hT hn _ F (fun z hz => by convert hM z hz)
      W hW hB]

private theorem trimA_mem (x : JointTimes h) (z : JN h) (hz : keepA h z) :
    z ∈ ((comb (jointPast x.1)).plug (CompactTree.twig (Sum.inl (none, false)))).labels := by
  have hL := CompactTree.trimKeep_labels (keepA h) (jointTree x)
  rw [joint_trimA, Option.elim_some] at hL
  rw [hL, Multiset.mem_filter]
  refine ⟨?_, hz⟩
  rcases hz with hz | rfl
  · exact old_joint x z hz
  · exact joint_mem x _

private theorem phi_proj (x : JointTimes h) (hle : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (G : JointTest h D.N) (hG : IgnoresMovingPair (D := D) G (none, false) (none, true))
    (q : Level) :
    (jointTree x).anchoredNamed (trialCompleted D ht) D.profile.val D.s
        (Sum.inl (none, false)) (oldSet h) (fun b => G (Sites.old (readAssignment b)))
        (anchorPredictor D ht q) =
      ∫ ω, rawPrefixRead D (comb (jointPast x.1)) G ω * centeredSelf D q ω ∂Path.law D := by
  let a' : JN h := Sum.inl (none, false)
  let l := jointPast x.1
  rw [CompactTree.anchoredNamed_onTrim _ _ _ a' (jointTree x) _ (joint_forward x hle)
    (joint_nodup x) (joint_mem x _) _ _ _ (keepA h) (Or.inr rfl)
    (fun z hz => Or.inl ((mem_oldSet z).mp hz)) (joint_trimA x)]
  have hnV := trimA_nodup x
  have hmem : a' ∈ (CompactTree.twig a' : CompactTree (JN h)).labels := by
    simp [CompactTree.twig, CompactTree.labels]
  have hfoc : ((comb l).plug (CompactTree.twig a')).focus a' = some ⟨comb l, a' ::ₘ 0⟩ :=
    Spine.focus_plug a' (comb l) (a' ::ₘ 0) (Multiset.mem_cons_self _ _)
      ((comb l).omitsOutside_of_plug_nodup _ hnV hmem)
  have hMV : ∀ z ∈ oldSet h, z ∈ ((comb l).plug (CompactTree.twig a')).labels := fun z hz =>
    trimA_mem x z (Or.inl ((mem_oldSet z).mp hz))
  rw [anch_eval D ht hfoc hnV (oldSet h) hMV (fun w => G (Sites.old w)) (old_congr D G hG)
    (anchorPredictor D ht q) (anchorPredictor_measurable D ht q) (anchorPredictor_bound D ht q)]
  rw [← side_path D ht (comb l) (comb_sideOrdered l) G q]
  apply integral_congr_ae (.of_forall fun z => ?_)
  congr 1
  apply hG
  intro o h1 h2
  have hzV := trimA_mem x (Sum.inl o) (Or.inl (by
    rcases o with ⟨_ | j, c⟩
    · cases c <;> simp_all
    · trivial))
  have hzS : (Sum.inl o : JN h) ∈ (comb l).labels := by
    rw [Spine.plug_labels] at hzV
    rcases Multiset.mem_add.mp hzV with hz | hz
    · exact hz
    · simp [CompactTree.twig, CompactTree.labels] at hz
      exact absurd hz h1
  exact anchoredSpins_side D (comb l) (a' ::ₘ 0) hnV hzS z

private theorem size_joint (x : JointTimes h) (hle : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (G : JointTest h D.N) (hG : IgnoresMovingPair (D := D) G (none, false) (none, true))
    (a : JN h) (ha : MovingPlacement.old a) :
    (jointTree x).anchoredNamed (trialCompleted D ht) D.profile.val D.s a (oldSet h)
        (fun b => (G (Sites.old (readAssignment b)))^2) (fun _ => 1) =
      jointExpect D ht (jointTree x) (fun t => G t ^ 2) := by
  obtain ⟨F0, hF0, hEq, -, -⟩ := (jointTree x).focus_of_nodup a (joint_nodup x) (old_joint x a ha)
  have hF0' : (jointTree x).focus a = some ⟨F0.stem, F0.terminal⟩ := hF0
  rw [anch_eval D ht hF0' (joint_nodup x) (oldSet h)
    (fun z hz => old_joint x z ((mem_oldSet z).mp hz)) (fun w => (G (Sites.old w))^2)
    (fun w w' hw => by rw [old_congr D G hG w w' hw]) (fun _ => 1) measurable_const
    (fun _ => norm_one.le)]
  have hSo : F0.stem.ordered 0 :=
    ((F0.stem.clockOrdered_plug 0 (.leaf F0.terminal)).mp (hEq ▸ joint_forward x hle)).1
  unfold jointExpect
  rw [hEq, namedEval_anchored D ht F0.stem hSo F0.terminal (hEq ▸ joint_nodup x)]
  simp only [one_mul]

end Old

private theorem cs_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ ω, f ω * g ω ∂μ| ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hfa : MemLp (fun ω => |f ω|) 2 μ := hf.abs
  have hga : MemLp (fun ω => |g ω|) 2 μ := hg.abs
  have hc : (∫ ω, |f ω| * |g ω| ∂μ) ≤ √(∫ ω, |f ω| ^ 2 ∂μ) * √(∫ ω, |g ω| ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (ae_of_all _ fun ω => abs_nonneg (f ω)) (ae_of_all _ fun ω => abs_nonneg (g ω))
        (by simpa only [ENNReal.ofReal_ofNat] using hfa)
        (by simpa only [ENNReal.ofReal_ofNat] using hga)
  calc
    _ ≤ ∫ ω, |f ω * g ω| ∂μ := abs_integral_le_integral_abs
    _ = ∫ ω, |f ω| * |g ω| ∂μ := by simp_rw [abs_mul]
    _ ≤ _ := hc
    _ = _ := by simp_rw [sq_abs]

section Core
variable {h : ℕ}

private theorem core (D : Trial) (ht : 0 < D.ρ) (x : JointTimes h)
    (hstrict : (List.ofFn x.1).Pairwise (· < ·)) (hle : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·))
    (i : Fin h) (hi01 : x.1 i ∈ Ioo (0 : Level) 1)
    (G : JointTest h D.N) (hG : IgnoresMovingPair (D := D) G (none, false) (none, true))
    (U : MovingPlacement.Tree h) (hO : U.orderedForks) (hn : U.labels.Nodup)
    (hex : ∀ z, z ∈ U.labels ↔ MovingPlacement.old z ∨ z = mark 0 false ∨ z = mark 0 true)
    (hold : U.trimKeep MovingPlacement.old = (jointTree x).trimKeep MovingPlacement.old)
    (hlive : ¬ U.shareLeaf (mark 0 false) (mark 0 true))
    (hnd : (MovingPlacement.forks U).Nodup)
    (hint : ∀ q ∈ MovingPlacement.forks U, q ∈ Ioo (0 : Level) 1)
    (hlev : U.sharedLevel (mark 0 false) (mark 0 true) = x.1 i) :
    |observedCharge D ht G 0 U -
        ∫ ω, jointSideAverage D x G ω * centeredSelf D (x.1 i) ω ∂Path.law D| ≤
      √(jointExpect D ht (jointTree x) (fun t => G t ^ 2)) *
        √(physicalThermalSquare D (x.1 i)) := by
  let q := x.1 i
  let a : JN h := Sum.inl (some i, false)
  let b : JN h := Sum.inl (some i, true)
  let m0 : JN h := mark 0 false
  let m1 : JN h := mark 0 true
  have ha : a ∈ U.labels := (hex a).mpr (.inl trivial)
  have hb : b ∈ U.labels := (hex b).mpr (.inl trivial)
  have hm0 : m0 ∈ U.labels := (hex m0).mpr (.inr (.inl rfl))
  have hm1 : m1 ∈ U.labels := (hex m1).mpr (.inr (.inr rfl))
  have hB : Sites.Before 0 U := fun p cs he =>
    (hint p (by rw [he]; simp [MovingPlacement.forks])).1
  have hfwd : U.forward 0 := Sites.forward 0 U (Deletion.from_strict hO)
  have hab : U.sharedLevel a b = q := pair_level x hstrict i U hO hn hold ha hb
  obtain ⟨S, p, Q, U1, V1, hUe, hU1, hV1, hne, hm0U1, hm1V1, hp⟩ :=
    CompactTree.splitPair_fork U hn hm0 hm1 hlive
  have hpq : p = q := hp.symm.trans hlev
  subst hpq
  let p : Level := q
  have haQ : a ∈ CompactTree.forestLabels Q := by
    have hn' := hn
    have hO' := hO
    have hB' := hB
    have hnd' := hnd
    have ha' := ha
    have hb' := hb
    have hab' := hab
    rw [hUe] at hn' hO' hB' hnd' ha' hb' hab'
    exact below_fork S p Q hn' hO' hB' hnd' hi01.1 hi01.2 ha' hb' hab'
  have hQn : (CompactTree.forestLabels Q).Nodup := by
    have h' := hn
    rw [hUe, Spine.plug_labels] at h'
    exact (Multiset.nodup_add.mp h').2.1
  have hm0Q : m0 ∈ CompactTree.forestLabels Q :=
    (CompactForest.label_mem_trees Q m0).mpr ⟨U1, hU1, hm0U1⟩
  have hm1Q : m1 ∈ CompactTree.forestLabels Q :=
    (CompactForest.label_mem_trees Q m1).mpr ⟨V1, hV1, hm1V1⟩
  have hSep : separatedAtFork m0 m1 Q := by
    apply sep_of_bad
    intro W hW hxy
    exact hne ((CompactForest.unique_label_child hQn hU1 hW hm0U1 hxy.1).trans
      (CompactForest.unique_label_child hQn hW hV1 hxy.2 hm1V1))
  obtain ⟨F0, hF0, hEq, -, -⟩ := U.focus_of_nodup a hn ha
  have hF0' : U.focus a = some ⟨F0.stem, F0.terminal⟩ := hF0
  have hSo : F0.stem.ordered 0 :=
    ((F0.stem.clockOrdered_plug 0 (.leaf F0.terminal)).mp (hEq ▸ hfwd)).1
  let μ := anchoredLaw D ht F0.stem
  have : IsProbabilityMeasure μ := anchoredLaw_probability D ht F0.stem
  let sp := fun z : AnchoredOutcome D F0.stem => anchoredSpins D F0.stem F0.terminal z
  let g := fun z : AnchoredOutcome D F0.stem => G (Sites.old (sp z))
  let w := fun z : AnchoredOutcome D F0.stem => centeredDrawOverlap D p (sp z m0, sp z m1)
  let pr := fun z : AnchoredOutcome D F0.stem => anchorPredictor D ht p z.1.1

  let C := ∑ v : JointName h → Configuration D.N, ‖G v‖
  have hgm : Measurable g :=
    anchoredSpins_function_measurable D F0.stem F0.terminal (fun v => G (Sites.old v))
  have hgb (z : AnchoredOutcome D F0.stem) : ‖g z‖ ≤ C :=
    Finset.single_le_sum (f := fun v : JointName h → Configuration D.N => ‖G v‖)
      (fun v _ => norm_nonneg _) (Finset.mem_univ _)
  have hwm : Measurable w :=
    anchoredSpins_function_measurable D F0.stem F0.terminal
      (fun v => centeredDrawOverlap D p (v m0, v m1))
  have hprm : Measurable pr := (anchorPredictor_measurable D ht p).comp measurable_fst.fst
  have hgL : MemLp g 2 μ := MemLp.of_bound hgm.aestronglyMeasurable C (.of_forall hgb)
  have hrL : MemLp (fun z => w z - pr z) 2 μ :=
    MemLp.of_bound (hwm.sub hprm).aestronglyMeasurable 4 (.of_forall fun z =>
      (norm_sub_le _ _).trans ((add_le_add (centeredDrawOverlap_bound D p _)
        (anchorPredictor_bound D ht p _)).trans_eq (by norm_num)))
  have hgw : Integrable (fun z => g z * w z) μ :=
    Integrable.of_bound (hgm.mul hwm).aestronglyMeasurable (C * 2) (.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hgb z) (centeredDrawOverlap_bound D p _) (norm_nonneg _)
        ((norm_nonneg _).trans (hgb z)))
  have hgp : Integrable (fun z => g z * pr z) μ :=
    Integrable.of_bound (hgm.mul hprm).aestronglyMeasurable (C * 2) (.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hgb z) (anchorPredictor_bound D ht p _) (norm_nonneg _)
        ((norm_nonneg _).trans (hgb z)))

  have hcharge : observedCharge D ht G 0 U = ∫ z, g z * w z ∂μ := by
    have hc := observedCharge_anchored D ht G 0 F0.stem hSo F0.terminal (hEq ▸ hn)
    rw [← hEq] at hc
    rw [hc]
    apply integral_congr_ae (.of_forall fun z => ?_)
    simp only [markedFluctuation, hlive, ite_false]
    rw [hlev]
    rfl

  have hMU : ∀ z ∈ oldSet h, z ∈ U.labels := fun z hz =>
    (hex z).mpr (.inl ((mem_oldSet z).mp hz))
  have hproj : (∫ ω, jointSideAverage D x G ω * centeredSelf D p ω ∂Path.law D) =
      ∫ z, g z * pr z ∂μ := by
    have e1 := anch_eval D ht hF0' hn (oldSet h) hMU (fun v => G (Sites.old v)) (old_congr D G hG)
      (anchorPredictor D ht p) (anchorPredictor_measurable D ht p) (anchorPredictor_bound D ht p)
    rw [phi_trim D ht x hle U hfwd hn hold (a := a) trivial ha,
      phi_switch D ht x hle i _ _ (anchorPredictor_adapted D ht p) (anchorPredictor_bound D ht p),
      phi_proj D ht x hle G hG p] at e1
    calc
      _ = ∫ ω, rawPrefixRead D (comb (jointPast x.1)) G ω * centeredSelf D p ω ∂Path.law D := rfl
      _ = _ := e1
      _ = _ := integral_congr_ae (.of_forall fun z => mul_comm _ _)

  have hsize : (∫ z, g z ^ 2 ∂μ) = jointExpect D ht (jointTree x) (fun t => G t ^ 2) := by
    have e2 := anch_eval D ht hF0' hn (oldSet h) hMU (fun v => (G (Sites.old v)) ^ 2)
      (fun v v' hv => by rw [old_congr D G hG v v' hv]) (fun _ => 1) measurable_const
      (fun _ => norm_one.le)
    rw [phi_trim D ht x hle U hfwd hn hold (a := a) trivial ha, size_joint D ht x hle G hG a trivial]
      at e2
    rw [e2]
    apply integral_congr_ae (.of_forall fun z => ?_)
    simp only [one_mul]
    rfl

  have hres : (∫ z, (w z - pr z) ^ 2 ∂μ) = physicalThermalSquare D p :=
    residual_square D ht U a F0.stem F0.terminal hF0' S p Q hUe hfwd hn haQ m0 m1 hm0Q hm1Q hSep
  rw [hcharge, hproj, ← integral_sub hgw hgp, ← hsize, ← hres]
  calc
    _ = |∫ z, g z * (w z - pr z) ∂μ| := by
      congr 1
      apply integral_congr_ae (.of_forall fun z => ?_)
      ring
    _ ≤ _ := cs_abs hgL hrL

end Core

public theorem MovingFixed : SKSharp.MovingPlacement.MovingFixedStatement := by
  intro s
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x f h d hs U hU hq
  obtain ⟨i, hi⟩ := hq
  have hch := d.chart
  have hle : (List.ofFn d.v ++ [d.t]).Pairwise (· ≤ ·) := hch.1
  have hi01 : d.v i ∈ Ioo (0 : Level) 1 := (hch.2 (d.v i) (by simp)).1
  unfold MovingPlacement.charge MovingProbe.pair MovingProbe.path MovingProbe.size
  rw [← hi]
  exact core x.D f.ht.1 (d.v, d.t) hs hle i hi01 d.G d.ignores U hU.ordered hU.names
    hU.exactNames hU.oldChart hU.live hU.nodup hU.interior hi.symm

end

end SKSharp.Short.Proofs
