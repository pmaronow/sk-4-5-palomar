module
public import SpineContract
public import SitesSupport

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

open Deletion Sites

variable {X : Type}

mutual

  def Reduced : CompactTree X → Prop
    | .leaf A => A≠0
    | .fork _ ts => 2≤ts.length ∧ ReducedForest ts
  def ReducedForest : CompactForest X → Prop
    | .nil => True
    | .cons T ts => Reduced T ∧ ReducedForest ts
end

structure TrimFacts (a : ClockLevel) (keep : X → Prop) (T U : CompactTree X) : Prop where
  labels : U.labels=T.labels.filter keep
  levels : U.forkNodes ⊆ T.forkNodes
  ordered : U.orderedForks
  before : Before a T → Before a U
  reduced : U.Reduced

structure TrimForestFacts (a : ClockLevel) (keep : X → Prop) (T U : CompactForest X) : Prop where
  labels : forestLabels U=(forestLabels T).filter keep
  levels : forestForkNodes U ⊆ forestForkNodes T
  ordered : orderedForest a U
  reduced : ReducedForest U

mutual
  theorem reduced_labels_ne_zero {T : CompactTree X} (h : T.Reduced) : T.labels≠0 := by
    cases T with
    | leaf A => exact h
    | fork q ts =>
      cases ts with
      | nil => exact False.elim (by have hh:=h.1; simp [CompactForest.length] at hh)
      | cons t ts =>
        intro he
        change t.labels+forestLabels ts=0 at he
        have hc := congrArg Multiset.card he
        simp only [Multiset.card_add,Multiset.card_zero] at hc
        exact reduced_labels_ne_zero h.2.1 (Multiset.card_eq_zero.mp (by omega))
  termination_by structural T
end

theorem reducedForest_length_le_card {T : CompactForest X} (h : ReducedForest T) : T.length≤(forestLabels T).card := by
  induction T using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact le_rfl
  | cons t ts _ ih =>
    have h₁ : 1≤t.labels.card := Nat.one_le_iff_ne_zero.mpr (fun hz => reduced_labels_ne_zero h.1 (Multiset.card_eq_zero.mp hz))
    exact calc
      _ = 1+ts.length := rfl
      _ ≤ t.labels.card+(forestLabels ts).card := Nat.add_le_add h₁ (ih h.2)
      _ = _ := (Multiset.card_add ..).symm

theorem reduced_singleton {T : CompactTree X} (h : T.Reduced) (x : X) (hl : T.labels={x}) : T=twig x := by
  cases T with
  | leaf A => exact congrArg CompactTree.leaf hl
  | fork q ts =>
    have hc := reducedForest_length_le_card h.2
    rw [show forestLabels ts={x} from hl,Multiset.card_singleton] at hc
    have hn := h.1
    omega

lemma Before.trans {a b : ClockLevel} {T : CompactTree X} (h : Before b T) (hab : a<b) : Before a T :=
  fun q cs he => hab.trans (h q cs he)

set_option maxHeartbeats 900000 in
mutual
  theorem trimKeep_facts (keep : X → Prop) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks)
      (U : CompactTree X) (h : T.trimKeep keep=some U) : TrimFacts a keep T U := by
    cases T with
    | leaf M =>
      change (if M.filter keep=0 then none else some (CompactTree.leaf (M.filter keep))) = some U at h
      split at h
      · contradiction
      · next hM =>
        cases h
        exact ⟨rfl,le_rfl,trivial,by rintro _ _ _ ⟨⟩,hM⟩
    | fork p ts =>
      rw [trim_fork] at h
      have ht := trimKeepForest_facts keep p ts ho
      cases he : ts.trimKeep keep with
      | nil => rw [he,contract] at h; contradiction
      | cons V vs =>
        cases vs with
        | nil =>
          rw [he,contract] at h
          cases h
          rw [he] at ht
          refine ⟨?_,?_,ht.ordered.2.1,fun ha => Before.trans ht.ordered.1 (ha p ts rfl),ht.reduced.1⟩
          · change U.labels=(forestLabels ts).filter keep
            simpa only [forestLabels,add_zero] using ht.labels
          · have h' := ht.levels.trans (Finset.subset_insert p (forestForkNodes ts))
            exact (Finset.subset_union_left.trans h')
        | cons W ws =>
          rw [he,contract] at h
          cases h
          rw [he] at ht
          exact ⟨ht.labels,Finset.insert_subset_insert p ht.levels,ht.ordered,
            by rintro ha _ _ ⟨⟩; exact ha p ts rfl,⟨by simp [CompactForest.length]; omega,ht.reduced⟩⟩
  termination_by structural T

  theorem trimKeepForest_facts (keep : X → Prop) (a : ClockLevel) (T : CompactForest X) (ho : orderedForest a T) :
      TrimForestFacts a keep T (T.trimKeep keep) := by
    cases T with
    | nil => exact ⟨rfl,le_rfl,trivial,trivial⟩
    | cons T ts =>
      rw [CompactForest.trimKeep]
      have iht := trimKeepForest_facts keep a ts ho.2.2
      cases he : T.trimKeep keep with
      | none =>
        refine ⟨?_,iht.levels.trans Finset.subset_union_right,iht.ordered,iht.reduced⟩
        rw [forestLabels,Multiset.filter_add,← iht.labels,trimKeep_none_label_filter keep T he,zero_add]
      | some U =>
        have hu := trimKeep_facts keep a T ho.2.1 U he
        exact ⟨by simp only [forestLabels,Multiset.filter_add,hu.labels,iht.labels],
          Finset.union_subset_union hu.levels iht.levels,
          ⟨hu.before ho.1,hu.ordered,iht.ordered⟩,⟨hu.reduced,iht.reduced⟩⟩
  termination_by structural T

  theorem trimKeep_none_label_filter (keep : X → Prop) (T : CompactTree X) (h : T.trimKeep keep=none) :
      T.labels.filter keep=0 := by
    cases T with
    | leaf M =>
      change (if M.filter keep=0 then none else some (CompactTree.leaf (M.filter keep))) = none at h
      split at h
      · assumption
      · contradiction
    | fork p ts =>
      rw [trim_fork] at h
      cases he : ts.trimKeep keep with
      | nil => exact trimKeepForest_empty_label_filter keep ts he
      | cons t ts => cases ts <;> simp [he,contract] at h
  termination_by structural T

  theorem trimKeepForest_empty_label_filter (keep : X → Prop) (T : CompactForest X) (h : T.trimKeep keep=.nil) :
      (forestLabels T).filter keep=0 := by
    cases T with
    | nil => rfl
    | cons T ts =>
      unfold CompactForest.trimKeep at h
      cases he : T.trimKeep keep with
      | none =>
        simp only [he] at h
        rw [forestLabels,Multiset.filter_add,trimKeep_none_label_filter keep T he,
          trimKeepForest_empty_label_filter keep ts h,zero_add]
      | some U => rw [he] at h; contradiction
  termination_by structural T
end

end
end SKSharp.Heat.CompactTree
