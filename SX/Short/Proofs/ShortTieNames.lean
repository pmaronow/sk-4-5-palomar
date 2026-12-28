module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open SKSharp SKSharp.Heat.MarkedNames SKSharp.Heat.Placement
open scoped Classical

private abbrev Nm (j : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)

private def pastLabels {j : ℕ} (x : SKSharp.JointTimes j) : List (Nm j) :=
  (SKSharp.jointPast x.1).flatMap fun z => [z.2.1, z.2.2]

private theorem mem_pastLabels {j : ℕ} (x : SKSharp.JointTimes j) (a : Nm j) :
    a ∈ pastLabels x ↔
      ∃ i : Fin j, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold pastLabels SKSharp.jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem nodup_pastLabels {j : ℕ} (x : SKSharp.JointTimes j) :
    (pastLabels x).Nodup := by
  unfold pastLabels SKSharp.jointPast
  refine List.nodup_flatMap.mpr ⟨fun z hz => ?_, ?_⟩
  · rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hik)

private theorem nodup_labels {j : ℕ} (x : SKSharp.JointTimes j) :
    (pastLabels x ++ [Sum.inl (none, false), Sum.inl (none, true)]).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_pastLabels x, by simp, ?_⟩
  intro a ha b hb
  obtain ⟨i, hi⟩ := (mem_pastLabels x a).mp ha
  simp at hb
  rintro rfl
  rcases hi with rfl | rfl <;> rcases hb with h | h <;> simp at h

private theorem mem_labels_iff {j : ℕ} (x : SKSharp.JointTimes j) (a : Nm j) :
    a ∈ pastLabels x ++ [Sum.inl (none, false), Sum.inl (none, true)] ↔
      a ∈ (active ∅ : Finset (Nm j)) := by
  rcases a with o | ⟨k, β⟩
  · refine iff_of_true ?_ (active_original _ _)
    obtain ⟨o1, β⟩ := o
    cases o1 with
    | none => exact List.mem_append.mpr (Or.inr (by simp))
    | some i =>
      exact List.mem_append.mpr (Or.inl ((mem_pastLabels x (Sum.inl (some i, β))).mpr
        ⟨i, by cases β <;> simp⟩))
  · refine iff_of_false ?_ ?_
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi⟩ := (mem_pastLabels x _).mp h
        rcases hi with hi | hi <;> cases hi
      · simp at h
    · intro h
      have h' := (active_mark (O := SKSharp.JointName j) (∅ : Finset ℕ) k β).mp h
      simp at h'

private theorem coe_append_pair {α : Type} (L : List α) (a b : α) :
    (↑L : Multiset α) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
  rw [← Multiset.coe_add]
  try rfl

private theorem pastFst {j : ℕ} (x : SKSharp.JointTimes j) :
    (SKSharp.jointPast x.1).map Prod.fst = List.ofFn x.1 := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem strict_joint {j : ℕ} (x : SKSharp.JointTimes j)
    (hpair : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·))
    (hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], 0 < p) :
    StrictAt 0 (SKSharp.jointTree x) := by
  unfold SKSharp.jointTree
  rw [comb_order, pastFst]
  exact List.pairwise_cons.mpr ⟨fun p hp => hpos p hp, hpair⟩

private theorem labels_joint {j : ℕ} (x : SKSharp.JointTimes j) :
    (SKSharp.jointTree x).labels = (active ∅).val := by
  unfold SKSharp.jointTree
  rw [comb_labels, coe_append_pair]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_labels x))
    (active ∅).nodup).mpr fun a => ?_
  rw [Multiset.mem_coe, Finset.mem_val]
  exact mem_labels_iff x a

public theorem ShortTieNames : SKSharp.ShortTieNamesStatement := by
  unfold SKSharp.ShortTieNamesStatement SKSharp.ShortTieNamed
  intro D j x hx
  obtain ⟨hpair, hsupp⟩ := hx
  have hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], 0 < p := fun p hp => (hsupp p hp).1.1
  exact ⟨strict_joint x hpair hpos, labels_joint x, (hsupp x.2 (by simp)).1.2⟩

end SKSharp.Short.Proofs
