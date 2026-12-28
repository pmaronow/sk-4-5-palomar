module
public import SX.Expand.Statements.PhysicalBase

namespace SKSharp.Expand.Proofs

private abbrev JName (j : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)

private def combList {j : ℕ} (x : SKSharp.JointTimes j) : List (JName j) :=
  (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none, false), Sum.inl (none, true)]

private theorem past_mem_form {j : ℕ} (x : SKSharp.JointTimes j) (a : JName j)
    (h : a ∈ (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp h
  unfold SKSharp.jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem past_nodup {j : ℕ} (x : SKSharp.JointTimes j) :
    ((SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold SKSharp.jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold SKSharp.jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem combList_nodup {j : ℕ} (x : SKSharp.JointTimes j) : (combList x).Nodup := by
  unfold combList
  rw [List.nodup_append']
  refine ⟨past_nodup x, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := past_mem_form x a ha
  simp at hb

private theorem combList_mem {j : ℕ} (x : SKSharp.JointTimes j) (a : JName j) :
    a ∈ combList x ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro h
    unfold combList at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, c, rfl⟩ := past_mem_form x a h
      exact ⟨_, rfl⟩
    · simp at h
      rcases h with rfl | rfl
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
      have hz : (x.1 i, Sum.inl (some i, false), Sum.inl (some i, true)) ∈
          SKSharp.jointPast x.1 := by
        unfold SKSharp.jointPast
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem empty_mem_iff {O : Type} [Fintype O] (a : SKSharp.Heat.MarkedNames.Name O) :
    a ∈ (SKSharp.Heat.Sites.emptyNames O).val ↔ ∃ o, a = Sum.inl o := by
  rcases a with o | ⟨i, c⟩
  · exact ⟨fun _ => ⟨o, rfl⟩,
      fun _ => Finset.mem_val.mpr (SKSharp.Heat.MarkedNames.active_original _ o)⟩
  · constructor
    · intro h
      have hm := (SKSharp.Heat.MarkedNames.active_mark (O := O) ∅ i c).mp (Finset.mem_val.mp h)
      simp at hm
    · rintro ⟨o, h⟩
      cases h

public theorem PhysicalLabels : SKSharp.ExpPhysLabelsStatement := by
  unfold SKSharp.ExpPhysLabelsStatement
  intro j x
  have hlab : (SKSharp.jointTree x).labels = ((combList x : List (JName j)) : Multiset (JName j)) := by
    unfold SKSharp.jointTree combList
    rw [SKSharp.Heat.Placement.comb_labels]
    rfl
  rw [hlab]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (combList_nodup x))
    (SKSharp.Heat.Sites.emptyNames (SKSharp.JointName j)).nodup).2 ?_
  intro a
  rw [Multiset.mem_coe, combList_mem, empty_mem_iff]

end SKSharp.Expand.Proofs
