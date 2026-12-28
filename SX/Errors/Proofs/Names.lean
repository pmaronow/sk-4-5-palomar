module
public import SX.Errors.Statements.Current

namespace SKSharp.Errors.Proofs

private theorem flat_length {X : Type} (b : SKSharp.Heat.Placement.Observations X) :
    (b.flatMap fun z => [z.2.1, z.2.2]).length = 2 * b.length := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem comb_spine_labels {X : Type} (b : SKSharp.Heat.Placement.Observations X) :
    (SKSharp.Heat.Placement.comb b).labels =
      (↑(b.flatMap fun z => [z.2.1, z.2.2]) : Multiset X) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp [SKSharp.Heat.Placement.comb, SKSharp.Heat.Spine.labels, ih,
      SKSharp.Heat.CompactTree.forestLabels, SKSharp.Heat.CompactTree.labels,
      SKSharp.Heat.CompactTree.twig, List.flatMap_cons]

private theorem jointPast_mem {j : ℕ} (x : SKSharp.JointTimes j) (i : Fin j) (flag : Bool) :
    (Sum.inl (some i, flag) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∈
      (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) := by
  have hmem : ((x.1 i), (Sum.inl (some i, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
      (Sum.inl (some i, true) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) ∈
        SKSharp.jointPast x.1 := by
    change ((x.1 i), (Sum.inl (some i, false) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)),
      (Sum.inl (some i, true) : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j))) ∈
        List.ofFn (fun k : Fin j =>
          (x.1 k, Sum.inl (some k, false), Sum.inl (some k, true)))
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [List.mem_flatMap]
  refine ⟨_, hmem, ?_⟩
  cases flag <;> simp

private theorem tree_mem {j : ℕ} (x : SKSharp.JointTimes j) (o : SKSharp.JointName j) :
    (Sum.inl o : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∈
      (SKSharp.jointTree x).labels := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_labels]
  obtain ⟨o1, flag⟩ := o
  cases o1 with
  | none => cases flag <;> simp
  | some i =>
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (jointPast_mem x i flag)))

private theorem labels_eq {j : ℕ} (x : SKSharp.JointTimes j) :
    (SKSharp.jointTree x).labels =
      (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).val := by
  have hsub : (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).val ≤
      (SKSharp.jointTree x).labels := by
    refine (Multiset.le_iff_subset (Finset.nodup _)).mpr ?_
    intro z hz
    have hz' : z ∈ SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅ :=
      Finset.mem_val.mp hz
    rcases z with o | ⟨i, b⟩
    · exact tree_mem x o
    · have h := (SKSharp.Heat.MarkedNames.active_mark (O := SKSharp.JointName j) ∅ i b).mp hz'
      simp at h
  have hsub2 : (Finset.univ.map (Function.Embedding.inl (α := SKSharp.JointName j)
      (β := ℕ × Bool))) ⊆ SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅ := by
    intro z hz
    obtain ⟨o, -, rfl⟩ := Finset.mem_map.mp hz
    exact SKSharp.Heat.MarkedNames.active_original _ o
  have hc1 := Finset.card_le_card hsub2
  rw [Finset.card_map, Finset.card_univ] at hc1
  have hact : 2 * j + 2 ≤ (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).card := by
    have hcu : Fintype.card (SKSharp.JointName j) = (j + 1) * 2 := by
      simp [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
    omega
  have hlab : (SKSharp.jointTree x).labels.card = 2 * j + 2 := by
    unfold SKSharp.jointTree
    rw [SKSharp.Heat.Placement.comb_labels, Multiset.card_add, Multiset.coe_card, flat_length]
    have hlen : (SKSharp.jointPast x.1).length = j := by
      change (List.ofFn (fun i : Fin j =>
        (x.1 i, Sum.inl (some i, false), Sum.inl (some i, true)))).length = j
      simp
    rw [hlen]
    simp
  have hcard : Multiset.card (SKSharp.jointTree x).labels ≤
      Multiset.card (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName j) ∅).val := by
    rw [hlab]
    exact hact
  exact (Multiset.eq_of_le_of_card_le hsub hcard).symm

private theorem spine_mem {j : ℕ} (x : SKSharp.JointTimes j) (o : SKSharp.JointName j)
    (h1 : o ≠ (none, false)) (h2 : o ≠ (none, true)) :
    (Sum.inl o : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName j)) ∈
      (SKSharp.Heat.Placement.comb (SKSharp.jointPast x.1)).labels := by
  obtain ⟨o1, flag⟩ := o
  cases o1 with
  | none =>
    cases flag with
    | false => exact (h1 rfl).elim
    | true => exact (h2 rfl).elim
  | some i =>
    rw [comb_spine_labels, Multiset.mem_coe]
    exact jointPast_mem x i flag

public theorem Names : SKSharp.ErrNamesStatement := by
  intro r
  refine ⟨labels_eq r.x, ?_, ?_⟩
  · intro f g h
    refine r.ignore f g (fun o ha hb => h o ?_)
    show o ∈ (Finset.univ.erase r.a).erase r.b
    exact Finset.mem_erase.mpr ⟨hb, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩⟩
  · intro o ho
    have ho' : o ∈ (Finset.univ.erase r.a).erase r.b := ho
    obtain ⟨hb, hmid⟩ := Finset.mem_erase.mp ho'
    have ha : o ≠ r.a := (Finset.mem_erase.mp hmid).1
    exact spine_mem r.x o ha hb

end SKSharp.Errors.Proofs
