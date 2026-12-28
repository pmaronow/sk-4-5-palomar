module
public import SX.Move.Statements.Orders

namespace SKSharp.Move.Proofs

open SKUpper SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites

private theorem flat_rename_list {X Y : Type} (f : X → Y) (B : Observations X) :
    (renameObservations f B).flatMap (fun z => [z.2.1, z.2.2]) =
      (B.flatMap (fun z => [z.2.1, z.2.2])).map f := by
  induction B with
  | nil => simp [renameObservations]
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    have h := ih
    simp only [renameObservations] at h ⊢
    simp [h]

private theorem map_mem_inl {P : Type} [Fintype P] {y : Name P}
    (hy : y ∈ (active (O := P) ∅).val) : ∃ z : P, y = Sum.inl z := by
  rcases y with z | ⟨i, b⟩
  · exact ⟨z, rfl⟩
  · exact absurd ((active_mark (O := P) ∅ i b).mp (Finset.mem_val.mp hy)) (by simp)

private theorem coe_pair {α : Type} (x y : α) : (↑[x, y] : Multiset α) = x ::ₘ y ::ₘ 0 := rfl

private theorem augmented_labels (P : Type) (a b : P) (B : Observations (Name P)) (p q : Level) :
    (combTree (.inl (jointInclusion P a)) (.inl (jointInclusion P b)) q (jointAugment B p)).labels =
      Multiset.map (renameObserved (jointInclusion P))
        (combTree (.inl a) (.inl b) p B).labels +
        ((.inl (.inr false) : Name (P ⊕ Bool)) ::ₘ (.inl (.inr true) : Name (P ⊕ Bool)) ::ₘ 0) := by
  rw [comb_labels, comb_labels]
  unfold jointAugment
  rw [List.flatMap_append, flat_rename_list]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, renameObserved_inl,
    Multiset.map_add, Multiset.map_cons, Multiset.map_zero]
  rw [← Multiset.coe_add, ← Multiset.map_coe, coe_pair]
  abel

private theorem final_eq (P : Type) [Fintype P] :
    Multiset.map (renameObserved (jointInclusion P)) (active (O := P) ∅).val +
      ((.inl (.inr false) : Name (P ⊕ Bool)) ::ₘ (.inl (.inr true) : Name (P ⊕ Bool)) ::ₘ 0) =
    (active (O := P ⊕ Bool) ∅).val := by
  have hinj : Function.Injective (renameObserved (jointInclusion P)) :=
    renameObserved_injective (jointInclusion P).injective
  rw [add_comm, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
  have hL : (((.inl (.inr false) : Name (P ⊕ Bool)) ::ₘ (.inl (.inr true) : Name (P ⊕ Bool)) ::ₘ
      Multiset.map (renameObserved (jointInclusion P)) (active (O := P) ∅).val)).Nodup := by
    refine Multiset.nodup_cons.mpr ⟨?_, Multiset.nodup_cons.mpr ⟨?_, Multiset.Nodup.map hinj (Finset.nodup _)⟩⟩
    · intro h
      rcases Multiset.mem_cons.mp h with h | h
      · exact Bool.false_ne_true (Sum.inr.inj (Sum.inl.inj h))
      · obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp h
        obtain ⟨z, rfl⟩ := map_mem_inl hy
        simp [renameObserved, jointInclusion] at hfy
    · intro h
      obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp h
      obtain ⟨z, rfl⟩ := map_mem_inl hy
      simp [renameObserved, jointInclusion] at hfy
  refine (Multiset.Nodup.ext hL (Finset.nodup _)).2 ?_
  intro x
  simp only [Multiset.mem_cons, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
    · exact active_original _ _
    · exact active_original _ _
    · obtain ⟨z, rfl⟩ := map_mem_inl hy
      exact active_original _ _
  · intro hx
    rcases x with w | ⟨i, c⟩
    · rcases w with z | c
      · exact Or.inr (Or.inr ⟨Sum.inl z, active_original _ _, rfl⟩)
      · cases c
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · exact absurd ((active_mark (O := P ⊕ Bool) ∅ i c).mp hx) (by simp)

public theorem AugmentLabels : SKSharp.MoveAugmentLabelsStatement := by
  intro P _ a b B p hB
  dsimp only
  intro q
  rw [augmented_labels, hB]
  exact final_eq P

end SKSharp.Move.Proofs
