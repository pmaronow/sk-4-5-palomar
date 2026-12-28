module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites

private theorem disj_pair {α : Type} (a b c d : α) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c)
    (h4 : b ≠ d) : List.Disjoint [a, b] [c, d] := by
  intro z hz1 hz2
  simp at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> simp_all

private theorem extend_injective (j : ℕ) : Function.Injective (shortTieExtend (j := j)) := by
  have hne : ∀ i : Fin j, Fin.castSucc i ≠ Fin.last j := fun i => Fin.castSucc_ne_last i
  have hne' : ∀ i : Fin j, Fin.last j ≠ Fin.castSucc i := fun i => (Fin.castSucc_ne_last i).symm
  rintro (⟨_ | i, b⟩ | b) (⟨_ | i', b'⟩ | b') h <;>
    simp_all [shortTieExtend, shortTieEarlier]

private theorem extend_surjective (j : ℕ) : Function.Surjective (shortTieExtend (j := j)) := by
  rintro ⟨_ | i, b⟩
  · exact ⟨Sum.inl (none, b), by simp [shortTieExtend, shortTieEarlier]⟩
  · by_cases hi : i = Fin.last j
    · exact ⟨Sum.inr b, by simp [shortTieExtend, hi]⟩
    · exact ⟨Sum.inl (some (i.castPred hi), b), by
        simp [shortTieExtend, shortTieEarlier, Fin.castSucc_castPred]⟩

private theorem extend_bijective (j : ℕ) : Function.Bijective (shortTieExtend (j := j)) :=
  ⟨extend_injective j, extend_surjective j⟩

private theorem ofFn_split {α : Type} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  rw [List.ofFn_succ', List.concat_eq_append]

private theorem ofFn_append {j : ℕ} (x : JointTimes j) :
    List.ofFn (shortTieAppend x) = List.ofFn x.1 ++ [x.2] := by
  rw [ofFn_split]
  simp [shortTieAppend]

private def augList {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level) :
    List (SKUpper.Level × Name (JointName j ⊕ Bool) × Name (JointName j ⊕ Bool)) :=
  List.ofFn (fun i : Fin j => (u i, (Sum.inl (Sum.inl (some i, false)) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inl (some i, true)) : Name (JointName j ⊕ Bool)))) ++
    [(p, (Sum.inl (Sum.inr false) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inr true) : Name (JointName j ⊕ Bool)))]

private theorem augment_eq {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level) :
    jointAugment (jointPast u) p = augList u p := by
  simp [jointAugment, jointPast, augList, renameObservations, renameObserved, jointInclusion,
    List.map_ofFn, Function.comp_def]

private theorem rename_augment {j : ℕ} (x : JointTimes j) :
    renameObservations (renameObserved (shortTieExtend (j := j))) (augList x.1 x.2) =
      jointPast (shortTieAppend x) := by
  unfold jointPast
  rw [ofFn_split]
  simp [augList, renameObservations, renameObserved, shortTieExtend, shortTieEarlier,
    shortTieAppend, List.map_ofFn, Function.comp_def]

private theorem strict_augList {j : ℕ} (u : Fin j → SKUpper.Level) (p q : SKUpper.Level)
    (hs : (List.ofFn u ++ [p]).Pairwise (· < ·))
    (hpos : ∀ c ∈ List.ofFn u ++ [p], (0 : SKUpper.Level) < c) (hq : p < q) :
    StrictAt 0 (combTree (Sum.inl (Sum.inl (none, false)) : Name (JointName j ⊕ Bool))
      (Sum.inl (Sum.inl (none, true)) : Name (JointName j ⊕ Bool)) q (augList u p)) := by
  rw [comb_order]
  have hfst : (augList u p).map Prod.fst = List.ofFn u ++ [p] := by
    unfold augList
    simp [List.map_ofFn, Function.comp_def]
  rw [hfst]
  refine List.pairwise_cons.mpr ⟨fun c hc => ?_,
    List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact hpos c hc
    · rw [List.mem_singleton.mp hc]
      exact lt_trans (hpos p (List.mem_append.mpr (Or.inr (List.mem_singleton_self p)))) hq
  · rw [List.mem_singleton.mp hb]
    rcases List.mem_append.mp ha with ha | ha
    · exact lt_trans ((List.pairwise_append.mp hs).2.2 a ha p (List.mem_singleton_self p)) hq
    · rw [List.mem_singleton.mp ha]
      exact hq

private def labList {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level) :
    List (Name (JointName j ⊕ Bool)) :=
  (augList u p).flatMap (fun z => [z.2.1, z.2.2]) ++
    [(Sum.inl (Sum.inl (none, false)) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inl (none, true)) : Name (JointName j ⊕ Bool))]

private theorem flat_form {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level)
    (a : Name (JointName j ⊕ Bool))
    (ha : a ∈ (augList u p).flatMap (fun z => [z.2.1, z.2.2])) :
    (∃ i b, a = Sum.inl (Sum.inl (some i, b))) ∨ (∃ b, a = Sum.inl (Sum.inr b)) := by
  obtain ⟨e, he, hae⟩ := List.mem_flatMap.mp ha
  unfold augList at he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp he
    simp at hae
    rcases hae with rfl | rfl
    · exact Or.inl ⟨i, false, rfl⟩
    · exact Or.inl ⟨i, true, rfl⟩
  · rw [List.mem_singleton.mp he] at hae
    simp at hae
    rcases hae with rfl | rfl
    · exact Or.inr ⟨false, rfl⟩
    · exact Or.inr ⟨true, rfl⟩

private theorem flat_nodup {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level) :
    ((augList u p).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro z hz
    have hne : z.2.1 ≠ z.2.2 := by
      unfold augList at hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hz
        simp
      · rw [List.mem_singleton.mp hz]
        simp
    simp [hne]
  · unfold augList
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
    · rw [List.pairwise_ofFn]
      intro i k hik
      have hne : i ≠ k := ne_of_lt hik
      simp only [Function.onFun]
      refine disj_pair _ _ _ _ ?_ ?_ ?_ ?_ <;> simp [hne]
    · intro a ha b hb
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
      rw [List.mem_singleton.mp hb]
      simp only [Function.onFun]
      refine disj_pair _ _ _ _ ?_ ?_ ?_ ?_ <;> simp

private theorem labList_nodup {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level) :
    (labList u p).Nodup := by
  unfold labList
  show List.Pairwise (· ≠ ·) _
  refine List.pairwise_append.mpr ⟨flat_nodup u p, by simp, fun a ha b hb => ?_⟩
  rcases flat_form u p a ha with ⟨i, c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp at hb <;> rcases hb with rfl | rfl <;> simp

private theorem labList_inl {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level)
    (a : Name (JointName j ⊕ Bool)) (ha : a ∈ labList u p) : ∃ o, a = Sum.inl o := by
  unfold labList at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases flat_form u p a ha with ⟨i, c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨Sum.inl (some i, c), rfl⟩
    · exact ⟨Sum.inr c, rfl⟩
  · simp at ha
    rcases ha with rfl | rfl
    · exact ⟨Sum.inl (none, false), rfl⟩
    · exact ⟨Sum.inl (none, true), rfl⟩

private theorem labList_mem {j : ℕ} (u : Fin j → SKUpper.Level) (p : SKUpper.Level)
    (o : JointName j ⊕ Bool) : (Sum.inl o : Name (JointName j ⊕ Bool)) ∈ labList u p := by
  unfold labList
  rcases o with ⟨_ | i, c⟩ | c
  · refine List.mem_append.mpr (Or.inr ?_)
    cases c <;> simp
  · refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_flatMap.mpr ⟨(u i, Sum.inl (Sum.inl (some i, false)),
      Sum.inl (Sum.inl (some i, true))), ?_, ?_⟩
    · unfold augList
      exact List.mem_append.mpr (Or.inl ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩))
    · cases c <;> simp
  · refine List.mem_append.mpr (Or.inl ?_)
    refine List.mem_flatMap.mpr ⟨(p, Sum.inl (Sum.inr false), Sum.inl (Sum.inr true)), ?_, ?_⟩
    · unfold augList
      exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
    · cases c <;> simp

private theorem labels_aug {j : ℕ} (u : Fin j → SKUpper.Level) (p q : SKUpper.Level) :
    (combTree (Sum.inl (Sum.inl (none, false)) : Name (JointName j ⊕ Bool))
      (Sum.inl (Sum.inl (none, true)) : Name (JointName j ⊕ Bool)) q (augList u p)).labels =
      (active ∅).val := by
  have hconv : ∀ (L : List (Name (JointName j ⊕ Bool))) (a b : Name (JointName j ⊕ Bool)),
      (↑L : Multiset (Name (JointName j ⊕ Bool))) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
    intro L a b
    show (↑L : Multiset (Name (JointName j ⊕ Bool))) + ↑[a, b] = ↑(L ++ [a, b])
    rw [Multiset.coe_add]
  rw [comb_labels, hconv]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (labList_nodup u p))
    (Finset.nodup _)).mpr ?_
  intro a
  rw [Multiset.mem_coe, Finset.mem_val]
  constructor
  · intro ha
    obtain ⟨o, rfl⟩ := labList_inl u p a ha
    exact active_original ∅ o
  · intro ha
    obtain ⟨o, rfl⟩ : ∃ o, Sum.inl o = a := by simpa [active] using ha
    exact labList_mem u p o

private theorem continuation_mem {D : Trial} {j : ℕ} (x : JointTimes j) (v : SKUpper.Level)
    (hs : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·))
    (hmem : ∀ c ∈ List.ofFn x.1 ++ [x.2], c ∈ Set.Ioo (0 : SKUpper.Level) 1 ∩ freeSupport D)
    (hxv : x.2 < v) (hv1 : v < 1) :
    (shortTieAppend x, v) ∈ jointContinuation D j (· < ·) ∧
      (shortTieAppend x, v) ∈ jointContinuation D j (· ≤ ·) := by
  have hlist : List.ofFn (shortTieAppend x) = List.ofFn x.1 ++ [x.2] := ofFn_append x
  have hl : shortTieAppend x (Fin.last j) = x.2 := by simp [shortTieAppend]
  constructor
  · simp only [jointContinuation, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, hv1⟩
    · rw [hlist]
      exact hs
    · rw [hlist]
      exact hmem
    · rw [hl]
      exact le_of_lt hxv
  · simp only [jointContinuation, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, hv1⟩
    · rw [hlist]
      exact List.Pairwise.imp (fun h => le_of_lt h) hs
    · rw [hlist]
      exact hmem
    · rw [hl]
      exact le_of_lt hxv

private theorem earlier_ne {j : ℕ} {o : JointName j} (h1 : o ≠ (none, false))
    (h2 : o ≠ (none, true)) :
    shortTieEarlier o ≠ (none, false) ∧ shortTieEarlier o ≠ (none, true) := by
  rcases o with ⟨_ | i, c⟩
  · cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
  · cases c <;> simp [shortTieEarlier]

private theorem child_ignores {D : Trial} {j : ℕ} (G : JointTest j D.N) (p : SKUpper.Level)
    (W : ℝ) (hG : shortTieIgnores D G) : shortTieIgnores D (shortTieChild D G p W) := by
  unfold shortTieIgnores IgnoresMovingPair at hG ⊢
  intro z z' hz
  have hGe := hG (z ∘ shortTieEarlier) (z' ∘ shortTieEarlier) (fun o ho1 ho2 =>
    hz (shortTieEarlier o) (earlier_ne ho1 ho2).1 (earlier_ne ho1 ho2).2)
  have hl1 : z (some (Fin.last j), false) = z' (some (Fin.last j), false) :=
    hz _ (by simp) (by simp)
  have hl2 : z (some (Fin.last j), true) = z' (some (Fin.last j), true) :=
    hz _ (by simp) (by simp)
  simp only [shortTieChild]
  rw [hGe, hl1, hl2]

private theorem inj_eq {D : Trial} {j : ℕ} (G : JointTest j D.N) (p : SKUpper.Level) (W : ℝ)
    (hW : W ≠ 0) (w : JointName (j + 1) → Configuration D.N) :
    shortTieInjected D G p (w ∘ shortTieExtend (j := j)) = W * shortTieChild D G p W w := by
  show G (w ∘ shortTieEarlier) *
      centeredDrawOverlap D p (w (some (Fin.last j), false), w (some (Fin.last j), true)) =
    W * (G (w ∘ shortTieEarlier) *
      centeredDrawOverlap D p (w (some (Fin.last j), false), w (some (Fin.last j), true)) / W)
  field_simp

public theorem ShortTieAttach : SKSharp.ShortTieAttachStatement := by
  unfold SKSharp.ShortTieAttachStatement
  intro D j x hx v hxv hv1
  dsimp only
  have hdom := hx
  simp only [jointDomain, Set.mem_ofPred_eq] at hdom
  obtain ⟨hs, hmem⟩ := hdom
  have hpos : ∀ c ∈ List.ofFn x.1 ++ [x.2], (0 : SKUpper.Level) < c :=
    fun c hc => (hmem c hc).1.1
  obtain ⟨hc1, hc2⟩ := continuation_mem x v hs hmem hxv hv1
  refine ⟨extend_bijective j, ?_, ?_, ?_, hc1, hc2, ?_, ?_⟩
  · rw [augment_eq]
    exact rename_augment x
  · rw [augment_eq]
    exact strict_augList x.1 x.2 v hs hpos hxv
  · rw [augment_eq]
    exact labels_aug x.1 x.2 v
  · simpa [shortTieAppend] using hxv
  · intro G hG W hW
    exact ⟨child_ignores G x.2 W hG, fun w => inj_eq G x.2 W hW.ne' w⟩

end SKSharp.Short.Proofs
