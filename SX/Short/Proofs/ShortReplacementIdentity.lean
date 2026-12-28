module
public import SX.Short.Statements.Charges
public import SX.Short.Proofs.ShortTieRename
public import KPlacementRectangleWeight

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Scalar SKSharp.Cavity CompactShape

private theorem adm_add {X : Type} {f g : CompactTree X → ℝ} (hf : Admissible f)
    (hg : Admissible g) : Admissible (fun U => f U + g U) := by
  obtain ⟨C, hC, hfC⟩ := hf.bdd
  obtain ⟨E, hE, hgE⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).add (hg.meas t), C + E, add_nonneg hC hE,
    fun t => (norm_add_le _ _).trans (add_le_add (hfC t) (hgE t))⟩

private theorem adm_sub {X : Type} {f g : CompactTree X → ℝ} (hf : Admissible f)
    (hg : Admissible g) : Admissible (fun U => f U - g U) := by
  obtain ⟨C, hC, hfC⟩ := hf.bdd
  obtain ⟨E, hE, hgE⟩ := hg.bdd
  exact ⟨fun t => (hf.meas t).sub (hg.meas t), C + E, add_nonneg hC hE,
    fun t => (norm_sub_le _ _).trans (add_le_add (hfC t) (hgE t))⟩

private theorem run_add {X : Type} {f g : CompactTree X → ℝ} (hf : Admissible f)
    (hg : Admissible g) (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (a : ClockLevel)
    (xs : List X) (T : CompactTree X) :
    T.run (.ofFree s ν) a xs (fun U => f U + g U) =
      T.run (.ofFree s ν) a xs f + T.run (.ofFree s ν) a xs g := by
  have h := Admissible.run_sub (adm_add hf hg) hg s ν a xs T
  have e : (fun u => (f u + g u) - g u) = f := funext fun u => by ring
  rw [e] at h
  linarith

private theorem shortClass_measurable {h : ℕ} (t : JointTimes h) (c : ShortLocation) :
    MeasurableSet {z : Level | shortClass t z = c} := by
  let _ : MeasurableSpace ShortLocation := ⊤
  have hm : Measurable (shortClass t) := by
    unfold shortClass
    refine Measurable.ite (measurableSet_singleton t.2) measurable_const ?_
    refine Measurable.ite ?_ measurable_const ?_
    · exact (List.finite_toSet (List.ofFn t.1)).measurableSet
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  show MeasurableSet (shortClass t ⁻¹' {c})
  exact hm (MeasurableSpace.measurableSet_top)

private theorem gate_adm {X : Type} {h : ℕ} (t : JointTimes h) (x y : X) (c : ShortLocation)
    {g : CompactTree X → ℝ} (hg : Admissible g) :
    Admissible (fun U => if shortClass t (U.sharedLevel x y) = c then g U else 0) := by
  constructor
  · intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    have hy : Measurable (fun q : clocks S => (CompactShape.realize S q).sharedLevel x y) :=
      (continuous_sharedLevel x y S).measurable
    exact Measurable.ite (hy (shortClass_measurable t c)) (hg.meas S) measurable_const
  · obtain ⟨C, hC, hb⟩ := hg.bdd
    refine ⟨C, hC, fun U => ?_⟩
    split_ifs
    · exact hb U
    · simpa using hC

private theorem run_split {X : Type} {h : ℕ} (t : JointTimes h) (x y : X)
    {g : CompactTree X → ℝ} (hg : Admissible g)
    (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] (a : ClockLevel)
    (xs : List X) (T : CompactTree X) :
    let F := fun c : ShortLocation => T.run (.ofFree s ν) a xs
      (fun U => if shortClass t (U.sharedLevel x y) = c then g U else 0)
    F .prescribed + F .freshBefore + F .added + F .after = T.run (.ofFree s ν) a xs g := by
  intro F
  let k := fun (c : ShortLocation) (U : CompactTree X) =>
    if shortClass t (U.sharedLevel x y) = c then g U else 0
  have hk : ∀ c, Admissible (k c) := fun c => gate_adm t x y c hg
  have e : g = fun U => ((k .prescribed U + k .freshBefore U) + k .added U) + k .after U := by
    funext U
    simp only [k]
    cases shortClass t (U.sharedLevel x y) <;> simp
  rw [e, run_add (adm_add (adm_add (hk _) (hk _)) (hk _)) (hk _),
    run_add (adm_add (hk _) (hk _)) (hk _), run_add (hk _) (hk _)]

private lemma combMark_le_of_mem {A : Finset ℕ} {l : ℕ} (hl : l ∈ A) : combMark A ≤ l := by
  have hA0 : A.Nonempty := ⟨l, hl⟩
  simp only [combMark, hA0, dite_true]
  exact Finset.min'_le _ _ hl

private lemma combMark_erase_lt {A : Finset ℕ} (hA : A.card = 2) :
    combMark A < combMark (A.erase (combMark A)) := by
  have hi : combMark A ∈ A := combMark_mem (Finset.card_pos.mp (by omega))
  have hne' : (A.erase (combMark A)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hA]; norm_num)
  have hl : combMark (A.erase (combMark A)) ∈ A :=
    Finset.mem_of_mem_erase (combMark_mem hne')
  exact lt_of_le_of_ne (combMark_le_of_mem hl) (combMark_pair hA).1

private lemma pool_congr_aux {K : Finset ℕ} {j : ℕ} {f g : Finset ℕ → ℝ}
    (h : ∀ A ∈ K.powersetCard j, f A = g A) : poolAverage K j f = poolAverage K j g := by
  unfold poolAverage
  rw [Finset.sum_congr rfl h]

private lemma pool_smul_aux (K : Finset ℕ) (j : ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    poolAverage K j (fun A => c * f A) = c * poolAverage K j f := by
  unfold poolAverage
  rw [← Finset.mul_sum]
  ring

private lemma pool_add_const (K : Finset ℕ) {j : ℕ} (hj : j ≤ K.card) (f : Finset ℕ → ℝ)
    (c : ℝ) : poolAverage K j (fun A => c + f A) = c + poolAverage K j f := by
  have hpos : (K.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  unfold poolAverage
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
    mul_add]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private theorem pastFst {j : ℕ} (x : JointTimes j) :
    (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
  unfold jointPast
  rw [List.map_ofFn]
  rfl

private theorem strict_joint {j : ℕ} (x : JointTimes j)
    (hpair : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·))
    (hpos : ∀ p ∈ List.ofFn x.1 ++ [x.2], 0 < p) :
    StrictAt 0 (jointTree x) := by
  unfold jointTree
  rw [comb_order, pastFst]
  exact List.pairwise_cons.mpr ⟨fun p hp => hpos p hp, hpair⟩

private abbrev Nm (j : ℕ) := Name (JointName j)

private def pastLabels {j : ℕ} (x : JointTimes j) : List (Nm j) :=
  (jointPast x.1).flatMap fun z => [z.2.1, z.2.2]

private theorem mem_pastLabels {j : ℕ} (x : JointTimes j) (a : Nm j) :
    a ∈ pastLabels x ↔
      ∃ i : Fin j, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold pastLabels jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem nodup_pastLabels {j : ℕ} (x : JointTimes j) :
    (pastLabels x).Nodup := by
  unfold pastLabels jointPast
  refine List.nodup_flatMap.mpr ⟨fun z hz => ?_, ?_⟩
  · rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hik)

private theorem nodup_labels {j : ℕ} (x : JointTimes j) :
    (pastLabels x ++ [Sum.inl (none, false), Sum.inl (none, true)]).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_pastLabels x, by simp, ?_⟩
  intro a ha b hb
  obtain ⟨i, hi⟩ := (mem_pastLabels x a).mp ha
  simp at hb
  rintro rfl
  rcases hi with rfl | rfl <;> rcases hb with h | h <;> simp at h

private theorem mem_labels_iff {j : ℕ} (x : JointTimes j) (a : Nm j) :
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
      have h' := (active_mark (O := JointName j) (∅ : Finset ℕ) k β).mp h
      simp at h'

private theorem coe_append_pair {α : Type} (L : List α) (a b : α) :
    (↑L : Multiset α) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
  rw [← Multiset.coe_add]
  try rfl

private theorem labels_joint {j : ℕ} (x : JointTimes j) :
    (jointTree x).labels = (active ∅).val := by
  unfold jointTree
  rw [comb_labels, coe_append_pair]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (nodup_labels x))
    (active ∅).nodup).mpr fun a => ?_
  rw [Multiset.mem_coe, Finset.mem_val]
  exact mem_labels_iff x a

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

private def augList {j : ℕ} (u : Fin j → Level) (p : Level) :
    List (Level × Name (JointName j ⊕ Bool) × Name (JointName j ⊕ Bool)) :=
  List.ofFn (fun i : Fin j => (u i, (Sum.inl (Sum.inl (some i, false)) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inl (some i, true)) : Name (JointName j ⊕ Bool)))) ++
    [(p, (Sum.inl (Sum.inr false) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inr true) : Name (JointName j ⊕ Bool)))]

private theorem augment_eq {j : ℕ} (u : Fin j → Level) (p : Level) :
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

private theorem strict_augList {j : ℕ} (u : Fin j → Level) (p q : Level)
    (hs : (List.ofFn u ++ [p]).Pairwise (· < ·))
    (hpos : ∀ c ∈ List.ofFn u ++ [p], (0 : Level) < c) (hq : p < q) :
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

private def labList {j : ℕ} (u : Fin j → Level) (p : Level) :
    List (Name (JointName j ⊕ Bool)) :=
  (augList u p).flatMap (fun z => [z.2.1, z.2.2]) ++
    [(Sum.inl (Sum.inl (none, false)) : Name (JointName j ⊕ Bool)),
      (Sum.inl (Sum.inl (none, true)) : Name (JointName j ⊕ Bool))]

private theorem flat_form {j : ℕ} (u : Fin j → Level) (p : Level)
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

private theorem flat_nodup {j : ℕ} (u : Fin j → Level) (p : Level) :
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

private theorem labList_nodup {j : ℕ} (u : Fin j → Level) (p : Level) :
    (labList u p).Nodup := by
  unfold labList
  show List.Pairwise (· ≠ ·) _
  refine List.pairwise_append.mpr ⟨flat_nodup u p, by simp, fun a ha b hb => ?_⟩
  rcases flat_form u p a ha with ⟨i, c, rfl⟩ | ⟨c, rfl⟩ <;>
    simp at hb <;> rcases hb with rfl | rfl <;> simp

private theorem labList_inl {j : ℕ} (u : Fin j → Level) (p : Level)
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

private theorem labList_mem {j : ℕ} (u : Fin j → Level) (p : Level)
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

private theorem labels_aug {j : ℕ} (u : Fin j → Level) (p q : Level) :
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

private theorem continuation_mem {D : Trial} {j : ℕ} (x : JointTimes j) (v : Level)
    (hs : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·))
    (hmem : ∀ c ∈ List.ofFn x.1 ++ [x.2], c ∈ Set.Ioo (0 : Level) 1 ∩ freeSupport D)
    (hxv : x.2 < v) (hv1 : v < 1) :
    (shortTieAppend x, v) ∈ jointContinuation D j (· < ·) ∧
      (shortTieAppend x, v) ∈ jointContinuation D j (· ≤ ·) := by
  have hlist : List.ofFn (shortTieAppend x) = List.ofFn x.1 ++ [x.2] := ofFn_append x
  have hl : shortTieAppend x (Fin.last j) = x.2 := by simp [shortTieAppend]
  refine ⟨⟨?_, ?_, ?_, hv1⟩, ⟨?_, ?_, ?_, hv1⟩⟩
  · rw [hlist]; exact hs
  · rw [hlist]; exact hmem
  · exact (le_of_eq hl).trans (le_of_lt hxv)
  · rw [hlist]; exact List.Pairwise.imp (fun h => le_of_lt h) hs
  · rw [hlist]; exact hmem
  · exact (le_of_eq hl).trans (le_of_lt hxv)

private theorem earlier_ne {j : ℕ} {o : JointName j} (h1 : o ≠ (none, false))
    (h2 : o ≠ (none, true)) :
    shortTieEarlier o ≠ (none, false) ∧ shortTieEarlier o ≠ (none, true) := by
  rcases o with ⟨_ | i, c⟩
  · cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
  · cases c <;> simp [shortTieEarlier]

private theorem child_ignores {D : Trial} {j : ℕ} (G : JointTest j D.N) (p : Level)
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

private theorem inj_eq {D : Trial} {j : ℕ} (G : JointTest j D.N) (p : Level) (W : ℝ)
    (hW : W ≠ 0) (w : JointName (j + 1) → Configuration D.N) :
    shortTieInjected D G p (w ∘ shortTieExtend (j := j)) = W * shortTieChild D G p W w := by
  show G (w ∘ shortTieEarlier) *
      centeredDrawOverlap D p (w (some (Fin.last j), false), w (some (Fin.last j), true)) =
    W * (G (w ∘ shortTieEarlier) *
      centeredDrawOverlap D p (w (some (Fin.last j), false), w (some (Fin.last j), true)) / W)
  field_simp

private theorem tieAppend_mem {D : Trial} {j : ℕ} (x : JointTimes j)
    (hx : x ∈ jointDomain D j (· < ·)) :
    (shortTieAppend x, x.2) ∈ jointContinuation D j (· ≤ ·) := by
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := hx
  show (List.ofFn (shortTieAppend x)).Pairwise (· ≤ ·) ∧
      (∀ p ∈ List.ofFn (shortTieAppend x), p ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      shortTieAppend x (Fin.last j) ≤ x.2 ∧ x.2 < 1
  rw [ofFn_append x]
  have hlt : x.2 < 1 := (hx'.2 x.2 (by simp)).1.2
  refine ⟨hx'.1.imp (fun h => h.le), hx'.2, ?_, hlt⟩
  simp [shortTieAppend]

private theorem slope_limit {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    (mass : VarianceClockMassTransport x.D) (h : ℕ) (t : JointTimes h)
    (ht : t ∈ jointDomain x.D h (· < ·)) (G : JointTest h x.D.N) (hG : shortTieIgnores x.D G)
    (z : ℝ)
    (hz : Tendsto (jointSecond x.D f.ht.1 f.Q (shortTieInjected x.D G t.2)
      (.inl (none,false)) (.inl (none,true)) (jointAugment (jointPast t.1) t.2) 0 1)
      (𝓝[>] t.2) (𝓝 z)) :
    z = x.W * f.T.slope (h+1) ((shortTieAppend t, t.2), shortTieChild x.D G t.2 x.W) := by
  let d : ShortTieData := ⟨x.D, f.m, f.hm, f.size, f.ht, f.hc, mass⟩
  obtain ⟨_, _, _, _, slopeCont, _, strict, _, _⟩ := f.ready h
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hApos : 0 < x.A := zero_lt_one.trans_le x.one
  have hW : 0 < x.W := by
    unfold SKSharp.ShortCase.W UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hApos _)
  have hdom := ht
  obtain ⟨hs, hmem⟩ := hdom
  have hpos : ∀ c ∈ List.ofFn t.1 ++ [t.2], (0 : Level) < c := fun c hc => (hmem c hc).1.1
  have hlt : t.2 < 1 := (hmem t.2 (by simp)).1.2
  let A := shortTieChild x.D G t.2 x.W
  have hB : renameObservations (renameObserved (shortTieExtend (j := h)))
      (jointAugment (jointPast t.1) t.2) = jointPast (shortTieAppend t) := by
    rw [augment_eq]; exact rename_augment t
  have hmov : ∀ v : Level, t.2 < v → v < 1 →
      jointSecond x.D f.ht.1 f.Q (shortTieInjected x.D G t.2)
        (.inl (none,false)) (.inl (none,true)) (jointAugment (jointPast t.1) t.2) 0 1 v =
      x.W * f.T.slope (h+1) ((shortTieAppend t, v), A) := by
    intro v hv hv1
    obtain ⟨hc1, _⟩ := continuation_mem (D := x.D) t v hs hmem hv hv1
    have hO := strict_augList (j := h) t.1 t.2 v hs hpos hv
    have hL := labels_aug (j := h) t.1 t.2 v
    rw [← augment_eq] at hO hL
    have hrn := ShortTieRename d _ _ shortTieExtend (extend_bijective h)
      (.inl (none,false)) (.inl (none,true)) (by simp)
      (jointAugment (jointPast t.1) t.2) v hO hL (shortTieInjected x.D G t.2) A x.W
      (fun w => inj_eq G t.2 x.W hW.ne' w)
    rw [hB] at hrn
    have hlast : shortTieAppend t (Fin.last h) < v := by simpa [shortTieAppend] using hv
    have hst := (strict (shortTieAppend t, v) hc1 hlast A (child_ignores G t.2 x.W hG)
      0 1 (by norm_num)).2
    exact hrn.trans (congrArg (x.W * ·) hst.symm)
  have hp0 : (shortTieAppend t, t.2) ∈ jointContinuation x.D h (· ≤ ·) := tieAppend_mem t ht
  have hcw : Tendsto (f.T.slope (h+1))
      (𝓝[jointContinuation x.D h (· ≤ ·) ×ˢ (univ : Set (JointTest (h+1) x.D.N))]
        ((shortTieAppend t, t.2), A))
      (𝓝 (f.T.slope (h+1) ((shortTieAppend t, t.2), A))) :=
    slopeCont _ ⟨hp0, mem_univ _⟩
  have hg : Tendsto (fun v : Level => ((shortTieAppend t, v), A))
      (𝓝[>] t.2)
      (𝓝[jointContinuation x.D h (· ≤ ·) ×ˢ (univ : Set (JointTest (h+1) x.D.N))]
        ((shortTieAppend t, t.2), A)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto
        t.2).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hlt] with v hv
      exact ⟨(continuation_mem (D := x.D) t v hs hmem hv.1 hv.2).2, mem_univ _⟩
  have hright : Tendsto (jointSecond x.D f.ht.1 f.Q (shortTieInjected x.D G t.2)
      (.inl (none,false)) (.inl (none,true)) (jointAugment (jointPast t.1) t.2) 0 1) (𝓝[>] t.2)
      (𝓝 (x.W * f.T.slope (h+1) ((shortTieAppend t, t.2), A))) := by
    have hlim := ((hcw.comp hg).const_mul x.W)
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsGT hlt] with v hv
    exact (hmov v hv.1 hv.2).symm
  have : (𝓝[>] t.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hlt⟩
  exact tendsto_nhds_unique hz hright

private theorem test_bound {N : ℕ} {P : Type} [Finite P] (G : (P → Configuration N) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖G w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun w => ‖G w‖)).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun w => (hC ⟨w, rfl⟩).trans (le_max_left _ _)⟩

private theorem orig_sum {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ) :
    let e := jointInclusion (JointName h)
    let H := fun w : (JointName h ⊕ Bool) → Configuration x.D.N => G (w ∘ e)
    let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
    let T := combTree (.inl (e (none,false))) (.inl (e (none,true))) t.2
      (renameObservations (renameObserved e) (jointPast t.1))
    shortResidualSum (shortResidual f t G i j false) =
      mixedOriginalResidual x.D f.ht.1 H t.2 (e (none,false)) (e (none,true)) i j M T := by
  intro e H M T
  obtain ⟨C, hC, hG⟩ := test_bound H
  have hg := pairClockGate_admissible t.2 (mixedSplitGates i j)
    (adm_sub (mixedRowCharge_admissible x.D f.hc f.ht.1 H (e (none,false)) (e (none,true)) i j
      {i,j} hC hG)
      (mixedProjectedCharge_admissible x.D f.hc f.ht.1 H t.2 (e (none,false)) (e (none,true))
        i j M hC hG))
  have _ : IsFiniteMeasure (freeMeasure x.D) := parisiFreeMeasure_finite x.D.profile.val x.D.s
  exact run_split t (mark i false) (mark i true) hg x.D.s (freeMeasure x.D) 0
    (marks i ++ marks j) T

private theorem aug_sum {s : ShortScope} {n : ℕ} {x : ShortCase s n} (f : ShortFrame x)
    {h : ℕ} (t : JointTimes h) (G : JointTest h x.D.N) (i j : ℕ)
    (hν : ∀ q, freeMeasure x.D {q} = 0) (hlt : t.2 < 1)
    (hlim : ∀ c, Tendsto (shortReplacement f t G i j true c) (𝓝[>] t.2)
      (𝓝 (shortResidual f t G i j true c))) :
    let e := jointInclusion (JointName h)
    let H := fun w : (JointName h ⊕ Bool) → Configuration x.D.N => G (w ∘ e)
    let M := projectedNames e (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i
    ∀ K : RightFrame (Name (JointName h ⊕ Bool)) (marks i ++ marks j),
    (∀ q, K.treeAt q = combTree (.inl (e (none,false))) (.inl (e (none,true))) q
      (jointAugment (jointPast t.1) t.2)) →
    shortResidualSum (shortResidual f t G i j true) =
      mixedAugmentedResidual x.D f.ht.1 H t.2 (e (none,false)) (e (none,true))
        (.inr false) (.inr true) i j M K := by
  intro e H M K hK
  obtain ⟨C, hC, hG⟩ := test_bound H
  let J := augmentedMixedTest x.D H t.2 (.inr false) (.inr true)
  let F := fun U => mixedRowCharge x.D f.ht.1 J (e (none,false)) (e (none,true)) i j {i} U -
    mixedProjectedCharge x.D f.ht.1 H t.2 (e (none,false)) (e (none,true)) i j M U
  have hF : Admissible F :=
    adm_sub (mixedRowCharge_admissible x.D f.hc f.ht.1 J (e (none,false)) (e (none,true)) i j
      {i} (mul_nonneg hC (by norm_num)) (augmentedMixedTest_bound x.D H t.2 _ _ hC hG))
      (mixedProjectedCharge_admissible x.D f.hc f.ht.1 H t.2 (e (none,false)) (e (none,true))
        i j M hC hG)
  have hFc : ∀ S : CompactShape (Name (JointName h ⊕ Bool)),
      Continuous (fun c : CompactShape.clocks S => F (CompactShape.realize S c)) := fun S =>
    (mixedRowCharge_cont x.D f.hc f.ht.1 J _ _ i j {i} S).sub
      (mixedProjectedCharge_cont x.D f.hc f.ht.1 H t.2 _ _ i j M S)
  have h1 := K.rightLimit x.D hν t.2 (mixedSplitGates i j) F hFc hF
  have _ : IsFiniteMeasure (freeMeasure x.D) := parisiFreeMeasure_finite x.D.profile.val x.D.s
  have h3 : ∀ r : Level,
      shortReplacement f t G i j true .prescribed r + shortReplacement f t G i j true .freshBefore r +
        shortReplacement f t G i j true .added r + shortReplacement f t G i j true .after r =
      (K.treeAt r).run (.ofFree x.D.s (freeMeasure x.D)) 0 (marks i ++ marks j)
        (fun U => clockGateProduct (hardClockGate r) (mixedSplitGates i j) U * F U) := by
    intro r
    rw [hK r]
    exact run_split t (mark i false) (mark i true)
      (pairClockGate_admissible r (mixedSplitGates i j) hF) x.D.s (freeMeasure x.D) 0
      (marks i ++ marks j) _
  have h2 := (((hlim .prescribed).add (hlim .freshBefore)).add (hlim .added)).add (hlim .after)
  have : (𝓝[>] t.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hlt⟩
  exact tendsto_nhds_unique (h2.congr h3) h1

public theorem ShortReplacementIdentity : SKSharp.ShortReplacementIdentityStatement := by
  intro move s n x f h t ht G hG hLim
  obtain ⟨_, hMO, _, _⟩ := move
  have mass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hν : ∀ q, freeMeasure x.D {q} = 0 := fun q =>
    trialFree_atomless x.D (CompactRow.trialVarianceClock_properties x.D f.hc).2.1 mass q
  have hdom := ht
  obtain ⟨hs, hmem⟩ := hdom
  have hpos : ∀ c ∈ List.ofFn t.1 ++ [t.2], (0 : Level) < c := fun c hc => (hmem c hc).1.1
  have hlt : t.2 < 1 := (hmem t.2 (by simp)).1.2
  have hO := strict_joint t hs hpos
  have hL := labels_joint t
  have hG' : IgnoresMovingPair (D := x.D) G (none,false) (none,true) := hG
  have hdet : ∀ u v : JointName h → Configuration x.D.N,
      (∀ o ∈ Finset.univ.filter (fun o : JointName h => o.1.isSome), u o = v o) →
        G u = G v := by
    intro u v huv
    apply hG' u v
    intro o ho1 ho2
    apply huv
    rcases o with ⟨_ | k, b⟩
    · cases b
      · exact absurd rfl ho1
      · exact absurd rfl ho2
    · simp
  choose K K' hK using fun (i l : ℕ) (hil : i ≠ l) =>
    hMO x.D f.m f.hm f.size f.ht f.hc mass (JointName h) G (none,false) (none,true)
      (by simp) hG' (jointPast t.1) t.2 hlt hO hL
      (Finset.univ.filter (fun o : JointName h => o.1.isSome)) hdet i l hil
  have hz := slope_limit f mass h t ht G hG _ (hK 0 1 (by norm_num)).2.1
  let S := fun (i l : ℕ) =>
    shortResidualSum (shortResidual f t G i l false) - shortResidualSum (shortResidual f t G i l true)
  have hME : ∀ (i l : ℕ), i ∈ shortTiePool → l ∈ shortTiePool → ∀ hil : i ≠ l,
      ∀ Kf : RightFrame (Name (JointName h ⊕ Bool)) (marks i ++ marks l),
      (∀ q, Kf.treeAt q = combTree (.inl ((jointInclusion (JointName h)) (none,false)))
        (.inl ((jointInclusion (JointName h)) (none,true))) q (jointAugment (jointPast t.1) t.2)) →
      jointMixedError x.D f.ht.1 G (none,false) (none,true) (jointPast t.1) t.2
        (Finset.univ.filter (fun o : JointName h => o.1.isSome)) i l Kf = S i l := by
    intro i l hi hl hil Kf hKf
    have h1 := orig_sum f t G i l
    have h2 := aug_sum f t G i l hν hlt (hLim i hi l hl hil) Kf hKf
    unfold jointMixedError
    show _ = shortResidualSum (shortResidual f t G i l false) -
      shortResidualSum (shortResidual f t G i l true)
    rw [h1, h2]
  let Z := x.W * f.T.slope (h + 1) ((shortTieAppend t, t.2), shortTieChild x.D G t.2 x.W)
  let α := f.Q.alpha
  let g : Finset ℕ → ℝ := fun A =>
    combGateResponse x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) t.2
        (combMark A) (combMark (A.erase (combMark A))) false true +
      combGateResponse x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) t.2
        (combMark A) (combMark (A.erase (combMark A))) true false
  let Ef : Finset ℕ → ℝ := fun A =>
    S (combMark A) (combMark (A.erase (combMark A))) +
      S (combMark (A.erase (combMark A))) (combMark A)
  have hA : ∀ A ∈ shortTiePool.powersetCard 2,
      α^2/8 * g A = blend x.D * Z + α^2/8 * Ef A := by
    intro A hA'
    have hsub : A ⊆ shortTiePool := (Finset.mem_powersetCard.mp hA').1
    have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA').2
    have hlt' := combMark_erase_lt hcard
    have hiA : combMark A ∈ A := combMark_mem (Finset.card_pos.mp (by omega))
    have hne' : (A.erase (combMark A)).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiA, hcard]; norm_num)
    have hlA : combMark (A.erase (combMark A)) ∈ A :=
      Finset.mem_of_mem_erase (combMark_mem hne')
    have hil := hlt'.ne
    have hmo := (hK _ _ hil).2.2.2
    rw [hME _ _ (hsub hiA) (hsub hlA) hil _ (fun q => ((hK _ _ hil).1 q).1),
      hME _ _ (hsub hlA) (hsub hiA) hil.symm _ (fun q => ((hK _ _ hil).1 q).2), hz] at hmo
    exact hmo
  have hcardS : 2 ≤ shortTiePool.card := by
    unfold shortTiePool
    simp
  have h4 : jointTerms x.D f.ht.1 f.Q shortTiePool 4 t G 4 = α^2/8 * poolAverage shortTiePool 2 g :=
    rfl
  have h5 : shortPoolResidual f.Q.alpha (shortResidual f t G) =
      α^2/8 * poolAverage shortTiePool 2 Ef := rfl
  show jointTerms x.D f.ht.1 f.Q shortTiePool 4 t G 4 =
    blend x.D * x.W * f.T.slope (h + 1) ((shortTieAppend t, t.2), shortTieChild x.D G t.2 x.W) +
      shortPoolResidual f.Q.alpha (shortResidual f t G)
  rw [h4, h5, ← pool_smul_aux, pool_congr_aux hA, pool_add_const _ hcardS, pool_smul_aux]
  ring

end SKSharp.Short.Proofs
