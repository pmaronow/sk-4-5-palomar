module
public import SX.Short.Statements.PrimitiveExpansion

namespace SKSharp.Short.Proofs

open scoped Classical

noncomputable section

private def ePar (h : ℕ) : ℝ := 1 / ((h : ℝ) + 2)

private lemma ePar_pos (h : ℕ) : 0 < ePar h := by
  unfold ePar
  positivity

private lemma ePar_mul (h : ℕ) : ePar h * ((h : ℝ) + 2) = 1 := by
  unfold ePar
  have hne : (h : ℝ) + 2 ≠ 0 := by positivity
  field_simp

private def stampR (h i : ℕ) : ℝ := ((i : ℝ) + 1) * ePar h

private def pivotR (h : ℕ) : ℝ := ((h : ℝ) + 1) * ePar h

private lemma pivot_add (h : ℕ) : pivotR h + ePar h = 1 := by
  unfold pivotR
  linear_combination ePar_mul h

private lemma pivot_pos (h : ℕ) : 0 < pivotR h := by
  have := ePar_pos h
  unfold pivotR
  positivity

private lemma pivot_lt_one (h : ℕ) : pivotR h < 1 := by
  have := ePar_pos h
  linarith [pivot_add h]

private lemma stamp_pos (h i : ℕ) : 0 < stampR h i := by
  have := ePar_pos h
  unfold stampR
  positivity

private lemma stamp_lt_pivot {h i : ℕ} (hi : i < h) : stampR h i < pivotR h := by
  have he := ePar_pos h
  have hi' : (i : ℝ) + 1 < (h : ℝ) + 1 := by
    have : (i : ℝ) < h := by exact_mod_cast hi
    linarith
  unfold stampR pivotR
  exact mul_lt_mul_of_pos_right hi' he

private lemma stamp_mem {h i : ℕ} (hi : i < h) : 0 ≤ stampR h i ∧ stampR h i ≤ 1 :=
  ⟨(stamp_pos h i).le, (stamp_lt_pivot hi).le.trans (pivot_lt_one h).le⟩

private lemma stamp_strict_mono {h i j : ℕ} (hij : i < j) : stampR h i < stampR h j := by
  have he := ePar_pos h
  have hij' : (i : ℝ) + 1 < (j : ℝ) + 1 := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  unfold stampR
  exact mul_lt_mul_of_pos_right hij' he

private lemma stamp_inj {h i j : ℕ} (hij : stampR h i = stampR h j) : i = j := by
  have he := ne_of_gt (ePar_pos h)
  unfold stampR at hij
  have h1 := mul_right_cancel₀ he hij
  have h2 : (i : ℝ) = j := by linarith
  exact_mod_cast h2

private def gFr (M k : ℕ) : ℝ := ((k : ℝ) + 1) / ((M : ℝ) + 1)

private lemma gFr_pos (M k : ℕ) : 0 < gFr M k := by
  unfold gFr
  positivity

private lemma gFr_lt_one {M k : ℕ} (hk : k < M) : gFr M k < 1 := by
  unfold gFr
  rw [div_lt_one (by positivity)]
  have : (k : ℝ) < M := by exact_mod_cast hk
  linarith

private lemma gFr_inj {M k k' : ℕ} (h : gFr M k = gFr M k') : k = k' := by
  unfold gFr at h
  have hne : (M : ℝ) + 1 ≠ 0 := by positivity
  have h1 := (div_left_inj' hne).mp h
  have h2 : (k : ℝ) = k' := by linarith
  exact_mod_cast h2

private def freshR (h M k : ℕ) : ℝ := pivotR h + ePar h * gFr M k

private lemma fresh_gt (h M k : ℕ) : pivotR h < freshR h M k := by
  have := mul_pos (ePar_pos h) (gFr_pos M k)
  unfold freshR
  linarith

private lemma fresh_lt_one {h M k : ℕ} (hk : k < M) : freshR h M k < 1 := by
  have he := ePar_pos h
  have := mul_lt_mul_of_pos_left (gFr_lt_one hk) he
  unfold freshR
  linarith [pivot_add h]

private lemma fresh_mem {h M k : ℕ} (hk : k < M) : 0 ≤ freshR h M k ∧ freshR h M k ≤ 1 :=
  ⟨((pivot_pos h).trans (fresh_gt h M k)).le, (fresh_lt_one hk).le⟩

private lemma fresh_inj {h M k k' : ℕ} (heq : freshR h M k = freshR h M k') : k = k' := by
  unfold freshR at heq
  have he := ne_of_gt (ePar_pos h)
  have h1 : ePar h * gFr M k = ePar h * gFr M k' := by linarith
  exact gFr_inj (mul_left_cancel₀ he h1)

private noncomputable def lev (t : ℝ) : Paper.Overlap := Set.projIcc (0 : ℝ) 1 zero_le_one t

private lemma lev_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((lev t : Paper.Overlap) : ℝ) = t := by
  unfold lev
  rw [Set.projIcc_of_mem zero_le_one (Set.mem_Icc.mpr ⟨h0, h1⟩)]

private lemma lev_lt {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a < b) : lev a < lev b := by
  apply Subtype.coe_lt_coe.mp
  rw [lev_val ha0 ha1, lev_val hb0 hb1]
  exact hab

private lemma lev_inj {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (heq : lev a = lev b) : a = b := by
  have := congrArg Subtype.val heq
  rwa [lev_val ha0 ha1, lev_val hb0 hb1] at this

private lemma lev_pos_of {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : (0 : Paper.Overlap) < lev t := by
  apply Subtype.coe_lt_coe.mp
  rw [lev_val h0.le h1]
  exact h0

private lemma lev_lt_one_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    lev t < (1 : Paper.Overlap) := by
  apply Subtype.coe_lt_coe.mp
  rw [lev_val h0 h1.le]
  exact h1

private def yS (h : ℕ) (i : Fin h) : Paper.Overlap := lev (stampR h (i : ℕ))

private def yP (h : ℕ) : Paper.Overlap := lev (pivotR h)

private lemma yS_lt_yP {h : ℕ} (i : Fin h) : yS h i < yP h :=
  lev_lt (stamp_mem i.isLt).1 (stamp_mem i.isLt).2 (pivot_pos h).le (pivot_lt_one h).le
    (stamp_lt_pivot i.isLt)

private lemma stamps_pairwise (h : ℕ) : (List.ofFn (yS h) ++ [yP h]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_ofFn.mpr ?_, List.pairwise_singleton _ _, ?_⟩
  · intro i j hij
    exact lev_lt (stamp_mem i.isLt).1 (stamp_mem i.isLt).2 (stamp_mem j.isLt).1
      (stamp_mem j.isLt).2 (stamp_strict_mono (show (i : ℕ) < j from hij))
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact yS_lt_yP i

private lemma stamps_mem (h : ℕ) :
    ∀ p ∈ List.ofFn (yS h) ++ [yP h], p ∈ Set.Ioo (0 : Paper.Overlap) 1 := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine Set.mem_Ioo.mpr ⟨lev_pos_of (stamp_pos h (i : ℕ)) (stamp_mem i.isLt).2, ?_⟩
    exact lev_lt_one_of (stamp_pos h (i : ℕ)).le ((stamp_lt_pivot i.isLt).trans (pivot_lt_one h))
  · rw [List.mem_singleton] at hp
    subst hp
    exact Set.mem_Ioo.mpr ⟨lev_pos_of (pivot_pos h) (pivot_lt_one h).le,
      lev_lt_one_of (pivot_pos h).le (pivot_lt_one h)⟩

private def tagList (h a : ℕ) : List (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName h)) :=
  SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := SKSharp.JointName h)) (Finset.range a)

private def freshList (h a : ℕ) : List Paper.Overlap :=
  (List.range (tagList h a).length).map fun k => lev (freshR h (tagList h a).length k)

private def LList (h a : ℕ) :
    List (SKSharp.Heat.MarkedNames.Name (SKSharp.JointName h) × Paper.Overlap) :=
  List.zip (tagList h a) (freshList h a)

private lemma freshList_length (h a : ℕ) : (freshList h a).length = (tagList h a).length := by
  simp [freshList]

private lemma LList_fst (h a : ℕ) : (LList h a).map Prod.fst = tagList h a :=
  List.map_fst_zip (le_of_eq (freshList_length h a).symm)

private lemma LList_snd (h a : ℕ) : (LList h a).map Prod.snd = freshList h a :=
  List.map_snd_zip (le_of_eq (freshList_length h a))

private lemma freshList_nodup (h a : ℕ) : (freshList h a).Nodup := by
  unfold freshList
  apply List.Nodup.map_on
  · intro k hk k' hk' heq
    rw [List.mem_range] at hk hk'
    have h1 := lev_inj (fresh_mem hk).1 (fresh_mem hk).2 (fresh_mem hk').1 (fresh_mem hk').2 heq
    exact fresh_inj h1
  · exact List.nodup_range

private lemma fresh_of_L {h a : ℕ}
    {z : SKSharp.Heat.MarkedNames.Name (SKSharp.JointName h) × Paper.Overlap}
    (hz : z ∈ LList h a) :
    ∃ k, k < (tagList h a).length ∧ z.2 = lev (freshR h (tagList h a).length k) := by
  have h2 : z.2 ∈ freshList h a := by
    have := List.mem_map_of_mem (f := Prod.snd) hz
    rwa [LList_snd] at this
  obtain ⟨k, hk, hkz⟩ := List.mem_map.mp h2
  exact ⟨k, List.mem_range.mp hk, hkz.symm⟩

private noncomputable def liftT (h : ℕ) (x : (Fin h → Paper.Overlap) × Paper.Overlap) :
    Paper.Overlap → Paper.Overlap :=
  fun c => if c = yP h then x.2 else if hc : ∃ i : Fin h, c = yS h i then x.1 hc.choose else c

private lemma liftT_piv (h : ℕ) (x : (Fin h → Paper.Overlap) × Paper.Overlap) :
    liftT h x (yP h) = x.2 := by
  simp [liftT]

private lemma liftT_stamp (h : ℕ) (x : (Fin h → Paper.Overlap) × Paper.Overlap) (i : Fin h) :
    liftT h x (yS h i) = x.1 i := by
  have hne : yS h i ≠ yP h := (yS_lt_yP i).ne
  have hex : ∃ j : Fin h, yS h i = yS h j := ⟨i, rfl⟩
  have hc := Classical.choose_spec hex
  have hij : hex.choose = i := by
    apply Fin.ext
    have hs : stampR h (i : ℕ) = stampR h (hex.choose : ℕ) :=
      lev_inj (stamp_mem i.isLt).1 (stamp_mem i.isLt).2 (stamp_mem hex.choose.isLt).1
        (stamp_mem hex.choose.isLt).2 hc
    exact (stamp_inj hs).symm
  dsimp only [liftT]
  split_ifs <;> first
    | exact congrArg x.1 hij
    | exact (hne ‹_›).elim

private lemma liftT_zero (h : ℕ) (x : (Fin h → Paper.Overlap) × Paper.Overlap) :
    liftT h x 0 = 0 := by
  have hne : (0 : Paper.Overlap) ≠ yP h :=
    (lev_pos_of (pivot_pos h) (pivot_lt_one h).le).ne
  have hex : ¬ ∃ j : Fin h, (0 : Paper.Overlap) = yS h j := by
    rintro ⟨j, hj⟩
    exact (lev_pos_of (stamp_pos h (j : ℕ)) (stamp_mem j.isLt).2).ne hj
  dsimp only [liftT]
  split_ifs <;> first
    | rfl
    | exact (hne ‹_›).elim

private lemma liftT_cont (h : ℕ) (c : Paper.Overlap) : Continuous fun x => liftT h x c := by
  dsimp only [liftT]
  split_ifs with h1 h2
  · exact continuous_snd
  · exact (continuous_apply _).comp continuous_fst
  · exact continuous_const

private lemma liftT_meas (h : ℕ) : Measurable (liftT h) := by
  refine measurable_pi_iff.mpr fun c => ?_
  dsimp only [liftT]
  split_ifs with h1 h2
  · exact measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_const

private lemma liftT_update (h : ℕ) (x : (Fin h → Paper.Overlap) × Paper.Overlap)
    (t : Paper.Overlap) :
    liftT h (x.1, t) = Function.update (liftT h x) (yP h) t := by
  funext c
  by_cases hc : c = yP h
  · subst hc
    rw [Function.update_self, liftT_piv]
  · rw [Function.update_of_ne hc]
    dsimp only [liftT]
    simp only [hc, ↓reduceIte]

private abbrev JN (h : ℕ) := SKSharp.Heat.MarkedNames.Name (SKSharp.JointName h)

private lemma past_fst (h : ℕ) :
    (SKSharp.jointPast (yS h)).map Prod.fst = List.ofFn (yS h) := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem retime_comb {X : Type} (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (x y : X) (p : SKSharp.Heat.ClockLevel) (b : List (SKSharp.Heat.ClockLevel × X × X)) :
    (SKSharp.Heat.Placement.combTree x y p b).retimeClocks g =
      SKSharp.Heat.Placement.combTree x y (g p) (b.map fun z => (g z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil =>
    simp [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
      SKSharp.Heat.CompactTree.retimeTwig]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [List.map_cons]
    rw [SKSharp.Heat.Placement.comb_cons, SKSharp.Heat.Placement.comb_cons]
    simp only [SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
      SKSharp.Heat.CompactTree.retimeTwig, ih]

private lemma relabel_list (h : ℕ) (x : SKSharp.JointTimes h) :
    (SKSharp.jointPast (yS h)).map (fun z => (liftT h x z.1, z.2.1, z.2.2)) =
      SKSharp.jointPast x.1 := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, liftT_stamp]

private lemma forks_iff (h : ℕ) (q : Paper.Overlap) :
    q ∈ (SKSharp.jointTree (yS h, yP h)).forkNodes ↔ q ∈ List.ofFn (yS h) ∨ q = yP h := by
  show q ∈ (SKSharp.Heat.Placement.combTree (Sum.inl ((none : Option (Fin h)), false) : JN h)
    (Sum.inl ((none : Option (Fin h)), true) : JN h) (yP h)
    (SKSharp.jointPast (yS h))).forkNodes ↔ _
  rw [SKSharp.Heat.Placement.comb_forks, past_fst]

private def combList {h : ℕ} (x : SKSharp.JointTimes h) : List (JN h) :=
  (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none, false), Sum.inl (none, true)]

private lemma past_mem_form {h : ℕ} (x : SKSharp.JointTimes h) (a : JN h)
    (hmem : a ∈ (SKSharp.jointPast x.1).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp hmem
  unfold SKSharp.jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private lemma past_nodup {h : ℕ} (x : SKSharp.JointTimes h) :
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

private lemma combList_nodup {h : ℕ} (x : SKSharp.JointTimes h) : (combList x).Nodup := by
  unfold combList
  rw [List.nodup_append']
  refine ⟨past_nodup x, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := past_mem_form x a ha
  simp at hb

private lemma combList_mem {h : ℕ} (x : SKSharp.JointTimes h) (a : JN h) :
    a ∈ combList x ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro hmem
    unfold combList at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨i, c, rfl⟩ := past_mem_form x a hmem
      exact ⟨_, rfl⟩
    · simp at hmem
      rcases hmem with rfl | rfl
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

private lemma active_empty_mem {h : ℕ} (a : JN h) :
    a ∈ (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName h) ∅).val ↔
      ∃ o, a = Sum.inl o := by
  rcases a with o | ⟨i, c⟩
  · exact ⟨fun _ => ⟨o, rfl⟩,
      fun _ => Finset.mem_val.mpr (SKSharp.Heat.MarkedNames.active_original _ o)⟩
  · constructor
    · intro hm
      have hm' := (SKSharp.Heat.MarkedNames.active_mark (O := SKSharp.JointName h) ∅ i c).mp
        (Finset.mem_val.mp hm)
      simp at hm'
    · rintro ⟨o, ho⟩
      cases ho

private lemma jointTree_labels (h : ℕ) :
    (SKSharp.jointTree (yS h, yP h)).labels =
      (SKSharp.Heat.MarkedNames.active (O := SKSharp.JointName h) ∅).val := by
  have hlab : (SKSharp.jointTree (yS h, yP h)).labels =
      ((combList (yS h, yP h) : List (JN h)) : Multiset (JN h)) := by
    unfold SKSharp.jointTree combList
    rw [SKSharp.Heat.Placement.comb_labels]
    rfl
  rw [hlab]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (combList_nodup (yS h, yP h)))
    (Finset.nodup _)).2 ?_
  intro a
  rw [Multiset.mem_coe, combList_mem, active_empty_mem]

private lemma good_fact {β : ℝ} {r : SKSharp.Primitive.Row β} (o : SKSharp.Primitive.Order r) :
    SKSharp.Primitive.strict o (yS o.h, yP o.h) := by
  unfold SKSharp.Primitive.strict
  exact ⟨stamps_pairwise o.h, stamps_mem o.h⟩

private lemma unused_fact (h a : ℕ) :
    SKSharp.Heat.Placement.Unused 0 (SKSharp.jointTree (yS h, yP h)) (LList h a) := by
  unfold SKSharp.Heat.Placement.Unused
  refine ⟨?_, fun z hz => ?_⟩
  · rw [LList_snd]
    exact freshList_nodup h a
  · obtain ⟨k, hk, hz2⟩ := fresh_of_L hz
    rw [hz2]
    refine ⟨(lev_pos_of ((pivot_pos h).trans (fresh_gt h _ k))
      (fresh_mem hk).2).ne', ?_⟩
    intro hmem
    rcases (forks_iff h _).mp hmem with hm | hm
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have hv := lev_inj (stamp_mem i.isLt).1 (stamp_mem i.isLt).2 (fresh_mem hk).1
        (fresh_mem hk).2 hi
      linarith [stamp_lt_pivot i.isLt, fresh_gt h (tagList h a).length k]
    · have hv := lev_inj (fresh_mem hk).1 (fresh_mem hk).2 (pivot_pos h).le
        (pivot_lt_one h).le hm
      linarith [fresh_gt h (tagList h a).length k]

private lemma top_fact (h a : ℕ) : ∀ z ∈ LList h a, z.2 ≠ 1 := by
  intro z hz
  obtain ⟨k, hk, hz2⟩ := fresh_of_L hz
  rw [hz2]
  exact (lev_lt_one_of (fresh_mem hk).1 (fresh_lt_one hk)).ne

private lemma names_fact (h a : ℕ) :
    ((↑((LList h a).map Prod.fst) : Multiset (JN h)) +
      (SKSharp.jointTree (yS h, yP h)).labels).Nodup := by
  rw [LList_fst, jointTree_labels]
  unfold tagList
  rw [SKSharp.Heat.MarkedNames.tags_labels]
  exact Finset.nodup _

private lemma clocks_fact (h : ℕ) :
    ((SKSharp.jointTree (yS h, yP h)).windowForks Set.univ).Nodup := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_clocks]
  dsimp only
  rw [past_fst, show (yP h ::ₘ (0 : Multiset Paper.Overlap)) =
    ((([yP h] : List Paper.Overlap)) : Multiset Paper.Overlap) from rfl, Multiset.coe_add,
    Multiset.coe_nodup]
  exact (stamps_pairwise h).imp (fun hlt => hlt.ne)

private lemma relabel_fact (h : ℕ) (x : SKSharp.JointTimes h) :
    (SKSharp.jointTree (yS h, yP h)).retimeClocks (liftT h x) = SKSharp.jointTree x := by
  unfold SKSharp.jointTree
  dsimp only
  rw [retime_comb, liftT_piv, relabel_list]

private noncomputable def mkTemplate {β : ℝ} {r : SKSharp.Primitive.Row β}
    (o : SKSharp.Primitive.Order r) : SKSharp.Primitive.Template o :=
  { y := (yS o.h, yP o.h)
    good := good_fact o
    L := LList o.h o.a
    unused := unused_fact o.h o.a
    top := top_fact o.h o.a
    tagsL := LList_fst o.h o.a
    names := names_fact o.h o.a
    clocks := clocks_fact o.h
    lift := liftT o.h
    mlift := liftT_meas o.h
    clift := continuous_pi fun c => liftT_cont o.h c
    root := fun x => liftT_zero o.h x
    pivot := fun x => liftT_piv o.h x
    relabel := fun x => relabel_fact o.h x
    update := fun x t => liftT_update o.h x t }

public theorem PrimitiveTemplate : SKSharp.Primitive.TemplateStatement := by
  unfold SKSharp.Primitive.TemplateStatement
  intro β r o
  exact ⟨mkTemplate o⟩

end

end SKSharp.Short.Proofs
