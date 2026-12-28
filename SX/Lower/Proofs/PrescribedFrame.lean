module
public import SX.Lower.Statements.Prescribed
public import HeatFarCover

namespace SKSharp.Lower.Proofs

open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open SKSharp.Low
open scoped Classical

set_option maxHeartbeats 800000

section TrimPair

variable {X : Type}

mutual
  private theorem forest_trim_labels (keep : X → Prop) (cs : CompactForest X) :
      CompactTree.forestLabels (cs.trimKeep keep) = (CompactTree.forestLabels cs).filter keep := by
    cases cs with
    | nil => simp [CompactForest.trimKeep, CompactTree.forestLabels]
    | cons t ts =>
      have hts := forest_trim_labels keep ts
      obtain ⟨h1, h2⟩ := tree_trim_labels keep t
      cases ht : t.trimKeep keep with
      | none =>
        have h0 := h2 ht
        simp only [CompactForest.trimKeep, ht, CompactTree.forestLabels, Multiset.filter_add,
          hts, h0, zero_add]
      | some u =>
        have hu := h1 u ht
        simp only [CompactForest.trimKeep, ht, CompactTree.forestLabels, Multiset.filter_add,
          hts, hu]
  termination_by structural cs

  private theorem tree_trim_labels (keep : X → Prop) (T : CompactTree X) :
      (∀ U, T.trimKeep keep = some U → U.labels = T.labels.filter keep) ∧
        (T.trimKeep keep = none → T.labels.filter keep = 0) := by
    cases T with
    | leaf A =>
      constructor
      · intro U hU
        simp only [CompactTree.trimKeep] at hU
        split at hU
        · cases hU
        · cases hU
          rfl
      · intro hN
        simp only [CompactTree.trimKeep] at hN
        split at hN
        · rename_i h
          simpa [CompactTree.labels] using h
        · cases hN
    | fork q cs =>
      have hL := forest_trim_labels keep cs
      constructor
      · intro U hU
        simp only [CompactTree.trimKeep] at hU
        rcases hF : CompactForest.trimKeep keep cs with _ | ⟨t, _ | ⟨u, us⟩⟩
        · rw [hF] at hU
          cases hU
        · rw [hF] at hU
          cases hU
          rw [hF] at hL
          simpa [CompactTree.labels, CompactTree.forestLabels] using hL
        · rw [hF] at hU
          cases hU
          rw [hF] at hL
          simpa [CompactTree.labels] using hL
      · intro hN
        simp only [CompactTree.trimKeep] at hN
        rcases hF : CompactForest.trimKeep keep cs with _ | ⟨t, _ | ⟨u, us⟩⟩
        · rw [hF] at hL
          simpa [CompactTree.labels, CompactTree.forestLabels] using hL.symm
        · rw [hF] at hN
          cases hN
        · rw [hF] at hN
          cases hN
  termination_by structural T

end

mutual
  private theorem tree_trim_share (keep : X → Prop) (T : CompactTree X) :
      ∀ (U : CompactTree X) (x y : X), keep x → keep y → T.trimKeep keep = some U →
        (T.shareLeaf x y ↔ U.shareLeaf x y) ∧
        (x ∈ T.labels → y ∈ T.labels → T.sharedLevel x y = U.sharedLevel x y) := by
    intro U x y hx hy hU
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep] at hU
      split at hU
      · cases hU
      · cases hU
        simp [CompactTree.shareLeaf, CompactTree.sharedLevel, Multiset.mem_filter, hx, hy]
    | fork q cs =>
      obtain ⟨hS, hLev⟩ := forest_trim_share keep cs x y hx hy
      have hL := forest_trim_labels keep cs
      simp only [CompactTree.trimKeep] at hU
      rcases hF : CompactForest.trimKeep keep cs with _ | ⟨t, _ | ⟨u, us⟩⟩
      · rw [hF] at hU
        cases hU
      · rw [hF] at hU
        obtain rfl : t = U := Option.some.inj hU
        rw [hF] at hL hS hLev
        have hLt : t.labels = (CompactTree.forestLabels cs).filter keep := by
          simpa [CompactTree.forestLabels] using hL
        refine ⟨?_, fun hxT hyT => ?_⟩
        · have h2 := hS
          simp only [CompactTree.shareLeafForest, or_false] at h2
          simp only [CompactTree.shareLeaf]
          constructor
          · intro h
            exact h2.mpr h
          · intro h
            exact h2.mp h
        · have hxT' : x ∈ CompactTree.forestLabels cs := hxT
          have hyT' : y ∈ CompactTree.forestLabels cs := hyT
          have hxt : x ∈ t.labels := by
            rw [hLt]; exact Multiset.mem_filter.mpr ⟨hxT', hx⟩
          have hyt : y ∈ t.labels := by
            rw [hLt]; exact Multiset.mem_filter.mpr ⟨hyT', hy⟩
          change CompactTree.sharedLevelForest x y q cs = _
          have h3 := hLev q
          simp only [CompactTree.sharedLevelForest, hxt, hyt, and_self, ite_true] at h3
          exact h3.symm
      · rw [hF] at hU
        cases hU
        rw [hF] at hL hS hLev
        refine ⟨?_, fun _ _ => ?_⟩
        · exact hS.symm
        · exact (hLev q).symm
  termination_by structural T

  private theorem forest_trim_share (keep : X → Prop) (cs : CompactForest X) (x y : X)
      (hx : keep x) (hy : keep y) :
      (CompactTree.shareLeafForest x y (cs.trimKeep keep) ↔ CompactTree.shareLeafForest x y cs) ∧
        ∀ fb : ClockLevel, CompactTree.sharedLevelForest x y fb (cs.trimKeep keep) =
          CompactTree.sharedLevelForest x y fb cs := by
    cases cs with
    | nil => exact ⟨Iff.rfl, fun fb => rfl⟩
    | cons t ts =>
      obtain ⟨hS, hLev⟩ := forest_trim_share keep ts x y hx hy
      rcases ht : t.trimKeep keep with _ | u
      · have h0 := (tree_trim_labels keep t).2 ht
        have hnot : ∀ z, keep z → z ∉ t.labels := fun z hz hzt => by
          have hm : z ∈ t.labels.filter keep := Multiset.mem_filter.mpr ⟨hzt, hz⟩
          rw [h0] at hm
          simp at hm
        have hsh : ¬ t.shareLeaf x y := fun h => hnot x hx (SKSharp.Scalar.shareLeaf_mem_labels x y t h).1
        have hc : ¬ (x ∈ t.labels ∧ y ∈ t.labels) := fun h => hnot x hx h.1
        simp only [CompactForest.trimKeep, ht]
        refine ⟨?_, fun fb => ?_⟩
        · simp only [CompactTree.shareLeafForest, hsh, false_or]
          exact hS
        · simp only [CompactTree.sharedLevelForest, hc, ↓reduceIte]
          exact hLev fb
      · have htree := tree_trim_share keep t u x y hx hy ht
        have hul := (tree_trim_labels keep t).1 u ht
        simp only [CompactForest.trimKeep, ht]
        refine ⟨?_, fun fb => ?_⟩
        · simp only [CompactTree.shareLeafForest]
          exact or_congr htree.1.symm hS
        · simp only [CompactTree.sharedLevelForest]
          by_cases hxy : x ∈ t.labels ∧ y ∈ t.labels
          · have hxu : x ∈ u.labels ∧ y ∈ u.labels := by
              rw [hul]
              exact ⟨Multiset.mem_filter.mpr ⟨hxy.1, hx⟩, Multiset.mem_filter.mpr ⟨hxy.2, hy⟩⟩
            simp only [hxu, hxy]
            exact (htree.2 hxy.1 hxy.2).symm
          · have hxu : ¬ (x ∈ u.labels ∧ y ∈ u.labels) := by
              rintro ⟨h1, h2⟩
              rw [hul] at h1 h2
              exact hxy ⟨(Multiset.mem_filter.mp h1).1, (Multiset.mem_filter.mp h2).1⟩
            simp only [hxu, hxy, ↓reduceIte]
            exact hLev fb
end

end TrimPair

section CombPair

variable {X : Type}

private theorem twig_share_false (a b c : X) (hab : a ≠ b) : ¬ (CompactTree.twig c).shareLeaf a b := by
  intro h
  have h' : a ∈ ({c} : Multiset X) ∧ b ∈ ({c} : Multiset X) := by
    simpa [CompactTree.twig, CompactTree.shareLeaf] using h
  apply hab
  have h1 : a = c := by simpa using h'.1
  have h2 : b = c := by simpa using h'.2
  rw [h1, h2]

private theorem twig_cond_false (a b c : X) (hab : a ≠ b) :
    ¬ (a ∈ (CompactTree.twig c).labels ∧ b ∈ (CompactTree.twig c).labels) := by
  rintro ⟨h1, h2⟩
  apply hab
  have e1 : a = c := by simpa [CompactTree.twig, CompactTree.labels] using h1
  have e2 : b = c := by simpa [CompactTree.twig, CompactTree.labels] using h2
  rw [e1, e2]

private theorem comb_pair_share (x y : X) (p : ClockLevel) :
    ∀ (L : Observations X),
      L.Pairwise (fun z w => ∀ a ∈ [z.2.1, z.2.2], ∀ b ∈ [w.2.1, w.2.2], a ≠ b) →
      (∀ z ∈ L, ∀ a ∈ [z.2.1, z.2.2], a ≠ x ∧ a ≠ y) →
      (∀ z ∈ L, z.2.1 ≠ z.2.2) →
      ∀ (q : ClockLevel) (c d : X), (q, c, d) ∈ L →
        (combTree x y p L).sharedLevel c d = q ∧ ¬ (combTree x y p L).shareLeaf c d := by
  intro L
  induction L with
  | nil => intro _ _ _ q c d h; simp at h
  | cons z rest ih =>
    obtain ⟨q1, c1, d1⟩ := z
    intro hP hxy hne q c d hmem
    have hP' := List.pairwise_cons.mp hP
    have hxy' : ∀ w ∈ rest, ∀ a ∈ [w.2.1, w.2.2], a ≠ x ∧ a ≠ y :=
      fun w hw => hxy w (List.mem_cons_of_mem _ hw)
    have hne' : ∀ w ∈ rest, w.2.1 ≠ w.2.2 := fun w hw => hne w (List.mem_cons_of_mem _ hw)
    have hc1 := hxy (q1, c1, d1) List.mem_cons_self c1 (by simp)
    have hd1 := hxy (q1, c1, d1) List.mem_cons_self d1 (by simp)
    have hn1 : c1 ≠ d1 := hne (q1, c1, d1) List.mem_cons_self

    have hcrest : ∀ w ∈ rest, c1 ≠ w.2.1 ∧ c1 ≠ w.2.2 ∧ d1 ≠ w.2.1 ∧ d1 ≠ w.2.2 := by
      intro w hw
      have h := hP'.1 w hw
      exact ⟨h c1 (by simp) w.2.1 (by simp), h c1 (by simp) w.2.2 (by simp),
        h d1 (by simp) w.2.1 (by simp), h d1 (by simp) w.2.2 (by simp)⟩
    have hlab : ∀ a, a ∈ (combTree x y p rest).labels →
        (∃ w ∈ rest, a = w.2.1 ∨ a = w.2.2) ∨ a = x ∨ a = y := by
      intro a ha
      rw [comb_labels, Multiset.mem_add, Multiset.mem_coe] at ha
      rcases ha with h | h
      · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.mp h
        exact Or.inl ⟨w, hw, by simpa using hm⟩
      · exact Or.inr (by simpa using h)
    have hc1rest : c1 ∉ (combTree x y p rest).labels := by
      intro h
      rcases hlab c1 h with ⟨w, hw, hm⟩ | h' | h'
      · rcases hm with hm | hm
        · exact (hcrest w hw).1 hm
        · exact (hcrest w hw).2.1 hm
      · exact hc1.1 h'
      · exact hc1.2 h'
    have hd1rest : d1 ∉ (combTree x y p rest).labels := by
      intro h
      rcases hlab d1 h with ⟨w, hw, hm⟩ | h' | h'
      · rcases hm with hm | hm
        · exact (hcrest w hw).2.2.1 hm
        · exact (hcrest w hw).2.2.2 hm
      · exact hd1.1 h'
      · exact hd1.2 h'
    have hmemlab : ∀ (q : ClockLevel) (c d : X), (q, c, d) ∈ rest →
        c ∈ (combTree x y p rest).labels ∧ d ∈ (combTree x y p rest).labels := by
      intro q' c' d' h'
      rw [comb_labels]
      constructor
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_flatMap.mpr ⟨(q', c', d'), h', by simp⟩)))
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_flatMap.mpr ⟨(q', c', d'), h', by simp⟩)))
    rw [comb_cons]
    rcases List.mem_cons.mp hmem with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hq, hc, hd⟩ := h
      rw [hq, hc, hd]
      have k1 := twig_cond_false c1 d1 c1 hn1
      have k2 := twig_cond_false c1 d1 d1 hn1
      have k3 : ¬ (c1 ∈ (combTree x y p rest).labels ∧ d1 ∈ (combTree x y p rest).labels) :=
        fun h => hc1rest h.1
      constructor
      · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, k1, k2, k3, ↓reduceIte]
      · intro hS
        change CompactTree.shareLeaf c1 d1 (CompactTree.twig c1) ∨
          CompactTree.shareLeaf c1 d1 (CompactTree.twig d1) ∨
          CompactTree.shareLeaf c1 d1 (combTree x y p rest) ∨ False at hS
        rcases hS with h1 | h1 | h1 | h1
        · exact twig_share_false c1 d1 c1 hn1 h1
        · exact twig_share_false c1 d1 d1 hn1 h1
        · exact hc1rest (SKSharp.Scalar.shareLeaf_mem_labels c1 d1 _ h1).1
        · exact h1.elim
    · have hcd : c ≠ d := hne' (q, c, d) h
      obtain ⟨ihS, ihN⟩ := ih hP'.2 hxy' hne' q c d h
      have k1 := twig_cond_false c d c1 hcd
      have k2 := twig_cond_false c d d1 hcd
      have k3 := hmemlab q c d h
      constructor
      · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, k1, k2, k3, ↓reduceIte]
        exact ihS
      · intro hS
        change CompactTree.shareLeaf c d (CompactTree.twig c1) ∨
          CompactTree.shareLeaf c d (CompactTree.twig d1) ∨
          CompactTree.shareLeaf c d (combTree x y p rest) ∨ False at hS
        rcases hS with h1 | h1 | h1 | h1
        · exact twig_share_false c d c1 hcd h1
        · exact twig_share_false c d d1 hcd h1
        · exact ihN h1
        · exact h1.elim

private theorem comb_names_mem (x y : X) (p : ClockLevel) (L : Observations X)
    (q : ClockLevel) (c d : X) (h : (q, c, d) ∈ L) :
    c ∈ (combTree x y p L).labels ∧ d ∈ (combTree x y p L).labels := by
  rw [comb_labels]
  constructor
  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
      (List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩)))
  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
      (List.mem_flatMap.mpr ⟨(q, c, d), h, by simp⟩)))

end CombPair

section JointPair

private theorem jointPast_pair (j : ℕ) (u : Fin j → ClockLevel) (p : ClockLevel) (i : Fin j) :
    (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) p (SKSharp.jointPast u)).sharedLevel
        (Sum.inl (some i, false)) (Sum.inl (some i, true)) = u i ∧
    ¬ (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) p (SKSharp.jointPast u)).shareLeaf
        (Sum.inl (some i, false)) (Sum.inl (some i, true)) := by
  apply comb_pair_share (Sum.inl (none, false)) (Sum.inl (none, true)) p (SKSharp.jointPast u)
  · unfold SKSharp.jointPast
    rw [List.pairwise_ofFn]
    intro k m hkm a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hkm.ne]
  · intro z hz a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (by simpa [SKSharp.jointPast] using hz)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  · intro z hz
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (by simpa [SKSharp.jointPast] using hz)
    simp
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩

end JointPair

section Numeric

private theorem nat_pow_bound (L : ℕ) : (6 * L + 33) ^ 6 ≤ 2 ^ (42 * ((L - 1) + 1) ^ 2) := by
  have h1 : ∀ n : ℕ, 6 * n + 33 ≤ 2 ^ (n + 6) := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 6 = (k + 6) + 1 by ring, pow_succ]
      omega
  have h2 : (6 * L + 33) ^ 6 ≤ 2 ^ (6 * (L + 6)) := by
    calc (6 * L + 33) ^ 6 ≤ (2 ^ (L + 6)) ^ 6 := Nat.pow_le_pow_left (h1 L) 6
      _ = 2 ^ (6 * (L + 6)) := by rw [← pow_mul, Nat.mul_comm (L + 6) 6]
  have h3 : 6 * (L + 6) ≤ 42 * ((L - 1) + 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      norm_num
    · have hL : (L - 1) + 1 = L := Nat.sub_add_cancel h
      rw [hL]
      nlinarith
  exact h2.trans (Nat.pow_le_pow_right (by norm_num) h3)

end Numeric

section Mass

open MeasureTheory Set SKUpper QuantitativeFollowup

private theorem freeMeasure_real_le_one {P : Parameters} (X : Sample P) :
    (freeMeasure X.D).real univ ≤ 1 := by
  have hmap : (freeRanks X.D.s).map (freeQuantile X.D) = freeMeasure X.D :=
    parisiFreeQuantile_printed_open_map X.D.profile.val X.D.s
  have hm : Measurable (freeQuantile X.D) :=
    parisiFreeQuantile_measurable X.D.profile.val X.D.s
  have hr : freeRanks X.D.s univ ≤ 1 := by
    unfold freeRanks
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_le_one.mpr (by linarith [X.D.floorRange.1])
  have hle : freeMeasure X.D univ ≤ 1 := by
    rw [← hmap, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
    exact hr
  have hle' : freeMeasure X.D univ ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hle'

end Mass

section Core

open MeasureTheory Set SKUpper QuantitativeFollowup

set_option maxHeartbeats 1000000 in
private theorem frame_core {P : Parameters} (X : Sample P) (hX : X.Charts)
    (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region)
    (A : Cavity.Labels) (hA : A.card = 3) (l : PList s) (hl : X.pPanel s e x A l)
    (R : Route (PName s)) (hR : R ∈ routes 0 l (X.initial s e x)) (σ : Times) :
    X.pRoute s e x A R σ = 0 ∨
      (X.PFrame s e x A (R.tree.retimeClocks (assigned R.freeSlots σ))
          (R.freeSlots.toFinset.image σ) ∧
        |X.pRoute s e x A R σ| ≤ Sides.price (depth s) 42 *
          |X.pTest s e x A (R.tree.retimeClocks (assigned R.freeSlots σ))|) := by
  classical
  have H : CombPanel (none, false) (none, true) (X.mark s e x) 0
      (jointPast (X.past s x)) l A := hl
  have hnames : R.tree.labels = (active (O := JointName s.length) A).val :=
    CombPanel.route_labels H hR
  obtain ⟨_, hfresh⟩ := H.fresh

  have hslot_fork : ∀ v ∈ R.freeSlots, v ∉ (X.initial s e x).forkNodes := by
    intro v hv
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
    rw [← hzv]
    exact (hfresh z hz).2
  have hslot_zero : ∀ v ∈ R.freeSlots, v ≠ 0 := by
    intro v hv
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
    rw [← hzv]
    exact (hfresh z hz).1
  have hslot_one : ∀ v ∈ R.freeSlots, v ≠ 1 := by
    intro v hv
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hv)
    rw [← hzv]
    exact H.slots_top z hz
  have h1nf : (1 : ClockLevel) ∉ R.freeSlots := fun h => hslot_one 1 h rfl
  have h0nf : (0 : ClockLevel) ∉ R.freeSlots := fun h => hslot_zero 0 h rfl
  have hτ1 : assigned R.freeSlots σ 1 = 1 := by simp [assigned, h1nf]
  have hτ0 : assigned R.freeSlots σ 0 = 0 := by simp [assigned, h0nf]
  have hτfix : ∀ q ∈ (X.initial s e x).forkNodes, assigned R.freeSlots σ q = q := by
    intro q hq
    have hqn : q ∉ R.freeSlots := fun h => hslot_fork q h hq
    simp [assigned, hqn]

  have hdom := hX.strict s (by unfold depth; omega) e x hx
  obtain ⟨hPW, hIoo⟩ := hdom
  have hPW' : (List.ofFn (X.past s x) ++ [X.mark s e x]).Pairwise (· < ·) := hPW
  have hpos : ∀ t ∈ List.ofFn (X.past s x) ++ [X.mark s e x], 0 < t :=
    fun t ht => ((hIoo t ht).1).1
  have hJP : (jointPast (X.past s x)).map Prod.fst = List.ofFn (X.past s x) := by
    unfold SKSharp.jointPast
    rw [List.map_ofFn]
    rfl
  have hT0strict : StrictAt (0 : ClockLevel) (X.initial s e x) := by
    refine (comb_order (Sum.inl (none, false)) (Sum.inl (none, true))
      (jointPast (X.past s x)) 0 (X.mark s e x)).mpr ?_
    rw [hJP]
    exact List.pairwise_cons.mpr ⟨fun t ht => hpos t ht, hPW'⟩
  have hτT : StrictAt (assigned R.freeSlots σ 0)
      ((X.initial s e x).retimeClocks (assigned R.freeSlots σ)) := by
    rw [CompactTree.retime_eq_of_fixed _ _ hτfix, hτ0]
    exact hT0strict
  have hOR := order_route (assigned R.freeSlots σ) hR

  have hpR : X.pRoute s e x A R σ = R.factor (CompactWeights.ofFree X.D.s (freeMeasure X.D))
      (assigned R.freeSlots σ) * X.pTest s e x A (R.tree.retimeClocks (assigned R.freeSlots σ)) :=
    rfl
  by_cases hz : X.pRoute s e x A R σ = 0
  · exact Or.inl hz
  right
  have hfac : R.factor (CompactWeights.ofFree X.D.s (freeMeasure X.D)) (assigned R.freeSlots σ) ≠ 0 := by
    intro h
    apply hz
    rw [hpR, h, zero_mul]
  have hallow : R.allowed (assigned R.freeSlots σ) := by
    by_contra hna
    apply hfac
    simp [Route.factor_eq, hna]
  have hfacEq : R.factor (CompactWeights.ofFree X.D.s (freeMeasure X.D)) (assigned R.freeSlots σ) =
      R.multiplier (CompactWeights.ofFree X.D.s (freeMeasure X.D)) (assigned R.freeSlots σ) := by
    simp [Route.factor_eq, hallow]
  have hstrictU : StrictAt (assigned R.freeSlots σ 0)
      (R.tree.retimeClocks (assigned R.freeSlots σ)) := hOR.mpr ⟨hτT, hallow⟩

  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  have hw := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
  have hcoef := route_coeff_bound hw hR (assigned R.freeSlots σ)
  have hDs : X.D.s = (SKSharp.radius X.n ^ 4 / X.b ^ 10) / P.β := X.hs
  have hn2 : (2:ℝ) ≤ X.n := by exact_mod_cast X.hn
  have hr0 : 0 ≤ SKSharp.radius X.n := by unfold SKSharp.radius; positivity
  have hr1 : SKSharp.radius X.n ≤ 1 := by
    unfold SKSharp.radius
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hpow4 : SKSharp.radius X.n ^ 4 ≤ 1 := pow_le_one₀ hr0 hr1
  have hb10 : 1 ≤ X.b ^ 10 := one_le_pow₀ X.hb
  have hβpos : 0 < P.β := by linarith [P.hβ]
  have hq1 : SKSharp.radius X.n ^ 4 / X.b ^ 10 ≤ 1 :=
    (div_le_self (by positivity) hb10).trans hpow4
  have hDs1 : X.D.s ≤ 1 := by
    rw [hDs, div_le_one hβpos]
    linarith [P.hβ]
  have hDs0 : 0 ≤ X.D.s := by
    rw [hDs]
    exact div_nonneg (div_nonneg (by positivity) (by positivity)) hβpos.le
  have hmass : (freeMeasure X.D).real univ ≤ 1 := freeMeasure_real_le_one X
  have hmass0 : 0 ≤ (freeMeasure X.D).real univ := measureReal_nonneg
  have hA2 : ‖X.D.s‖ + (freeMeasure X.D).real univ ≤ 2 := by
    rw [Real.norm_of_nonneg hDs0]
    linarith
  have hA0 : 0 ≤ ‖X.D.s‖ + (freeMeasure X.D).real univ := by
    have := norm_nonneg X.D.s
    linarith
  have hJL : (jointPast (X.past s x)).length = s.length := by
    simp [SKSharp.jointPast]
  have hsize : (X.initial s e x).size = 3 * s.length + 3 := by
    show (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) (X.mark s e x)
      (jointPast (X.past s x))).size = 3 * s.length + 3
    rw [comb_size, hJL]
  have hlen : l.length = 6 := by
    have h := congrArg List.length H.tags_eq
    rw [List.length_map] at h
    rw [h]
    have hm2 : ∀ a : ℕ, (MarkedNames.marks (O := JointName s.length) a).length = 2 :=
      fun a => rfl
    simp [Cavity.tags, hm2, hA]
  have hK1 : (0:ℝ) ≤ 1 + ((3 * s.length + 3 + 2 * 6 : ℕ) : ℝ) := by positivity
  have hfin : 1 + (1 + ((3 * s.length + 3 + 2 * 6 : ℕ) : ℝ)) *
      (‖X.D.s‖ + (freeMeasure X.D).real univ) ≤ ((6 * s.length + 33 : ℕ) : ℝ) := by
    have hm := mul_nonneg (sub_nonneg.mpr hA2) hK1
    push_cast at hm ⊢
    nlinarith [hm]
  have hbig : (1 + (1 + (((X.initial s e x).size + 2 * l.length : ℕ) : ℝ)) *
      (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ l.length ≤ ((6 * s.length + 33 : ℕ) : ℝ) ^ 6 := by
    rw [hsize, hlen]
    have h0 : 0 ≤ 1 + (1 + ((3 * s.length + 3 + 2 * 6 : ℕ) : ℝ)) *
        (‖X.D.s‖ + (freeMeasure X.D).real univ) := by
      have := mul_nonneg hK1 hA0
      linarith
    exact pow_le_pow_left₀ h0 hfin 6
  have hnat : ((6 * s.length + 33 : ℕ) : ℝ) ^ 6 ≤ Sides.price (depth s) 42 := by
    rw [← Nat.cast_pow]
    have hp : Sides.price (depth s) 42 = ((2 ^ (42 * ((s.length - 1) + 1) ^ 2) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      rfl
    rw [hp]
    exact Nat.cast_le.mpr (nat_pow_bound s.length)
  have hmultbound : |R.multiplier (CompactWeights.ofFree X.D.s (freeMeasure X.D))
      (assigned R.freeSlots σ)| ≤ Sides.price (depth s) 42 := by
    rw [← Real.norm_eq_abs]
    exact hcoef.trans (hbig.trans hnat)

  have hnamesU : (R.tree.retimeClocks (assigned R.freeSlots σ)).labels =
      (active (O := JointName s.length) A).val := by
    rw [CompactTree.retime_labels]
    exact hnames
  have hsub : ∀ q ∈ (R.tree.retimeClocks (assigned R.freeSlots σ)).forkNodes,
      q ∈ Set.range (X.oldLevel s e x) ∨ q ∈ R.freeSlots.toFinset.image σ := by
    intro q hq
    rw [SKSharp.Heat.Spine.fork_image, Finset.mem_image] at hq
    obtain ⟨v, hv, hvq⟩ := hq
    rcases (route_has_slot hR v).mp hv with hvf | hvf
    · right
      have hτv : assigned R.freeSlots σ v = σ v := by simp [assigned, hvf]
      rw [← hvq, hτv]
      exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hvf, rfl⟩
    · left
      have hvn : v ∉ R.freeSlots := fun h => hslot_fork v h hvf
      have hτv : assigned R.freeSlots σ v = v := by simp [assigned, hvn]
      rw [← hvq, hτv]
      have hvf' : v ∈ (combTree (Sum.inl (none, false)) (Sum.inl (none, true))
          (X.mark s e x) (jointPast (X.past s x))).forkNodes := hvf
      rcases (comb_forks v).mp hvf' with hm | hm
      · obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hm
        unfold SKSharp.jointPast at hz
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
        exact Set.mem_range.mpr ⟨some j, hzv⟩
      · exact Set.mem_range.mpr ⟨none, hm.symm⟩
  have hold : ∀ i : Fin s.length,
      ¬ (R.tree.retimeClocks (assigned R.freeSlots σ)).shareLeaf
          (Sum.inl (some i, false)) (Sum.inl (some i, true)) ∧
      (R.tree.retimeClocks (assigned R.freeSlots σ)).sharedLevel
          (Sum.inl (some i, false)) (Sum.inl (some i, true)) = X.past s x i := by
    intro i
    have hkeep1 : ∀ z ∈ l, ¬ (z.1 ∈ (X.initial s e x).labels) := by
      intro z hz hzT
      have hzt := List.mem_map_of_mem (f := Prod.fst) hz
      rw [H.tags_eq] at hzt
      apply avoids_old A z.1 hzt
      have hlab : (X.initial s e x).labels = (emptyNames (JointName s.length)).val := H.names
      rw [hlab] at hzT
      exact Finset.mem_val.mp hzT
    have hC0 : R.tree.trimKeep (fun z => z ∈ (X.initial s e x).labels) =
        some (X.initial s e x) := by
      rw [route_prune (keep := fun z => z ∈ (X.initial s e x).labels) hkeep1 hR]
      exact CompactTree.trimKeep_all_reduced _ _
        (comb_reduced (Sum.inl (none, false)) (Sum.inl (none, true)) (jointPast (X.past s x))
          (X.mark s e x)) (fun z hz => hz)
    have hmemL : ((X.past s x i), (Sum.inl (some i, false) : PName s),
        (Sum.inl (some i, true) : PName s)) ∈ jointPast (X.past s x) := by
      unfold SKSharp.jointPast
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hmemC := comb_names_mem (Sum.inl (none, false)) (Sum.inl (none, true))
      (X.mark s e x) (jointPast (X.past s x)) (X.past s x i)
      (Sum.inl (some i, false)) (Sum.inl (some i, true)) hmemL
    have hkx : (fun z => z ∈ (X.initial s e x).labels) (Sum.inl (some i, false)) := hmemC.1
    have hky : (fun z => z ∈ (X.initial s e x).labels) (Sum.inl (some i, true)) := hmemC.2
    have hxR : (Sum.inl (some i, false) : PName s) ∈ R.tree.labels := by
      rw [hnames]
      exact Finset.mem_val.mpr (active_original _ _)
    have hyR : (Sum.inl (some i, true) : PName s) ∈ R.tree.labels := by
      rw [hnames]
      exact Finset.mem_val.mpr (active_original _ _)
    obtain ⟨hsh, hlev⟩ := tree_trim_share (fun z => z ∈ (X.initial s e x).labels) R.tree
      (X.initial s e x) _ _ hkx hky hC0
    have hp := jointPast_pair s.length (X.past s x) (X.mark s e x) i
    have hp1 : (X.initial s e x).sharedLevel (Sum.inl (some i, false) : PName s)
        (Sum.inl (some i, true)) = X.past s x i := hp.1
    have hp2 : ¬ (X.initial s e x).shareLeaf (Sum.inl (some i, false) : PName s)
        (Sum.inl (some i, true)) := hp.2
    have hmf : X.past s x i ∈ (X.initial s e x).forkNodes := by
      have : X.past s x i ∈ (combTree (Sum.inl (none, false)) (Sum.inl (none, true))
          (X.mark s e x) (jointPast (X.past s x))).forkNodes :=
        (comb_forks (X.past s x i)).mpr (Or.inl (List.mem_map.mpr ⟨_, hmemL, rfl⟩))
      exact this
    have hτu : assigned R.freeSlots σ (X.past s x i) = X.past s x i := by
      have hn : X.past s x i ∉ R.freeSlots := fun h => hslot_fork _ h hmf
      simp [assigned, hn]
    constructor
    · intro h
      exact hp2 (hsh.mp ((CompactTree.retime_shareLeaf _ _ _ R.tree).mp h))
    · rw [CompactTree.retime_sharedLevel _ hτ1 (Sum.inl (some i, false)) (Sum.inl (some i, true))
        R.tree, hlev hxR hyR, hp1, hτu]
  have hbound : |X.pRoute s e x A R σ| ≤ Sides.price (depth s) 42 *
      |X.pTest s e x A (R.tree.retimeClocks (assigned R.freeSlots σ))| := by
    rw [hpR, abs_mul, hfacEq]
    exact mul_le_mul_of_nonneg_right hmultbound (abs_nonneg _)
  exact ⟨⟨hnamesU, hstrictU.2, hsub, hold⟩, hbound⟩

end Core

public theorem PrescribedFrame : SKSharp.Low.PrescribedFrameStatement := by
  intro hI
  unfold Uniform
  intro P
  refine ⟨42, ?_⟩
  unfold Along
  have hch := hI.charts P
  unfold Along at hch
  filter_upwards [hch] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn s hs e x hx A hA l hl R hR σ
  exact frame_core X (hn X hXb hXn) s hs e x hx A hA l hl R hR σ

end SKSharp.Lower.Proofs
