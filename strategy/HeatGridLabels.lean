module
public import HeatGridLayout
public import HeatSplit

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat.GridTree
noncomputable section

variable {X : Type}

theorem labels_pad (h : ℕ) (A : Signed.Tree X h) (k : ℕ) :
    Signed.labels (h+k) (pad h A k) = Signed.labels h A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Signed.labels (h+k+1) (pad h A k ::ₘ 0) = _
    simp only [Signed.labels,Multiset.cons_bind,Multiset.zero_bind,add_zero,ih]

mutual
  theorem labels_compact (q : ℕ → ClockLevel) : {h : ℕ} → (t : GridTree X h) →
      (compact q t).labels = Signed.labels h (expand t)
    | _, .leaf _ => rfl
    | _, .fork ts => labels_compactForest q ts
    | _, @GridTree.delay _ h t k => (labels_compact q t).trans (labels_pad h (expand t) k).symm
  theorem labels_compactForest (q : ℕ → ClockLevel) : {h : ℕ} → (ts : GridForest X h) →
      CompactTree.forestLabels (compactForest q ts) = (↑(expandForest ts) : Multiset (Signed.Tree X h)).bind (Signed.labels h)
    | _, .nil => rfl
    | _, .cons t ts => by
      change (compact q t).labels + CompactTree.forestLabels (compactForest q ts) = (expand t ::ₘ ↑(expandForest ts)).bind _
      rw [Multiset.cons_bind,labels_compact q t,labels_compactForest q ts]
end

mutual
  theorem shareLeaf_names (x y : X) : (T : CompactTree X) → CompactTree.shareLeaf x y T →
      x ∈ T.labels ∧ y ∈ T.labels
    | .leaf _, ht => ht
    | .fork _ ts, ht => shareLeafForest_names x y ts ht
  theorem shareLeafForest_names (x y : X) : (ts : CompactForest X) → CompactTree.shareLeafForest x y ts →
      x ∈ CompactTree.forestLabels ts ∧ y ∈ CompactTree.forestLabels ts
    | .nil, h => False.elim h
    | .cons t ts, ht => by
      rcases ht with h|h
      · have h' := shareLeaf_names x y t h
        exact ⟨Multiset.mem_add.mpr (.inl h'.1),Multiset.mem_add.mpr (.inl h'.2)⟩
      · have h' := shareLeafForest_names x y ts h
        exact ⟨Multiset.mem_add.mpr (.inr h'.1),Multiset.mem_add.mpr (.inr h'.2)⟩
end

theorem forest_noBoth (q : ℕ → ClockLevel) (x y : X) (r : ClockLevel) :
    {h : ℕ} → (ts : GridForest X h) →
    (∀ B ∈ expandForest ts, ¬(x ∈ Signed.labels h B ∧ y ∈ Signed.labels h B)) →
      (¬CompactTree.shareLeafForest x y (compactForest q ts)) ∧
        CompactTree.sharedLevelForest x y r (compactForest q ts) = r
  | _, .nil, _ => ⟨id,rfl⟩
  | _, .cons t ts, ht => by
    have ho : ¬(x ∈ (compact q t).labels ∧ y ∈ (compact q t).labels) := by
      rw [labels_compact q t]
      exact ht _ List.mem_cons_self
    have hs := forest_noBoth q x y r ts (fun B hB => ht B (List.mem_cons_of_mem _ hB))
    refine ⟨?_,?_⟩
    · intro hp
      exact hp.elim (fun h => ho (shareLeaf_names x y _ h)) hs.1
    · change (if x ∈ (compact q t).labels ∧ y ∈ (compact q t).labels then
        CompactTree.sharedLevel x y (compact q t) else CompactTree.sharedLevelForest x y r (compactForest q ts)) = r
      rw [ite_eq_right ho,hs.2]

theorem pair_pad (x y : X) {h j : ℕ} {A : Signed.Tree X h} (hA : PairAt x y h A j) (k : ℕ) :
    PairAt x y (h+k) (pad h A k) j := by
  induction k with
  | zero => exact hA
  | succ k ih =>
    exact .common _ 0 ih (fun _ hm => (notMem_zero _ hm).elim)

private theorem count_both_child {h : ℕ} {A : Signed.Tree X (h+1)} (x : X) {B : Signed.Tree X h} (hB : B ∈ A)
    (hA : (Signed.labels (h+1) A).count x ≤ 1) :
    ∀ C ∈ A.erase B, x ∈ Signed.labels h B → x ∉ Signed.labels h C := by
  intro C hC hx hC'
  have hp := cons_erase hB
  rw [← hp,Signed.labels,cons_bind,count_add] at hA
  have hx' := count_pos.mpr hx
  have hc : x ∈ ((A.erase B).bind (Signed.labels h)) := mem_bind.mpr ⟨C,hC,hC'⟩
  have hc' := count_pos.mpr hc
  omega

set_option maxHeartbeats 1000000 in
mutual
  theorem pair_readout (q : ℕ → ClockLevel) (h0 : q 0 = 1) (x y : X) :
      {h : ℕ} → (t : GridTree X h) →
        (Signed.labels h (expand t)).count x = 1 → (Signed.labels h (expand t)).count y = 1 →
          ∃ j, PairAt x y h (expand t) j ∧
            (CompactTree.shareLeaf x y (compact q t) ↔ j=0) ∧ CompactTree.sharedLevel x y (compact q t) = q j
    | _, .leaf A, hx, hy => by
      have hxx : x ∈ A := count_pos.mp (by rw [show A.count x=1 from hx]; omega)
      have hyy : y ∈ A := count_pos.mp (by rw [show A.count y=1 from hy]; omega)
      exact ⟨0,.terminal A hxx hyy,iff_of_true ⟨hxx,hyy⟩ rfl,h0.symm⟩
    | _, @GridTree.fork _ h ts, hx, hy => by
      by_cases hb : ∃ B ∈ expandForest ts, x ∈ Signed.labels h B ∧ y ∈ Signed.labels h B
      · obtain ⟨B,hB,j,hj,hs,hl⟩ := forest_pair_readout q h0 x y (q (h+1)) ts hx.le hy.le hb
        have hB' : B ∈ (↑(expandForest ts) : Multiset (Signed.Tree X h)) := hB
        have hc := count_both_child x hB' hx.le
        have hP : PairAt x y (h+1) (↑(expandForest ts)) j := cons_erase hB' ▸
          PairAt.common B ((↑(expandForest ts) : Multiset _).erase B) hj
            (fun C hC hxy => hc C hC hj.mem.1 hxy.1)
        exact ⟨j,hP,hs,hl⟩
      · have hn : ∀ B ∈ expandForest ts, ¬(x ∈ Signed.labels h B ∧ y ∈ Signed.labels h B) :=
          fun B hB hxy => hb ⟨B,hB,hxy⟩
        have hs := forest_noBoth q x y (q (h+1)) ts hn
        have hxx : x ∈ Signed.labels (h+1) (expand (.fork ts)) := count_pos.mp (by rw [hx]; omega)
        have hyy : y ∈ Signed.labels (h+1) (expand (.fork ts)) := count_pos.mp (by rw [hy]; omega)
        exact ⟨h+1,.split _ hxx hyy hn,iff_of_false hs.1 (Nat.succ_ne_zero _),hs.2⟩
    | _, @GridTree.delay _ h t k, hx, hy => by
      have hx' : (Signed.labels h (expand t)).count x = 1 := by simpa only [expand,labels_pad] using hx
      have hy' : (Signed.labels h (expand t)).count y = 1 := by simpa only [expand,labels_pad] using hy
      obtain ⟨j,hj,hs,hl⟩ := pair_readout q h0 x y t hx' hy'
      exact ⟨j,pair_pad x y hj k,hs,hl⟩

  theorem forest_pair_readout (q : ℕ → ClockLevel) (h0 : q 0 = 1) (x y : X) (r : ClockLevel) :
      {h : ℕ} → (ts : GridForest X h) →
        ((↑(expandForest ts) : Multiset (Signed.Tree X h)).bind (Signed.labels h)).count x ≤ 1 →
        ((↑(expandForest ts) : Multiset (Signed.Tree X h)).bind (Signed.labels h)).count y ≤ 1 →
        (∃ B ∈ expandForest ts, x ∈ Signed.labels h B ∧ y ∈ Signed.labels h B) →
          ∃ B ∈ expandForest ts, ∃ j, PairAt x y h B j ∧
            (CompactTree.shareLeafForest x y (compactForest q ts) ↔ j=0) ∧ CompactTree.sharedLevelForest x y r (compactForest q ts) = q j
    | _, .nil, _, _, h => by
      obtain ⟨B,hB,_⟩ := h
      exact False.elim (List.not_mem_nil hB)
    | _, @GridForest.cons _ h t ts, hx, hy, hb => by
      have hx' : (Signed.labels h (expand t)).count x + ((↑(expandForest ts) : Multiset _).bind (Signed.labels h)).count x ≤ 1 := by
        change ((expand t ::ₘ ↑(expandForest ts)).bind (Signed.labels h)).count x ≤ 1 at hx
        rwa [cons_bind,count_add] at hx
      have hy' : (Signed.labels h (expand t)).count y + ((↑(expandForest ts) : Multiset _).bind (Signed.labels h)).count y ≤ 1 := by
        change ((expand t ::ₘ ↑(expandForest ts)).bind (Signed.labels h)).count y ≤ 1 at hy
        rwa [cons_bind,count_add] at hy
      by_cases hu : x ∈ Signed.labels h (expand t) ∧ y ∈ Signed.labels h (expand t)
      · have hxp := count_pos.mpr hu.1
        have hyp := count_pos.mpr hu.2
        obtain ⟨j,hj,hs,hl⟩ := pair_readout q h0 x y t (by omega) (by omega)
        have hn : x ∉ CompactTree.forestLabels (compactForest q ts) := by
          rw [labels_compactForest q ts]
          exact count_eq_zero.mp (by omega)
        have he : ¬CompactTree.shareLeafForest x y (compactForest q ts) := fun h => hn (shareLeafForest_names x y _ h).1
        refine ⟨expand t,List.mem_cons_self,j,hj,?_,?_⟩
        · change (_ ∨ _) ↔ _
          rw [or_iff_left he,hs]
        · simp only [compactForest,CompactTree.sharedLevelForest,labels_compact,ite_eq_left hu,hl]
      · obtain ⟨B,hB,hxy⟩ := hb
        have hm : B ∈ expand t :: expandForest ts := hB
        rcases List.mem_cons.mp hm with rfl|hm
        · exact False.elim (hu hxy)
        · obtain ⟨C,hC,j,hj,hs,hl⟩ := forest_pair_readout q h0 x y r ts (by omega) (by omega) ⟨B,hm,hxy⟩
          have hN : ¬CompactTree.shareLeaf x y (compact q t) := by
            intro hh
            have h' := shareLeaf_names x y _ hh
            exact hu (by simpa only [labels_compact] using h')
          refine ⟨C,List.mem_cons_of_mem _ hC,j,hj,?_,?_⟩
          · change (_ ∨ _) ↔ _
            rw [or_iff_right hN,hs]
          · simp only [compactForest,CompactTree.sharedLevelForest,labels_compact,ite_eq_right hu,hl]
end

theorem compact_pairHeight (q : ℕ → ClockLevel) (h0 : q 0 = 1) (x y : X) {h : ℕ} (t : GridTree X h)
    (hx : (Signed.labels h (expand t)).count x = 1) (hy : (Signed.labels h (expand t)).count y = 1) :
    (CompactTree.shareLeaf x y (compact q t) ↔ pairHeight x y h (expand t)=0) ∧
      CompactTree.sharedLevel x y (compact q t) = q (pairHeight x y h (expand t)) := by
  obtain ⟨j,hj,hs,hl⟩ := pair_readout q h0 x y t hx hy
  rw [hj.pairHeight_eq]
  exact ⟨hs,hl⟩

end
end SKSharp.Heat.GridTree
