module
public import HeatSplit
public import HeatPrune

@[expose] public section

open Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open Signed

variable {X : Type}

theorem labels_prune (keep : X → Prop) (n : ℕ) (A : Tree X n) :
    labels n (prune keep n A) = (labels n A).filter keep := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (trim (prune keep n) A).bind (labels n) = (A.bind (labels n)).filter keep
    induction A using Multiset.induction_on with
    | empty => simp [trim]
    | cons B A ihA =>
      rw [trim_cons,graft,cons_bind,filter_add]
      by_cases h : prune keep n B = 0
      · rw [ite_eq_left h,ihA,← ih B,h,labels_zero,zero_add]
      · rw [ite_eq_right h,cons_bind,ihA,ih B]

theorem PairAt.prune {x y : X} {n j : ℕ} {A : Tree X n} (h : PairAt x y n A j)
    (keep : X → Prop) (hx : keep x) (hy : keep y) : PairAt x y n (Signed.prune keep n A) j := by
  have hxL {m} {B : Tree X m} (h : x ∈ labels m B) : x ∈ labels m (Signed.prune keep m B) := by
    rw [labels_prune,Multiset.mem_filter]
    exact ⟨h,hx⟩
  have hyL {m} {B : Tree X m} (h : y ∈ labels m B) : y ∈ labels m (Signed.prune keep m B) := by
    rw [labels_prune,Multiset.mem_filter]
    exact ⟨h,hy⟩
  have retainNo {m} {B : Tree X (m+1)} (hB : ∀ C ∈ B, ¬(x∈labels m C ∧ y∈labels m C)) :
      ∀ C ∈ Signed.prune keep (m+1) B, ¬(x∈labels m C ∧ y∈labels m C) := by
    intro C hC hxy
    change C ∈ ((B.map (Signed.prune keep m)).filter (· ≠ 0)) at hC
    obtain ⟨D,hD,rfl⟩ := mem_map.mp (mem_filter.mp hC).1
    rw [labels_prune,mem_filter,mem_filter] at hxy
    exact hB _ hD ⟨hxy.1.1,hxy.2.1⟩
  induction h with
  | terminal B hxB hyB => exact .terminal _ (hxL hxB) (hyL hyB)
  | split B hxB hyB hB => exact .split _ (hxL hxB) (hyL hyB) (retainNo hB)
  | @common n j B A hB hA ih =>
    have hn : Signed.prune keep n B ≠ 0 := by
      intro he
      have hh := ih.mem.1
      rw [he,labels_zero] at hh
      exact notMem_zero _ hh
    rw [Signed.prune,trim_cons,graft,ite_eq_right hn]
    exact .common _ _ ih (retainNo hA)

theorem pairHeight_invariant_prune {x y : X} {n : ℕ} {A B : Tree X n}
    (keep : X → Prop) (hx : keep x) (hy : keep y) (hAB : prune keep n A = prune keep n B)
    (hxA : (labels n A).count x = 1) (hyA : (labels n A).count y = 1)
    (hxB : (labels n B).count x = 1) (hyB : (labels n B).count y = 1) :
    pairHeight x y n A = pairHeight x y n B := by
  obtain ⟨j,hj⟩ := pairAt_exists n A hxA hyA
  obtain ⟨k,hk⟩ := pairAt_exists n B hxB hyB
  rw [hj.pairHeight_eq,hk.pairHeight_eq]
  exact (hAB ▸ hj.prune keep hx hy).unique (hk.prune keep hx hy)

theorem prune_no_names (n : ℕ) (A : Tree X n) : prune (fun _ => False) n A = 0 := by
  induction n with
  | zero => simp [prune]
  | succ n ih =>
    rw [prune]
    unfold trim
    have he : A.map (prune (fun _ => False) n) = A.map (fun _ => (0 : Tree X n)) :=
      Multiset.map_congr rfl (fun x _ => ih x)
    rw [he,filter_map]
    simp

end
end SKSharp.Heat
